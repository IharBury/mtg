import Mtg.Engine.Game.Choices
import Mtg.Engine.Game.CombatAssignment
import Mtg.Engine.Game.Damage

/-!
# Combat (CR 506–510)

Declaring attackers and blockers, combat-damage assignment checks and
defaults, dealing assigned combat damage (deathtouch, trample, lifelink,
CR 510.1c–d / 702.19b), and clearing combat (CR 511.3).
-/

namespace Mtg.Engine
namespace Game

/-- Whether `pw` is limited to one attacker each combat (Tomik, Orzhov
Lawmage grants this to planeswalkers its controller controls, CR 508.1c). -/
def planeswalkerAttackedByOneAtMost (g : Game) (pw : GameObject) : Bool :=
  let selfEnv : EvalEnv := { controller := (g.controllerOf pw).getD pw.owner, sourceId := some pw.id }
  g.anyBattlefieldStaticRule (fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.maxAttackersPerPermanent rs n) =>
      n ≤ 1 && g.ruleScopeMatches src srcCtrl pw outerScope? rs
    | _ => false) ||
    g.battlefield.any fun o =>
      let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
      (g.staticAbilities o).any fun
        | .continuous cond? sc mod =>
          cond?.all (EvalExpr.evalCondition g env) &&
            EvalExpr.evalObjectPred g env (.live pw) sc.pred &&
            mod.flatten.any fun
              | .grantStatic sas =>
                sas.any fun sa =>
                  sa.anyRuleWithScope fun c2? outer2? r2 =>
                    outer2?.isNone &&
                      match r2 with
                      | .combat (.maxAttackersPerPermanent .self n) =>
                        n ≤ 1 && c2?.all (EvalExpr.evalCondition g selfEnv)
                      | _ => false
              | _ => false
        | _ => false

/-- CR 508.1f / 702.20b: Whether declaring `o` as an attacker causes it to tap
(true iff `o` does not have vigilance). -/
def attackerTapsOnDeclare (g : Game) (o : GameObject) : Bool :=
  !g.hasVigilance o

/-- CR 508.1f / 702.20b / 701.43: Apply the declare-attackers tapping, optional
exertion, and logging step for one declared attacker `id`, consulting
`gPreTap.attackerTapsOnDeclare` so all chosen attackers evaluate vigilance
simultaneously in the pre-tap / pre-CR-508.1k state before any CR 508.1f
tapping occurs. -/
def applyDeclaredAttackerStep (gPreTap g : Game) (p : PlayerId)
    (id : ObjectId) (dest : PlayerId) (pw? : Option GameObject)
    (exertAttackers : Array ObjectId) : Except String Game := do
  let some oPre := gPreTap.findObject? id | throw "no such object"
  let some o := g.findObject? id | throw "no such object"
  let g :=
    if gPreTap.attackerTapsOnDeclare oPre then
      g.becomeTapped o (cause := some (.turnBased .declareAttackers))
    else g
  let g ←
    if exertAttackers.contains id then
      let some oNow := g.findObject? id | throw "no such object"
      let g := g.record (GameEvent.exerted g.turnNumber (g.snapshot oNow) p
        (cause := .turnBased .declareAttackers))
      pure (g.logMsg s!"{g.playerName p} exerts {g.name oNow}")
    else pure g
  pure (g.logMsg
    (match pw? with
     | some pw => s!"{g.playerName p} attacks {g.name pw} with {g.name o}"
     | none => s!"{g.playerName p} attacks {g.playerName dest} with {g.name o}"))

/-- CR 508.1f / 702.20b: Apply `applyDeclaredAttackerStep` across every declared
attacker in `steps`, using `gPreTap` as the shared pre-tap snapshot for
simultaneous CR 508.1f vigilance checks. -/
def applyDeclaredAttackerSteps (gPreTap g : Game) (p : PlayerId)
    (steps : Array (ObjectId × PlayerId × Option GameObject))
    (exertAttackers : Array ObjectId) : Except String Game :=
  steps.foldlM (fun acc (id, dest, pw?) =>
    applyDeclaredAttackerStep gPreTap acc p id dest pw? exertAttackers) g

/-- CR 702.154a: Legal creatures `p` may tap to enlist as attackers (`attackingIds`) are declared
(untapped, nonattacking creatures controlled continuously since the beginning of the turn or with
haste, excluding any creature already chosen for another enlist ability). -/
def legalEnlistCandidates (g : Game) (p : PlayerId) (attackingIds : Array ObjectId)
    (alreadyEnlisted : Array ObjectId := #[]) : Array ObjectId :=
  (g.permanentsOf p).filterMap fun c =>
    if g.isCreature c && !c.status.tapped && !attackingIds.contains c.id &&
        (!c.status.summoningSick || g.hasHaste c) && !alreadyEnlisted.contains c.id then
      some c.id
    else none

/-- Validate duplicate attacker IDs and CR 701.43 exert inputs prior to
committing declared attackers. Pure read-only check. -/
def validateDeclaredAttackerInputs (g : Game) (ids : Array ObjectId)
    (exertAttackers : Array ObjectId) : Except String Unit := do
  let mut seenAttackers : Array ObjectId := #[]
  for id in ids do
    if seenAttackers.contains id then
      throw "Duplicate attacker declared"
    seenAttackers := seenAttackers.push id
  let mut seenExert : Array ObjectId := #[]
  for exId in exertAttackers do
    if seenExert.contains exId then
      throw "Duplicate exerted attacker declared (CR 701.43d)"
    seenExert := seenExert.push exId
    if !ids.contains exId then
      throw "Can only exert a creature as it is declared as an attacker (CR 701.43d)"
    let some eo := g.findObject? exId | throw "no such object"
    if !g.canExertAsItAttacks eo then
      throw s!"{g.name eo} cannot be exerted as it attacks (CR 701.43)"

/-- Non-deduplicated active `.gameRule (.mustAttackOtherThan ..)` exclusions on `o` (CR 508.1d):
each separate resolving effect (e.g. two copies of Maximum Carnage from the same player) creates
its own "attacks each combat if able" and "attacks a player other than that player if able"
requirements. -/
private def allMustAttackOtherThanExclusions (g : Game) (o : GameObject) : Array PlayerId := Id.run do
  let mut excluded : Array PlayerId := #[]
  for (_, s) in g.activeEffects do
    match s with
    | .gameRule (.mustAttackOtherThan ctrl scope excl) d =>
      if g.durationActive d && g.evalStaticPredFull o ctrl o scope.pred then
        excluded := excluded.push excl
    | _ => pure ()
  return excluded

/-- Collect all active CR 508.1d "must attack [player] (or a planeswalker they control)
with at least one creature if able" requirements (`Trove of Temptation`) applying to `p`. -/
@[noinline] private def collectTroveAttackReqs (g : Game) (p : PlayerId) : Array (PlayerId × Bool) := Id.run do
  let mut reqs : Array (PlayerId × Bool) := #[]
  for src in g.battlefieldAndEmblems do
    let srcCtrl := (g.controllerOf src).getD src.owner
    let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
    for ab in g.staticAbilities src do
      let rules : Array (Option Condition × RuleModification) :=
        match ab with
        | .ruleModifying cond? rule => rule.flatten.map (cond?, ·)
        | .continuous cond? _ mod =>
          mod.flatten.foldl (fun acc m =>
            match m with
            | .applyRule rule => acc ++ rule.flatten.map (cond?, ·)
            | _ => acc) #[]
        | _ => #[]
      for (cond?, r) in rules do
        if cond?.all (EvalExpr.evalCondition g env) then
          match r with
          | .combat (.mustAttackWithAtLeastOne who target includePws) =>
            if EvalExpr.matchesPlayerFilter g env who p then
              for reqP in EvalExpr.evalPlayerFilter g env target do
                if g.isLivingOpponentOf p reqP then
                  reqs := reqs.push (reqP, includePws)
          | _ => pure ()
  return reqs

/-- Validate one declared attacker at index `i < ids.size` against legality,
targets, and restrictions (CR 508.1a–d), returning its `attackersDeclared`
entry and per-attacker tap/exert/log step. Pure read-only check. -/
def collectDeclaredAttackerOne (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (defender : Option PlayerId) (each : Array (Option PlayerId))
    (planeswalkers : Array (Option ObjectId)) (i : Nat) :
    Except String ((EventObject × AttackTarget) × (ObjectId × PlayerId × Option GameObject)) := do
  let some id := ids[i]? | throw "no such object"
  let some o := g.findObject? id | throw "no such object"
  if !g.canAttack o then
    throw s!"{g.name o} cannot attack"
  if ids.size == 1 && g.hasCantAttackAlone o then
    throw s!"{g.name o} can't attack alone"
  if ids.size > 1 && g.hasCanOnlyAttackAlone o then
    throw s!"{g.name o} can only attack alone"
  let want :=
    match each[i]? with
    | some (some d) => some d
    | some none => defender
    | none => defender
  let pw? ←
    match planeswalkers[i]? with
    | some (some pwId) =>
      match g.findObject? pwId with
      | some pw =>
        if !pw.isOnBattlefield then
          throw s!"{g.name pw} is not on the battlefield"
        else if g.isPlaneswalker pw then
          if !(g.livingOpponents p).any (fun pl => g.controlledBy pw pl.id) then
            throw s!"{g.name pw} isn't controlled by an opponent (CR 508.1b)"
          else pure (some pw)
        else if g.isBattle pw then
          let defP := pw.status.protector.orElse (fun _ => g.controllerOf pw)
          if !(g.livingOpponents p).any (fun pl => defP == some pl.id) then
            throw s!"{g.name pw} isn't protected by an opponent (CR 310.9b / 508.1b)"
          else pure (some pw)
        else
          throw s!"{g.name pw} is not a planeswalker or battle on the battlefield"
      | none => throw "no such planeswalker or battle"
    | _ => pure none
  match pw? with
  | some pw =>
    if g.isPlaneswalker pw && g.cantAttackJace p pw then
      throw s!"{g.name o} can't attack {g.name pw} this turn"
  | none => pure ()
  let dest ←
    match pw? with
    | some pw =>
      if g.isBattle pw then
        pure ((pw.status.protector.orElse (fun _ => g.controllerOf pw)).getD pw.owner)
      else
        pure ((g.controllerOf pw).getD pw.owner)
    | none => g.resolveAttackDestination p want
  if g.playerCantAttackTarget p dest pw?.isSome then
    throw s!"{g.playerName p} can't attack {g.playerName dest}"
  if g.creatureCantAttackDest o dest pw?.isSome pw? then
    throw s!"{g.name o} can't attack {g.playerName dest}"
  if pw?.isNone && g.hasFlying o && g.leftoverFlyingRestriction dest then
    throw s!"{g.name o} can't attack {g.playerName dest}"
  let goaders := g.effectiveGoadersOf o
  let avoidPlayers := goaders ++ allMustAttackOtherThanExclusions g o
  if !avoidPlayers.isEmpty && (collectTroveAttackReqs g p).isEmpty then
    let satisfied :=
      if pw?.isNone then (avoidPlayers.filter (· != dest)).size else 0
    let maxSatisfiable :=
      (g.livingOpponents p).foldl (fun best opp =>
        if g.attackTaxForCreature o opp.id false == 0 &&
            !g.playerCantAttackTarget p opp.id &&
            !g.creatureCantAttackDest o opp.id false &&
            !(g.hasFlying o && g.leftoverFlyingRestriction opp.id) then
          max best (avoidPlayers.filter (· != opp.id)).size
        else best) 0
    if satisfied < maxSatisfiable then
      if !goaders.isEmpty then
        throw s!"{g.name o} is goaded and must attack a player other than its goader if able (CR 701.15b)"
      else
        throw s!"{g.name o} must attack a player other than the excluded player if able (CR 508.1d)"
  let target : AttackTarget :=
    match pw? with
    | some pw => if g.isBattle pw then .battle pw.id else .planeswalker pw.id
    | none => .player dest
  return (({ (g.snapshot o) with attacking := true, attackingTarget := some target, attackingDefendingPlayer? := some dest }, target),
    (id, dest, pw?))

/-- Validate each declared attacker in `ids` against legality, targets, and
restrictions (CR 508.1a–d), collecting the simultaneous `attackersDeclared`
event pairs and per-attacker tap/exert/log steps. Pure read-only fold. -/
def collectDeclaredAttackers (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (defender : Option PlayerId) (each : Array (Option PlayerId))
    (planeswalkers : Array (Option ObjectId)) :
    Except String (Array (EventObject × AttackTarget) × Array (ObjectId × PlayerId × Option GameObject)) :=
  (Array.finRange ids.size).foldlM (fun (decls, steps) i => do
    let (d, s) ← g.collectDeclaredAttackerOne p ids defender each planeswalkers i.val
    return (decls.push d, steps.push s)) (#[], #[])

/-- Exact maximum-weight capacity-constrained bipartite assignment (successive longest
augmenting path via Bellman-Ford): assigns at most `globalCap` left items (`0 .. nL - 1`) to
right buckets (`0 .. bucketCaps.size - 1`, each with capacity `bucketCaps[j]`), using directed
weighted edges `(i, j, w)` with `w > 0`. Used by CR 508.1d solo vs. non-solo attack-requirement
maximization so per-player and per-planeswalker caps never inflate the group maximum. -/
private def maxWeightAssignCap (nL : Nat) (bucketCaps : Array Nat)
    (weightedEdges : Array (Nat × Nat × Nat)) (globalCap : Nat) : Nat := Id.run do
  let nR := bucketCaps.size
  if globalCap == 0 || nL == 0 || nR == 0 || weightedEdges.isEmpty then
    return 0
  let sink := 1 + nL + nR
  let nNodes := sink + 1
  let addEdge (es : Array (Nat × Nat × Nat × Int)) (u v cap : Nat) (w : Int) :=
    (es.push (u, v, cap, w)).push (v, u, 0, -w)
  let mut edges : Array (Nat × Nat × Nat × Int) := #[]
  for i in [0 : nL] do
    edges := addEdge edges 0 (1 + i) 1 0
  for hR : j in [0 : nR] do
    let bCap := bucketCaps[j]'hR.upper
    if bCap > 0 then
      edges := addEdge edges (1 + nL + j) sink bCap 0
  for (i, j, w) in weightedEdges do
    if i < nL && j < nR && w > 0 then
      edges := addEdge edges (1 + i) (1 + nL + j) 1 (Int.ofNat w)
  let mut totalWeight : Nat := 0
  for _ in [0 : globalCap] do
    let mut dist : Array (Option Int) :=
      (Array.replicate nNodes none).setIfInBounds 0 (some 0)
    let mut parentEdge : Array (Option Nat) := Array.replicate nNodes none
    for _ in [0 : nNodes - 1] do
      let mut changed := false
      for hE : ei in [0 : edges.size] do
        let (u, v, cap, w) := edges[ei]'hE.upper
        if cap > 0 then
          if let some du := dist.getD u none then
            let cand := du + w
            if (dist.getD v none).all (fun dv => cand > dv) then
              dist := dist.setIfInBounds v (some cand)
              parentEdge := parentEdge.setIfInBounds v (some ei)
              changed := true
      if !changed then break
    match dist.getD sink none with
    | some d =>
      if d ≤ 0 then break
      totalWeight := totalWeight + d.toNat
      let mut cur := sink
      for _ in [0 : nNodes] do
        if cur == 0 then break
        match parentEdge.getD cur none with
        | none => break
        | some ei =>
          let (u, v, cap, w) := edges.getD ei (0, 0, 0, 0)
          edges := edges.setIfInBounds ei (u, v, cap - 1, w)
          let rev := if ei % 2 == 0 then ei + 1 else ei - 1
          let (ru, rv, rcap, rw) := edges.getD rev (0, 0, 0, 0)
          edges := edges.setIfInBounds rev (ru, rv, rcap + 1, rw)
          cur := u
    | none => break
  return totalWeight

/-- True when `id` was declared as an attacker in an *earlier* combat phase this turn,
ignoring the current declaration's `attackersDeclared` event (which has already been recorded
in `g.events` by the time `validatePostDeclarationCombatRules` runs for creatures in `ids`). -/
private def declaredAsAttackerBeforeThisDecl (g : Game) (ids : Array ObjectId)
    (id : ObjectId) : Bool :=
  if !ids.contains id then
    g.declaredAsAttackerThisTurn id
  else
    let (lo, hi) := g.turnEventRange g.turnNumber
    let count := GameEvent.foldTurnRange g.events g.turnNumber 0 (fun n e =>
      match e.change with
      | .rules (.combat (.attackersDeclared _ decls)) =>
        if decls.any (fun (attacker, _) => attacker.id == some id) then n + 1 else n
      | _ => n) lo hi
    count > 1

/-- Count distinct "attacks each combat if able" / "attacks or blocks this turn if able"
requirements on `o` (CR 508.1d) as of pre-declaration state, mirroring `Game.hasAttacksIfAble`
while counting each separate active effect and static rule instance rather than collapsing
them to a Bool. -/
private def attacksIfAbleReqCount (g : Game) (ids : Array ObjectId) (o : GameObject) : Nat := Id.run do
  let notYetInCombat := !(declaredAsAttackerBeforeThisDecl g ids o.id || g.declaredAsBlockerThisTurn o.id)
  let mut count : Nat := 0
  for (_, s) in g.activeEffects do
    match s with
    | .gameRule (.mustAttackOrBlockIfAble oid) d =>
      if oid == o.id && g.durationActive d && notYetInCombat then
        count := count + 1
    | _ => pure ()
  let checkRule (src : GameObject) (srcCtrl : PlayerId)
      (cond? : Option Condition) (outerScope? : Option ObjectFilter)
      (r : RuleModification) : Bool :=
    cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
      match r with
      | .combat (.attacksEachCombatIfAble rs none unlessCond? _ none false) =>
        let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
        g.ruleScopeMatches src srcCtrl o outerScope? rs &&
          !(unlessCond?.any (EvalExpr.evalCondition g env))
      | .combat (.mustAttackOrBlockIfAble rs) =>
        notYetInCombat && g.ruleScopeMatches src srcCtrl o outerScope? rs
      | _ => false
  for src in g.battlefield do
    let srcCtrl := g.controllerOf src |>.getD src.owner
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? rule =>
        for r in rule.flatten do
          if checkRule src srcCtrl cond? none r then
            count := count + 1
      | .continuous cond? sc mod =>
        for m in mod.flatten do
          match m with
          | .applyRule r =>
            for rl in r.flatten do
              if checkRule src srcCtrl cond? (some sc) rl then
                count := count + 1
          | _ => pure ()
      | _ => pure ()
  return count

/-- CR 508.1d / 701.15b–c: Exact cost-free attack-requirement maximization comparing legal solo
(`canOnlyAttackAlone`) vs. non-solo declarations, counting each "attacks if able", goad, and
"other than" exclusion requirement individually and respecting per-player, per-planeswalker,
and global attacker caps. Returns `(bestSolo, bestNonSolo, declaredReqs, declaredSoloMeetsMax)`. -/
private def computeSoloVsGroupCombat (g : Game) (p : PlayerId) (ids : Array ObjectId) :
    Nat × Nat × Nat × Bool :=
  let eligible := (g.permanentsOf p).filter fun c => ids.contains c.id || g.canAttack c
  let soloElig := eligible.filter g.hasCanOnlyAttackAlone
  if soloElig.isEmpty then (0, 0, 0, false)
  else
    let baseMustFor (c : GameObject) : Nat :=
      if g.hasCostFreeLegalAttackTarget c && !g.everyAttackCosts c then
        attacksIfAbleReqCount g ids c +
          (g.effectiveGoadersOf c).size +
          (allMustAttackOtherThanExclusions g c).size
      else 0
    let playerReqScore (c : GameObject) (q : PlayerId) : Nat :=
      let avoid := g.effectiveGoadersOf c ++ allMustAttackOtherThanExclusions g c
      baseMustFor c +
        (avoid.filter (· != q)).size +
        ((g.requiredAttackPlayers c).filter (·.contains q)).size
    let canAttackPwCostFree (c : GameObject) (plId : PlayerId) (pw : GameObject) : Bool :=
      g.attackTaxForCreature c plId true (some pw) == 0 &&
        !(g.cantAttackJace p pw) &&
        !g.playerCantAttackTarget p plId true &&
        !g.creatureCantAttackDest c plId true (some pw)
    let opps := g.livingOpponents p
    let maxReqsFor (c : GameObject) : Nat :=
      let bestPl : Nat :=
        opps.foldl (fun best pl =>
          if g.maxAttackersAtPlayer pl.id != some 0 && g.canAttackPlayerCostFree c p pl.id then
            max best (playerReqScore c pl.id)
          else best) 0
      let bm := baseMustFor c
      if bm == 0 || bestPl ≥ bm then bestPl
      else
        let hasPw := opps.any fun pl =>
          (g.permanentsOf pl.id).any fun pw =>
            g.isPlaneswalker pw && canAttackPwCostFree c pl.id pw
        if hasPw then bm else bestPl
    let nonSoloElig := eligible.filter (fun c => !g.hasCanOnlyAttackAlone c)
    let bestSolo : Nat :=
      if g.maxAttackersEachCombat? == some 0 then 0
      else soloElig.foldl (fun b c => max b (maxReqsFor c)) 0
    let reqNonSolo := nonSoloElig.filter fun c => maxReqsFor c > 0
    let globalCap : Nat :=
      min reqNonSolo.size (g.maxAttackersEachCombat?.getD reqNonSolo.size)
    let bestNonSolo : Nat :=
      if globalCap == 0 || reqNonSolo.isEmpty then 0
      else
        let buckets : Array (Option PlayerId × Option (PlayerId × GameObject) × Nat) :=
          opps.foldl (fun acc pl =>
            let plCap := min reqNonSolo.size ((g.maxAttackersAtPlayer pl.id).getD reqNonSolo.size)
            let acc := if plCap > 0 then acc.push (some pl.id, none, plCap) else acc
            (g.permanentsOf pl.id).foldl (fun acc2 pw =>
              if g.isPlaneswalker pw then
                let pwCap := if g.planeswalkerAttackedByOneAtMost pw then 1 else reqNonSolo.size
                acc2.push (none, some (pl.id, pw), pwCap)
              else acc2) acc) #[]
        let bucketCaps := buckets.map fun (_, _, cap) => cap
        let weightedEdges : Array (Nat × Nat × Nat) := Id.run do
          let mut out : Array (Nat × Nat × Nat) := #[]
          let mut i : Nat := 0
          for c in reqNonSolo do
            let bm := baseMustFor c
            let mut j : Nat := 0
            for (plOpt, pwOpt, _) in buckets do
              let w : Nat :=
                match plOpt, pwOpt with
                | some q, none =>
                  if g.canAttackPlayerCostFree c p q then playerReqScore c q else 0
                | none, some (plId, pw) =>
                  if bm > 0 && canAttackPwCostFree c plId pw then bm else 0
                | _, _ => 0
              if w > 0 then
                out := out.push (i, j, w)
              j := j + 1
            i := i + 1
          return out
        maxWeightAssignCap reqNonSolo.size bucketCaps weightedEdges globalCap
    let declaredReqs : Nat :=
      ids.foldl (fun acc id =>
        acc + match g.findObject? id with
          | some a =>
            match a.status.attackingTarget with
            | some (.player q) => playerReqScore a q
            | _ => baseMustFor a
          | none => 0) 0
    let declaredSoloMeetsMax : Bool :=
      ids.size == 1 && (ids[0]?.bind g.findObject?).any fun a =>
        g.hasCanOnlyAttackAlone a && declaredReqs ≥ max bestSolo bestNonSolo && declaredReqs > 0
    (bestSolo, bestNonSolo, declaredReqs, declaredSoloMeetsMax)

/-- Exact maximum-weight flow over a layered DAG requiring at least 2 units of flow
(and at most `globalCap` units), using successive longest augmenting paths (Bellman-Ford).
Because the initial graph has no positive cycles, step `f` produces the exact maximum weight
among all feasible integral flows of size `f`; taking the maximum over `2 ≤ f ≤ globalCap`
enforces the `cantAttackAlone` companion requirement while scoring shared capacity-1 Trove
bonus edges across each opponent's player and planeswalker destinations with zero exponential
enumeration. -/
private def maxWeightFlowAtLeastTwo (nNodes sink : Nat)
    (initEdges : Array (Nat × Nat × Nat × Int)) (globalCap : Nat) : Nat := Id.run do
  if globalCap < 2 || nNodes ≤ 1 || initEdges.isEmpty then
    return 0
  let mut edges := initEdges
  let mut curWeight : Int := 0
  let mut bestMulti : Nat := 0
  for step in [1 : globalCap + 1] do
    let mut dist : Array (Option Int) :=
      (Array.replicate nNodes none).setIfInBounds 0 (some 0)
    let mut parentEdge : Array (Option Nat) := Array.replicate nNodes none
    for _ in [0 : nNodes - 1] do
      let mut changed := false
      for hE : ei in [0 : edges.size] do
        let (u, v, cap, w) := edges[ei]'hE.upper
        if cap > 0 then
          if let some du := dist.getD u none then
            let cand := du + w
            if (dist.getD v none).all (fun dv => cand > dv) then
              dist := dist.setIfInBounds v (some cand)
              parentEdge := parentEdge.setIfInBounds v (some ei)
              changed := true
      if !changed then break
    match dist.getD sink none with
    | none => break
    | some d =>
      if step > 2 && d ≤ 0 then break
      curWeight := curWeight + d
      let mut cur := sink
      for _ in [0 : nNodes] do
        if cur == 0 then break
        match parentEdge.getD cur none with
        | none => break
        | some ei =>
          let (u, v, cap, w) := edges.getD ei (0, 0, 0, 0)
          edges := edges.setIfInBounds ei (u, v, cap - 1, w)
          let rev := if ei % 2 == 0 then ei + 1 else ei - 1
          let (ru, rv, rcap, rw) := edges.getD rev (0, 0, 0, 0)
          edges := edges.setIfInBounds rev (ru, rv, rcap + 1, rw)
          cur := u
      if step ≥ 2 && curWeight > 0 then
        bestMulti := max bestMulti curWeight.toNat
  return bestMulti

private def addFlowEdge (es : Array (Nat × Nat × Nat × Int)) (u v cap : Nat) (w : Int) :
    Array (Nat × Nat × Nat × Int) :=
  (es.push (u, v, cap, w)).push (v, u, 0, -w)

@[noinline] private def bestMultiTroveScore (g : Game)
    (nonSoloElig : Array GameObject) (opps : Array Player)
    (oppBattles : Array (PlayerId × GameObject)) (globalCap : Nat)
    (indPlayerScore : GameObject → PlayerId → Nat)
    (indObjScore : GameObject → GameObject → Nat)
    (canAttackPlayerCF : GameObject → PlayerId → Bool)
    (canAttackPwCF : GameObject → PlayerId → GameObject → Bool)
    (canAttackBattleCF : GameObject → PlayerId → GameObject → Bool)
    (trovePlOnly troveWithPw : PlayerId → Nat) : Nat := Id.run do
  let nC := nonSoloElig.size
  if globalCap < 2 || nC < 2 then return 0
  -- Node 0 = source, node 1 = sink, nodes [2 .. 2 + nC) = creatures, remaining nodes = dests/groups.
  let sink : Nat := 1
  let mut nextNode : Nat := 2 + nC
  let mut edges : Array (Nat × Nat × Nat × Int) := #[]
  for ci in [0 : nC] do
    edges := addFlowEdge edges 0 (2 + ci) 1 0
  for pl in opps do
    let gNode := nextNode
    nextNode := nextNode + 1
    let wAny := troveWithPw pl.id
    if wAny > 0 then
      edges := addFlowEdge edges gNode sink 1 (Int.ofNat wAny)
      if globalCap > 1 then
        edges := addFlowEdge edges gNode sink (globalCap - 1) 0
    else
      edges := addFlowEdge edges gNode sink globalCap 0
    let plCap := min globalCap ((g.maxAttackersAtPlayer pl.id).getD globalCap)
    if plCap > 0 then
      let dNode := nextNode
      nextNode := nextNode + 1
      let wPl := trovePlOnly pl.id
      if wPl > 0 then
        edges := addFlowEdge edges dNode gNode 1 (Int.ofNat wPl)
        if plCap > 1 then
          edges := addFlowEdge edges dNode gNode (plCap - 1) 0
      else
        edges := addFlowEdge edges dNode gNode plCap 0
      for hC : ci in [0 : nC] do
        let c := nonSoloElig[ci]'hC.upper
        if canAttackPlayerCF c pl.id then
          edges := addFlowEdge edges (2 + ci) dNode 1 (Int.ofNat (indPlayerScore c pl.id))
    for pw in (g.permanentsOf pl.id).filter g.isPlaneswalker do
      let pwCap := if g.planeswalkerAttackedByOneAtMost pw then 1 else globalCap
      let dNode := nextNode
      nextNode := nextNode + 1
      edges := addFlowEdge edges dNode gNode pwCap 0
      for hC : ci in [0 : nC] do
        let c := nonSoloElig[ci]'hC.upper
        if canAttackPwCF c pl.id pw then
          edges := addFlowEdge edges (2 + ci) dNode 1 (Int.ofNat (indObjScore c pw))
  for (protId, bat) in oppBattles do
    let dNode := nextNode
    nextNode := nextNode + 1
    edges := addFlowEdge edges dNode sink globalCap 0
    for hC : ci in [0 : nC] do
      let c := nonSoloElig[ci]'hC.upper
      if canAttackBattleCF c protId bat then
        edges := addFlowEdge edges (2 + ci) dNode 1 (Int.ofNat (indObjScore c bat))
  return maxWeightFlowAtLeastTwo nextNode sink edges globalCap

/-- Attack tax for `attacker` attacking battle `bat` protected by `protector` (CR 508.1h / 310.8):
taxes covering "you" or "you or planeswalkers you control" (`attackTax` / `attackPlaneswalkerTax`)
do not apply to battles, so battle attacks are untaxed (`0`). Shared by `commitDeclaredAttackersWith`
and `validateTroveAttackRequirements` so cost-free feasibility always matches charged attack taxes. -/
def attackTaxForBattle (_g : Game) (_attacker : GameObject) (_protector : PlayerId)
    (_bat : GameObject) : Nat := 0

/-- CR 508.1d: Validate all active `mustAttackWithAtLeastOne` (`Trove of Temptation`)
requirements jointly with all competing individual creature requirements (`mustAttackIfAble`,
goad, `mustAttackOtherThan`, `requiredAttackPlayers`, `requiredAttackObjects`), solo-only and
`cantAttackAlone` restrictions, per-player/per-planeswalker caps, and global attacker caps.
Evaluates all feasibility and requirement maxima against the pre-declaration state `gPre`
(before `attackersDeclared` / tapping are recorded) and reads only the proposed assignments
from `g`. -/
@[noinline] private def validateTroveAttackRequirements (g gPre : Game) (p : PlayerId)
    (ids : Array ObjectId) (troveReqs : Array (PlayerId × Bool)) : Except String Unit := do
  if troveReqs.isEmpty then return ()
  let eligible := (gPre.permanentsOf p).filter fun c => ids.contains c.id || gPre.canAttack c
  if eligible.isEmpty || gPre.maxAttackersEachCombat? == some 0 then return ()
  let opps := gPre.livingOpponents p
  let baseMustFor (c : GameObject) : Nat :=
    attacksIfAbleReqCount gPre #[] c +
      (gPre.effectiveGoadersOf c).size +
      (allMustAttackOtherThanExclusions gPre c).size
  let indPlayerScore (c : GameObject) (q : PlayerId) : Nat :=
    let avoid := gPre.effectiveGoadersOf c ++ allMustAttackOtherThanExclusions gPre c
    baseMustFor c +
      (avoid.filter (· != q)).size +
      ((gPre.requiredAttackPlayers c).filter (·.contains q)).size
  let indObjScore (c : GameObject) (obj : GameObject) : Nat :=
    baseMustFor c +
      ((gPre.requiredAttackObjects c).filter (· == obj.id)).size
  let canAttackPlayerCF (c : GameObject) (q : PlayerId) : Bool :=
    gPre.maxAttackersAtPlayer q != some 0 && gPre.canAttackPlayerCostFree c p q
  let canAttackPwCF (c : GameObject) (plId : PlayerId) (pw : GameObject) : Bool :=
    gPre.attackTaxForCreature c plId true (some pw) == 0 &&
      !(gPre.cantAttackJace p pw) &&
      !gPre.playerCantAttackTarget p plId true &&
      !gPre.creatureCantAttackDest c plId true (some pw)
  let canAttackBattleCF (c : GameObject) (protId : PlayerId) (bat : GameObject) : Bool :=
    gPre.attackTaxForBattle c protId bat == 0 &&
      !gPre.playerCantAttackTarget p protId true &&
      !gPre.creatureCantAttackDest c protId true (some bat)
  let oppBattles : Array (PlayerId × GameObject) :=
    gPre.battlefield.filterMap fun bat =>
      if gPre.isBattle bat then
        let prot := (bat.status.protector.orElse (fun _ => gPre.controllerOf bat)).getD bat.owner
        if gPre.isLivingOpponentOf p prot then some (prot, bat) else none
      else none
  let trovePlOnly (q : PlayerId) : Nat :=
    (troveReqs.filter (fun (rp, incPw) => rp == q && !incPw)).size
  let troveWithPw (q : PlayerId) : Nat :=
    (troveReqs.filter (fun (rp, incPw) => rp == q && incPw)).size
  -- Score the actual declaration `ids` on both individual requirements and Trove requirements,
  -- reading assigned targets from `g` and evaluating requirement counts on pre-declaration `gPre`.
  let declaredInd : Nat :=
    ids.foldl (fun acc id =>
      acc + match g.findObject? id, gPre.findObject? id with
        | some aPost, some aPre =>
          match aPost.status.attackingTarget with
          | some (.player q) => indPlayerScore aPre q
          | some (.planeswalker pwId) =>
            match gPre.findObject? pwId with
            | some pw => indObjScore aPre pw
            | none => baseMustFor aPre
          | some (.battle batId) =>
            match gPre.findObject? batId with
            | some bat => indObjScore aPre bat
            | none => baseMustFor aPre
          | none => baseMustFor aPre
        | _, _ => 0) 0
  let declaredTrove : Nat :=
    (troveReqs.filter fun (reqP, incPw) =>
      let reqPws := if incPw then (gPre.permanentsOf reqP).filter gPre.isPlaneswalker else #[]
      ids.any fun aid =>
        match g.findObject? aid with
        | some a =>
          a.status.attackingTarget == some (.player reqP) ||
            (incPw &&
              a.status.attackingPlaneswalker?.any fun pwid =>
                reqPws.any (·.id == pwid))
        | none => false).size
  let declaredTotal := declaredInd + declaredTrove
  -- 1. Best legal cost-free solo (1-attacker) declaration: excludes `hasCantAttackAlone` creatures
  --    because a creature that can't attack alone can never form a legal 1-attacker declaration.
  let bestSolo : Nat :=
    eligible.foldl (fun best c =>
      if gPre.hasCantAttackAlone c then best
      else
        let bPl := opps.foldl (fun b pl =>
          if canAttackPlayerCF c pl.id then
            max b (indPlayerScore c pl.id + trovePlOnly pl.id + troveWithPw pl.id)
          else b) best
        let bPw := opps.foldl (fun b pl =>
          let tw := troveWithPw pl.id
          ((gPre.permanentsOf pl.id).filter gPre.isPlaneswalker).foldl (fun b2 pw =>
            if canAttackPwCF c pl.id pw then
              max b2 (indObjScore c pw + tw)
            else b2) b) bPl
        oppBattles.foldl (fun b (protId, bat) =>
          if canAttackBattleCF c protId bat then
            max b (indObjScore c bat)
          else b) bPw) 0
  -- 2. Best legal cost-free multi-attacker (≥ 2 attackers) declaration via exact 4-layer DAG
  --    flow (`S -> Creature -> Destination -> OppTroveGroup -> T`), enforcing `cantAttackAlone`
  --    companions (`flow ≥ 2`), excluding `canOnlyAttackAlone`, respecting global/per-player/per-PW
  --    caps, and awarding each opponent's Trove-with-PW bonus via a single shared capacity-1 edge.
  let nonSoloElig := eligible.filter (fun c => !gPre.hasCanOnlyAttackAlone c)
  let globalCap : Nat :=
    min nonSoloElig.size (gPre.maxAttackersEachCombat?.getD nonSoloElig.size)
  let bestNonSolo : Nat :=
    bestMultiTroveScore gPre nonSoloElig opps oppBattles globalCap
      indPlayerScore indObjScore canAttackPlayerCF canAttackPwCF canAttackBattleCF
      trovePlOnly troveWithPw
  let overallMax := max bestSolo bestNonSolo
  if declaredTotal < overallMax then
    throw "Attack declaration does not satisfy the maximum number of attack requirements (CR 508.1d)"

/-- Validate whole-declaration combat caps and attack requirements (CR 508.1c–d).
Pure read-only check. -/
def validatePostDeclarationCombatRules (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (gPre? : Option Game := none) :
    Except String Unit := do
  -- Global attacker cap (CR 508.1c, e.g. Dueling Grounds).
  if let some cap := g.maxAttackersEachCombat? then
    let totalAttackers := (g.battlefield.filter (·.status.attacking)).size
    if totalAttackers > cap then
      throw s!"No more than {cap} creature(s) can attack each combat"
  -- Tomik, Orzhov Lawmage (ruling 834) & Mirri, Weatherlight Duelist: checked on the whole declaration.
  for pw in g.battlefield do
    if g.isPlaneswalker pw && g.planeswalkerAttackedByOneAtMost pw then
      let n := (g.battlefield.filter (fun a =>
        a.status.attacking && a.status.attackingPlaneswalker? == some pw.id)).size
      if n > 1 then
        throw s!"No more than one creature can attack {g.name pw} each combat"
  for pl in g.livingOpponents p do
    if let some cap := g.maxAttackersAtPlayer pl.id then
      let n := (g.battlefield.filter (fun a =>
        a.status.attacking && a.status.attackingTarget == some (.player pl.id))).size
      if n > cap then
        throw s!"No more than {cap} creature(s) can attack {pl.name} each combat"
  -- CR 508.1d (`Trove of Temptation`): when one or more `mustAttackWithAtLeastOne`
  -- requirements apply to `p`, defer all competing CR 508.1d requirement checks (solo-only,
  -- `mustAttackIfAble`, goad, `mustAttackOtherThan`, `requiredAttackPlayers`,
  -- `requiredAttackObjects`, and Troves) to the unified joint maximizer so competing
  -- individual requirements never reject a declaration that maximizes total requirements.
  let gPre := gPre?.getD g
  let troveReqs := collectTroveAttackReqs gPre p
  if !troveReqs.isEmpty then
    validateTroveAttackRequirements g gPre p ids troveReqs
    return ()
  let globalCapReached : Bool :=
    match g.maxAttackersEachCombat? with
    | some cap => (g.battlefield.filter (·.status.attacking)).size ≥ cap
    | none => false
  let computeSoloVsGroup : Unit → Nat × Nat × Nat × Bool := fun () =>
    computeSoloVsGroupCombat g p ids
  if ids.size == 1 then
    if let some a := ids[0]?.bind g.findObject? then
      if g.hasCanOnlyAttackAlone a then
        let (bestSolo, bestNonSolo, declaredReqs, _) := computeSoloVsGroup ()
        let overallMax := max bestSolo bestNonSolo
        if overallMax > 0 && declaredReqs < overallMax then
          throw s!"Attacking alone with {g.name a} does not satisfy the maximum number of attack requirements (CR 508.1d)"
  for o in g.permanentsOf p do
    if g.mustAttackIfAble o && !ids.contains o.id then
      let (bestSolo, bestNonSolo, declaredReqs, declaredSoloMeetsMax) := computeSoloVsGroup ()
      let excusedBySoloRule : Bool :=
        declaredSoloMeetsMax ||
          (g.hasCanOnlyAttackAlone o && !ids.isEmpty &&
            bestNonSolo ≥ bestSolo && declaredReqs ≥ bestSolo)
      let onlyBlockedByTomik :=
        globalCapReached || excusedBySoloRule ||
        !(g.livingOpponents p).any fun pl =>
          (g.attackTaxForCreature o pl.id false == 0 &&
            !g.playerCantAttackTarget p pl.id &&
            !g.creatureCantAttackDest o pl.id false &&
            !(g.hasFlying o && g.leftoverFlyingRestriction pl.id) &&
            (match g.maxAttackersAtPlayer pl.id with
             | some cap =>
               (g.battlefield.filter (fun a =>
                 a.status.attacking && a.status.attackingTarget == some (.player pl.id))).size < cap
             | none => true)) ||
          (g.permanentsOf pl.id).any fun pw =>
            g.isPlaneswalker pw &&
              g.attackTaxForCreature o pl.id true (some pw) == 0 &&
              !(g.cantAttackJace p pw) &&
              !g.playerCantAttackTarget p pl.id true &&
              !g.creatureCantAttackDest o pl.id true (some pw) &&
              !(g.planeswalkerAttackedByOneAtMost pw &&
                g.battlefield.any (fun a =>
                  a.status.attacking && a.status.attackingPlaneswalker? == some pw.id))
      if !onlyBlockedByTomik then
        throw s!"{g.name o} must attack if able"
    for allowed in g.requiredAttackPlayers o do
      let legalCostFree := allowed.filter fun q =>
        g.canAttackPlayerCostFree o p q &&
          (match g.maxAttackersAtPlayer q with
           | some cap =>
             (g.battlefield.filter (fun a =>
               a.status.attacking && a.status.attackingTarget == some (.player q))).size < cap
           | none => true)
      if !legalCostFree.isEmpty && !globalCapReached && (ids.contains o.id || g.canAttack o) then
        if !ids.contains o.id then
          let (bestSolo, bestNonSolo, declaredReqs, declaredSoloMeetsMax) := computeSoloVsGroup ()
          let excusedBySoloRule : Bool :=
            declaredSoloMeetsMax ||
              (g.hasCanOnlyAttackAlone o && !ids.isEmpty &&
                bestNonSolo ≥ bestSolo && declaredReqs ≥ bestSolo)
          if !excusedBySoloRule then
            throw s!"{g.name o} must attack if able"
        else
          let curObj := (g.findObject? o.id).getD o
          let okTarget :=
            match curObj.status.attackingTarget with
            | some (.player q) => allowed.contains q
            | _ => false
          if !okTarget then
            throw s!"{g.name o} must attack the required player if able"
    for tgtObjId in g.requiredAttackObjects o do
      if let some pw := g.findObject? tgtObjId then
        if pw.isOnBattlefield && g.isPlaneswalker pw then
          let pwCtrl := (g.controllerOf pw).getD pw.owner
          let legalCostFreePw :=
            g.isLivingOpponentOf p pwCtrl &&
            g.attackTaxForCreature o pwCtrl true (some pw) == 0 &&
            !g.cantAttackJace p pw &&
            !g.playerCantAttackTarget p pwCtrl true &&
            !g.creatureCantAttackDest o pwCtrl true (some pw) &&
            !(g.planeswalkerAttackedByOneAtMost pw &&
              g.battlefield.any (fun a =>
                a.status.attacking && a.status.attackingPlaneswalker? == some pw.id))
          if legalCostFreePw && !globalCapReached && (ids.contains o.id || g.canAttack o) then
            if !ids.contains o.id then
              let (bestSolo, bestNonSolo, declaredReqs, declaredSoloMeetsMax) := computeSoloVsGroup ()
              let excusedBySoloRule : Bool :=
                declaredSoloMeetsMax ||
                  (g.hasCanOnlyAttackAlone o && !ids.isEmpty &&
                    bestNonSolo ≥ bestSolo && declaredReqs ≥ bestSolo)
              if !excusedBySoloRule then
                throw s!"{g.name o} must attack {g.name pw} if able"
            else
              let curObj := (g.findObject? o.id).getD o
              if curObj.status.attackingPlaneswalker? != some tgtObjId then
                throw s!"{g.name o} must attack {g.name pw} if able"

/-- CR 508.2 (Noctis, Heir Apparent): fire "at the beginning of that player's next
declare attackers step" delayed triggers right after attackers are declared (even if none). -/
def fireNoctisDeclareAttackersTriggers (g : Game) : Game :=
  let noctisDts := g.delayedTriggers.filter fun dt =>
    match dt.kind with
    | .atOwnersNextDeclareAttackers oid _ _ _ =>
      g.stillInGame dt.controller && (g.findObject? oid).any (fun o => o.owner == g.activePlayer)
    | _ => false
  if !noctisDts.isEmpty then
    g.withBatch (some (.turnBased .declareAttackers)) fun g =>
      noctisDts.foldl (fun g dt =>
        let g := g.record (GameEvent.delayedTriggerExpired g.turnNumber dt (.turnBased .declareAttackers))
        let srcObj : GameObject :=
          match dt.kind with
          | .atOwnersNextDeclareAttackers oid _ _ _ =>
            (g.findObject? oid).orElse (fun _ => dt.source) |>.getD
              { id := noSourceSentinelId, printed := { name := "Delayed Trigger", types := #[] },
                owner := dt.controller, controller := some dt.controller, zone := .exile }
          | _ =>
            dt.source.getD
              { id := noSourceSentinelId, printed := { name := "Delayed Trigger", types := #[] },
                owner := dt.controller, controller := some dt.controller, zone := .exile }
        let ab : TriggeredAbility := TriggeredAbility.ofPattern (.stepBegins .declareAttackers (.player .you)) .noop
        g.recordReflexiveTrigger {
          controller := dt.controller
          source := srcObj
          ability := ab
          pattern := ab.pattern
          checked := true
          eventCause := some dt.cause
          delayedTrigger := some (dt.kind, dt.cause)
          delayedStepEnv := dt.stepEnv
        }) g
  else g

/-- CR 702.154a: Apply each chosen `(attackerId, enlistedCreatureId)` enlist pair
before `attackersDeclared` is recorded so attack triggers see `enlistedThisCombat`. -/
def applyDeclaredEnlistPairs (g : Game) (p : PlayerId)
    (enlistedPairs : Array (ObjectId × ObjectId)) : Game :=
  enlistedPairs.foldl (fun g (atkId, enlId) =>
    match g.findObject? atkId, g.findObject? enlId with
    | some atkObj, some enlObj =>
      if atkObj.isOnBattlefield && enlObj.isOnBattlefield && !enlObj.status.tapped then
        let g := g.record (GameEvent.tapped g.turnNumber (g.snapshot enlObj)
          (cause := .gameRule .enlist))
        -- `enlistedThisCombat` only toggles a combat flag without changing counters,
        -- zone, or card characteristics, and `atkObj` is already an attacking creature
        -- on the battlefield whose CR 702.176a impending state is in sync, so the
        -- `syncImpendingNotACreatureWith` tail of `changeObject` is a no-op here.
        let g := g.change (.object atkId (.enlistedThisCombat true))
        let g := g.logMsg s!"{g.name atkObj} enlists {g.name enlObj} (CR 702.154a)"
        let enlistEff : Effect := {
          body := .installEffect (.applyContinuous .untilEndOfTurn .this
            (.modifyPT (.objectStat .power .triggerSubject) (.const 0)))
        }
        let enlistAb : TriggeredAbility :=
          TriggeredAbility.mkTrigger (.attacks (.sameAs .this) .any false) enlistEff
        g.recordReflexiveTrigger {
          controller := p
          source := (g.findObject? atkId).getD atkObj
          ability := enlistAb
          pattern := enlistAb.pattern
          causeId := some enlId
          cause := some enlObj
          causeController := g.controllerOf enlObj
          checked := true
          eventCause := some (.gameRule .enlist)
        }
      else g
    | _, _ => g) g

/-- Commit validated attacker declarations together with any CR 702.154a `enlistedPairs`
(`(attackerId, enlistedCreatureId)`), tapping enlisted creatures and setting `enlistedThisCombat`
before `attackersDeclared` triggers check intervening-if clauses (Aradesh, the Founder). -/
def commitDeclaredAttackersWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (ids : Array ObjectId)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (exertAttackers : Array ObjectId := #[])
    (enlistedPairs : Array (ObjectId × ObjectId) := #[]) :
    Except String Game := do
  if g.pending != .declareAttackers || g.priorityInstead g.activePlayer != p then
    throw "Not time to declare attackers"
  g.validateDeclaredAttackerInputs ids exertAttackers
  let gPre := g
  let g ← g.withBatchM (some (.turnBased .declareAttackers)) fun g => do
    let (decls, steps) ← g.collectDeclaredAttackers p ids defender each planeswalkers
    let gPreTap := g
    let mut g := g.applyDeclaredEnlistPairs p enlistedPairs
    if !decls.isEmpty then
      let taggedDecls :=
        decls.map fun (eo, tgt) =>
          let otherDecl := decls.any (fun (eo', _) => eo'.id != eo.id)
          let otherLive := g.battlefield.any (fun x =>
            x.status.attacking && some x.id != eo.id)
          ({ eo with attackingAlone := !otherDecl && !otherLive }, tgt)
      g := g.record (GameEvent.attackersDeclared g.turnNumber p taggedDecls
        (cause := some (.turnBased .declareAttackers)))
    applyDeclaredAttackerSteps gPreTap g p steps exertAttackers
  let mut g := g
  g.validatePostDeclarationCombatRules p ids (some gPre)
  let tax := ids.foldl (fun acc id =>
    match g.findObject? id with
    | some o =>
      match o.status.attackingTarget with
      | some (.player d) => acc + g.attackTaxForCreature o d false
      | some (.planeswalker pwId) =>
        match g.findObject? pwId with
        | some pw =>
          let d := (g.controllerOf pw).getD pw.owner
          acc + g.attackTaxForCreature o d true (some pw)
        | none => acc
      | some (.battle batId) =>
        match g.findObject? batId with
        | some bat =>
          let d := (bat.status.protector.orElse (fun _ => g.controllerOf bat)).getD bat.owner
          acc + g.attackTaxForBattle o d bat
        | none => acc
      | none => acc
    | none => acc) 0
  if tax > 0 then
    if !(g.findPlayer? p).any (fun pl => pl.manaPool.canPay (ManaCost.ofGeneric tax)) then
      throw s!"{g.playerName p} must pay {tax} to attack"
    g ← g.payCost p (ManaCost.ofGeneric tax)
    g := g.logMsg s!"{g.playerName p} pays {tax} to attack"
  if ids.isEmpty then
    g := g.logMsg s!"{g.playerName p} does not attack"
  g := g.fireNoctisDeclareAttackersTriggers
  g := g.change (.pending .none)
  if g.tasks.isEmpty then
    g := g.promptTriggerTargetsIfNeeded
    if g.pending != .none then
      return g.ensureControlOwner p
  return drain (g.ensureControlOwner p) 0

def declareAttackersWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (ids : Array ObjectId)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (exertAttackers : Array ObjectId := #[]) :
    Except String Game := do
  -- Validate the declaration before offering any CR 702.154a Enlist choices.
  let enlistSlots : Array ObjectId :=
    ids.foldl (fun acc id =>
      match g.findObject? id with
      | some o =>
        let cnt := ((g.currentKeywords o).filter (· == .simple (.mechanic .enlist))).size
        acc ++ Array.replicate cnt id
      | none => acc) #[]
  if !enlistSlots.isEmpty then
    let cands := g.legalEnlistCandidates p ids #[]
    if !cands.isEmpty then
      let _ ← g.commitDeclaredAttackersWith (fun g _ => g) p ids defender each planeswalkers exertAttackers #[]
      match enlistSlots[0]? with
      | some firstAtk =>
        let restSlots := enlistSlots.extract 1 enlistSlots.size
        let atkName := (g.findObject? firstAtk).map g.name |>.getD "attacking creature"
        return g.beginResolutionChoice p
          (.chooseObjects {
            candidates := cands
            prompt := s!"may tap a creature to enlist with {atkName} (choose <id>), or decline"
            policy := .range 0 1 true
            defaultPick := .decline
            action := .enlistCreature firstAtk restSlots #[] p ids defender each planeswalkers exertAttackers
            liveZone? := some .battlefield
            requireUntapped := true
          })
          s!"{g.playerName p} may enlist a creature with {atkName} (CR 702.154a)"
      | none => pure ()
  g.commitDeclaredAttackersWith drain p ids defender each planeswalkers exertAttackers #[]

/-- Commit validated blocker assignments after CR 509.1d–f blocking costs (if any) have been paid:
record `blockersDeclared`, `becameBlocked`, and `remainedUnblocked` events (CR 509.1g–h),
advance `blockersQueue`, and drain the trampoline. -/
def commitDeclaredBlockersWith (g : Game) (drain : TrampolineDrain) (p : PlayerId)
    (assignments : Array (ObjectId × ObjectId)) (rest : Array PlayerId) : Game :=
  let g := g.withBatch (some (.turnBased .declareBlockers)) fun g => Id.run do
    let mut g := g
    let mut decls : Array (EventObject × ObjectId) := #[]
    let mut liveAssignments : Array (ObjectId × ObjectId) := #[]
    for (blockerId, attackerId) in assignments do
      match g.findObject? blockerId, g.findObject? attackerId with
      | some b, some a =>
        if b.isOnBattlefield && a.isOnBattlefield && a.status.attacking then
          decls := decls.push (g.snapshot b, attackerId)
          liveAssignments := liveAssignments.push (blockerId, attackerId)
      | _, _ => pure ()
    if !decls.isEmpty then
      g := g.record (GameEvent.blockersDeclared g.turnNumber p decls
        (cause := some (.turnBased .declareBlockers)))
    let mut blockedAttackers : Array ObjectId := #[]
    for (blockerId, attackerId) in liveAssignments do
      match g.findObject? blockerId, g.findObject? attackerId with
      | some b, some a =>
        if !blockedAttackers.contains attackerId then
          blockedAttackers := blockedAttackers.push attackerId
        g := g.logMsg s!"{g.name b} blocks {g.name a}"
      | _, _ => pure ()
    for attackerId in blockedAttackers do
      if let some a := g.findObject? attackerId then
        let bs := (liveAssignments.filter (·.2 == attackerId)).map (·.1)
        let blkSnaps := bs.filterMap fun bid => (g.findObject? bid).map g.snapshot
        g := g.record (GameEvent.becameBlocked g.turnNumber { (g.snapshot a) with blocked := true } bs
          (cause := some (.turnBased .declareBlockers)) (blockerSnapshots := blkSnaps))
    if rest.isEmpty then
      for o in g.battlefield do
        if o.status.attacking && !o.status.blocked then
          g := g.record (GameEvent.remainedUnblocked g.turnNumber (g.snapshot o)
            (cause := some (.turnBased .declareBlockers)))
    return g
  let g :=
    if assignments.isEmpty then g.logMsg s!"{g.playerName p} does not block"
    else g
  if rest.isEmpty then
    drain (g.changes #[.pending .none, .blockersQueue #[]] |>.ensureControlOwner g.activePlayer) 0
  else
    g.changes #[.pending .declareBlockers, .blockersQueue rest]

def declareBlockersWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (assignments : Array (ObjectId × ObjectId)) :
    Except String Game := do
  if g.pending != .declareBlockers then
    throw "Not time to declare blockers"
  let chooser := g.blockerChooser?.getD g.currentBlockersPlayer
  if p != chooser then
    throw "Only the defending player declares blockers"
  let p := g.currentBlockersPlayer
  let distinctBlockers : Array ObjectId := assignments.foldl (fun acc (bid, _) =>
    if acc.contains bid then acc else acc.push bid) #[]
  -- CR 509.1a: each creature can block at most `1 + additionalBlockCapacity` attackers,
  -- and cannot block the same attacker twice.
  let mut seenPairs : Array (ObjectId × ObjectId) := #[]
  for pair in assignments do
    if seenPairs.contains pair then
      throw "Duplicate blocker assignment"
    seenPairs := seenPairs.push pair
  for bid in distinctBlockers do
    if let some b := g.findObject? bid then
      let assignedCnt := (assignments.filter (·.1 == bid)).size
      let cap := 1 + g.additionalBlockCapacity b
      if b.status.blocking.size + assignedCnt > cap then
        throw s!"{g.name b} can't block more than {cap} creature(s)"
  if let some cap := g.maxBlockersForPlayer p then
    if distinctBlockers.size > cap then
      throw s!"{g.playerName p} can't block with more than {cap} creature(s) this combat"
  if let some cap := g.maxBlockersEachCombat? then
    let alreadyBlocking := (g.battlefield.filter (fun o => !o.status.blocking.isEmpty)).size
    if alreadyBlocking + distinctBlockers.size > cap then
      throw s!"No more than {cap} creature(s) can block each combat"
  -- CR 509.1a–c: validate legality, restrictions, evasion, menace, caps, and blocking requirements
  -- before locking blocking taxes (CR 509.1d).
  let gBefore := g
  let (gCommitted, rest) ← g.withBatchExcept (some (.turnBased .declareBlockers)) fun g => do
    let mut g := g
    let mut decls : Array (EventObject × ObjectId) := #[]
    for (blockerId, attackerId) in assignments do
      let some b := g.findObject? blockerId | throw "no such object"
      let some a := g.findObject? attackerId | throw "no such object"
      let defP := g.defendingPlayerOf a
      let onDefendingTeam :=
        (defP == p || g.areTeammates defP p) &&
          (g.controlledBy b p ||
            g.livingPlayers.any (fun m => g.areTeammates p m.id && g.controlledBy b m.id))
      if !onDefendingTeam || !g.canBlock b a then
        throw s!"{g.name b} cannot block {g.name a}"
      decls := decls.push (g.snapshot b, attackerId)
    if !decls.isEmpty then
      g := g.record (GameEvent.blockersDeclared g.turnNumber p decls
        (cause := some (.turnBased .declareBlockers)))
    let mut blockedAttackers : Array ObjectId := #[]
    for (blockerId, attackerId) in assignments do
      let some b := g.findObject? blockerId | throw "no such object"
      let some a := g.findObject? attackerId | throw "no such object"
      if !blockedAttackers.contains attackerId then
        blockedAttackers := blockedAttackers.push attackerId
      g := g.logMsg s!"{g.name b} blocks {g.name a}"
    for attackerId in blockedAttackers do
      let some a := g.findObject? attackerId | throw "no such object"
      let bs := (assignments.filter (·.2 == attackerId)).map (·.1)
      let blkSnaps := bs.filterMap fun bid => (g.findObject? bid).map g.snapshot
      g := g.record (GameEvent.becameBlocked g.turnNumber { (g.snapshot a) with blocked := true } bs
        (cause := some (.turnBased .declareBlockers)) (blockerSnapshots := blkSnaps))
    -- CR 509.1b / 702.111 / 805.10d / 810.7: enforce both `minBlockersRequired`
    -- and `maxBlockersAllowed` (`g.legalBlockerCount`) on the combined declaration.
    for o in g.battlefield do
      if o.status.attacking then
        let n := (g.blockersOf o.id).size
        let need := g.minBlockersRequired o
        if n > 0 && n < need then
          let word := if need == 2 then "two" else toString need
          throw s!"{g.name o} can't be blocked except by {word} or more creatures"
        if n > 0 && !g.legalBlockerCount o n then
          let cap := (g.maxBlockersAllowed o).getD 0
          throw s!"{g.name o} can't be blocked by more than {cap} creature(s)"
        if n > 0 && g.cantBeBlockedUnlessAllBlock o then
          let defP := gBefore.defendingPlayerOf o
          let allDefCreatures := gBefore.battlefield.filter fun c =>
            gBefore.isCreature c &&
              (gBefore.controlledBy c defP ||
                gBefore.livingPlayers.any (fun m => gBefore.areTeammates defP m.id && gBefore.controlledBy c m.id))
          let curBlockers := g.blockersOf o.id
          if !allDefCreatures.all (fun c => curBlockers.any (·.id == c.id)) then
            throw s!"{g.name o} can't be blocked unless all creatures defending player controls block it"
    -- CR 509.1b: a creature that can't block alone (e.g. Mogg Flunkies) cannot be the sole
    -- declared blocker on its defending team.
    let teamBlockingAfter : Array GameObject :=
      g.battlefield.filter fun o =>
        !o.status.blocking.isEmpty &&
          (g.controlledBy o p ||
            g.livingPlayers.any (fun m => g.areTeammates p m.id && g.controlledBy o m.id))
    if teamBlockingAfter.size == 1 then
      if let some sole := teamBlockingAfter[0]? then
        if g.hasCantBlockAlone sole then
          throw s!"{g.name sole} can't block alone"
    -- CR 509.1c: enforce "must be blocked if able" and "must be blocked by all
    -- creatures able to block it" requirements for defending player `p`'s team:
    -- the declaration must satisfy the maximum number of requirements simultaneously
    -- achievable while respecting all restrictions, evasion, menace, and blocker caps.
    let (maxObeyable, _) := gBefore.optimalMustBlockAssignments p
    if maxObeyable > 0 then
      let obeyedCount : Nat :=
        g.battlefield.foldl (fun acc o =>
          if !o.status.attacking then acc
          else
            let defP := gBefore.defendingPlayerOf o
            if !(defP == p || gBefore.areTeammates defP p) then acc
            else
              let prevBlockers := gBefore.blockersOf o.id
              let curBlockers := g.blockersOf o.id
              let oneBonus : Nat :=
                if gBefore.mustBeBlockedIfAble o && prevBlockers.isEmpty && !curBlockers.isEmpty then 1 else 0
              let allBonus : Nat :=
                if gBefore.mustBeBlockedByAll o then
                  (curBlockers.filter fun b => !prevBlockers.any (·.id == b.id)).size
                else 0
              acc + oneBonus + allBonus) 0
      let mustBlockBonus : Nat :=
        gBefore.battlefield.foldl (fun acc b =>
          if b.isOnBattlefield && gBefore.isCreature b && !b.status.tapped &&
              b.status.blocking.isEmpty &&
              (gBefore.controlledBy b p ||
                gBefore.livingPlayers.any (fun m => gBefore.areTeammates p m.id && gBefore.controlledBy b m.id)) then
            let gen : Nat :=
              if gBefore.mustBlockIfAble b && (g.findObject? b.id).any (fun cur => !cur.status.blocking.isEmpty) then 1 else 0
            let spec : Nat :=
              (gBefore.mustBlockObjectTargets b).foldl (fun s aid =>
                if (g.findObject? b.id).any (fun cur => cur.status.blocking.contains aid) then s + 1 else s) 0
            acc + gen + spec
          else acc) 0
      let obeyedTotal := obeyedCount + mustBlockBonus
      if obeyedTotal < maxObeyable then
        throw s!"Must satisfy as many blocking requirements as possible (CR 509.1c: obeyed {obeyedTotal} of {maxObeyable})"
    -- CR 509.1c (Ace's Baseball Bat): attackers with `mustBeBlockedByMatching` must be blocked
    -- by at least one matching creature if able.
    for o in g.battlefield do
      if o.status.attacking then
        let defP := gBefore.defendingPlayerOf o
        if defP == p || gBefore.areTeammates defP p then
          let curBlockers := g.blockersOf o.id
          for (reqCtrl, reqPred) in gBefore.mustBeBlockedByMatchingSpecs o do
            let satisfied := curBlockers.any fun b => gBefore.evalStaticPredFull o reqCtrl b reqPred
            if !satisfied then
              let couldBlock := gBefore.battlefield.any fun b =>
                b.isOnBattlefield && gBefore.isCreature b && !b.status.tapped &&
                  b.status.blocking.isEmpty && gBefore.blockTaxForCreature b == 0 &&
                  (gBefore.controlledBy b p ||
                    gBefore.livingPlayers.any (fun m => gBefore.areTeammates p m.id && gBefore.controlledBy b m.id)) &&
                  gBefore.evalStaticPredFull o reqCtrl b reqPred &&
                  gBefore.canBlock b o &&
                  (g.findObject? b.id).any (fun curB => curB.status.blocking.isEmpty)
              if couldBlock then
                throw s!"{g.name o} must be blocked by a matching creature if able (CR 509.1c)"
    let rest := g.blockersQueue.extract 1 g.blockersQueue.size
    if rest.isEmpty then
      for o in g.battlefield do
        if o.status.attacking && !o.status.blocked then
          g := g.record (GameEvent.remainedUnblocked g.turnNumber (g.snapshot o)
            (cause := some (.turnBased .declareBlockers)))
    return (g, rest)
  -- CR 509.1d: lock per-creature blocking taxes grouped by each blocking creature's controller
  -- (so in Two-Headed Giant / team games, each creature's controller pays for their own blockers).
  let controllerTaxes : Array (PlayerId × Nat) :=
    distinctBlockers.foldl (fun acc bid =>
      match gBefore.findObject? bid with
      | some b =>
        let t := gBefore.blockTaxForCreature b
        if t == 0 then acc
        else
          let bCtrl := (gBefore.controllerOf b).getD b.owner
          match acc.findIdx? (fun (q, _) => q == bCtrl) with
          | some idx =>
            if h : idx < acc.size then acc.set idx (bCtrl, (acc[idx]'h).2 + t) h else acc
          | none => acc.push (bCtrl, t)
      | none => acc) #[]
  if hne : 0 < controllerTaxes.size then
    -- CR 509.1e–f: open the mana-ability & payment window on the pre-commit state wrapped in a
    -- CR 734.1 proposal checkpoint so players can activate mana abilities (including tapping an
    -- untapped declared blocker like Llanowar Elves) before paying, or decline to reverse.
    let (firstPayer, firstTax) := controllerTaxes[0]'hne
    let restTaxes := controllerTaxes.extract 1 controllerTaxes.size
    let gWin := (gBefore.pushProposalScope p .declareBlockers).change
      (.pending (.resolutionChoice firstPayer
        (.chooseOption (.payBlockTax p assignments firstTax restTaxes rest))))
    return gWin.logMsg
      s!"{gWin.playerName firstPayer} may activate mana abilities and pay \{{firstTax}} to block (CR 509.1e–f)"
  let mut g := gCommitted
  if assignments.isEmpty then
    g := g.logMsg s!"{g.playerName p} does not block"
  if rest.isEmpty then
    return drain (g.changes #[.pending .none, .blockersQueue #[]] |>.ensureControlOwner g.activePlayer) 0
  else
    return g.changes #[.pending .declareBlockers, .blockersQueue rest]

/-- Sum of combat damage this assignment sends to creatures. -/
def creatureDamageTotal (asgn : CreatureCombatAssignment) : Int :=
  asgn.toCreatures.foldl (fun acc (_, n) => acc + n) 0

def trampleAssignStep (g : Game) (srcId : ObjectId) (hasDeathtouch : Bool)
    (state : Int × Array (ObjectId × Int) × Array CreatureCombatAssignment)
    (b : GameObject) : Int × Array (ObjectId × Int) × Array CreatureCombatAssignment :=
  let (remaining, toCreatures, already) := state
  let need := g.lethalRemaining b already (fromDeathtouch := hasDeathtouch)
  let amt := min remaining need
  (remaining - amt,
   toCreatures.push (b.id, amt),
   already.push { source := srcId, toCreatures := #[(b.id, amt)] })

private theorem trampleAssignStep_size (g : Game) (srcId : ObjectId) (hasDt : Bool)
    (blockers : Array GameObject)
    (init : Int × Array (ObjectId × Int) × Array CreatureCombatAssignment) :
    (blockers.foldl (trampleAssignStep g srcId hasDt) init).2.1.size =
      init.2.1.size + blockers.size := by
  rw [← Array.foldl_toList]
  have hlen : blockers.size = blockers.toList.length := rfl
  rw [hlen]
  induction blockers.toList generalizing init with
  | nil => simp
  | cons b rest ih =>
    rcases init with ⟨rem, tc, alr⟩
    simp only [List.foldl_cons, List.length_cons, trampleAssignStep]
    rw [ih]
    simp only [Array.size_push]
    omega

/-- A legal default assignment for `source` (CR 510.1c–d, 702.19).
Without trample, all damage goes to the first remaining recipient — one
legal division under 510.1c/d. With trample, lethal is assigned to each
blocker before leftover goes to the defending player. -/
def defaultCombatAssignment (g : Game) (source : GameObject) (forAttackers : Bool)
    (already : Array CreatureCombatAssignment) : CreatureCombatAssignment :=
  let dmg := g.combatDamageAmount source
  let liveDest := g.hasLiveAttackDestination source
  let playerDmg := if !liveDest then 0 else dmg
  if forAttackers then
    let blockers := g.blockersOf source.id
    if h : 0 < blockers.size then
      if g.hasTrample source then
        let res := blockers.foldl (trampleAssignStep g source.id (g.hasDeathtouch source))
          (dmg, #[], already)
        let remaining := res.1
        let toCreatures := res.2.1
        if liveDest then
          { source := source.id, toCreatures := toCreatures, toPlayer := remaining }
        else
          have htc : 0 < toCreatures.size := by
            have hs : toCreatures.size = (#[] : Array (ObjectId × Int)).size + blockers.size :=
              trampleAssignStep_size g source.id (g.hasDeathtouch source) blockers (dmg, #[], already)
            omega
          let (b0, amt0) := toCreatures[0]'htc
          { source := source.id
            toCreatures := toCreatures.set 0 (b0, amt0 + remaining) htc
            toPlayer := 0 }
      else
        { source := source.id, toCreatures := #[((blockers[0]'h).id, dmg)] }
    else
      if (source.status.blocked && !g.hasTrample source && !g.creatureMayAssignDamageAsUnblocked source) || !liveDest then
        { source := source.id }
      else
        { source := source.id, toPlayer := playerDmg }
  else
    let targets := g.creaturesBlockedBy source
    if h : 0 < targets.size then
      { source := source.id, toCreatures := #[((targets[0]'h).id, dmg)] }
    else
      { source := source.id }

/-- Fill in a default for every assigning creature not listed in `listed`. -/
def completeCombatAssignments (g : Game) (forAttackers : Bool)
    (listed : Array CreatureCombatAssignment) : Except String (Array CreatureCombatAssignment) := do
  let mut acc : Array CreatureCombatAssignment := #[]
  let mut seen : Array ObjectId := #[]
  let assigning := g.creaturesAssigningCombatDamage forAttackers
  for a in listed do
    if seen.contains a.source then
      throw "Duplicate combat damage source"
    if !assigning.any (fun o => o.id == a.source) then
      throw "That creature does not assign combat damage now"
    seen := seen.push a.source
    acc := acc.push a
  for o in assigning do
    if !seen.contains o.id then
      let asgn := g.defaultCombatAssignment o forAttackers acc
      acc := acc.push asgn
      seen := seen.push o.id
  return acc

def combatNoDupRecipientsList : List ObjectId → Bool
  | [] => true
  | x :: xs => !xs.contains x && combatNoDupRecipientsList xs

/-- Check one creature's assignment against CR 510.1a–d and trample (702.19b).
`batch` is the complete assignment for this half of 510.1, so lethal can
include damage from other creatures (CR 510.1e / 702.19b). -/
def checkCombatAssignment (g : Game) (asgn : CreatureCombatAssignment) (forAttackers : Bool)
    (batch : Array CreatureCombatAssignment) : Except String Unit := do
  let some src := g.findObject? asgn.source | throw "no such object"
  if !src.isOnBattlefield then
    throw s!"{g.name src} is not on the battlefield"
  let srcName := g.name src
  let defender := g.defendingPlayerOf src
  let dmg := g.combatDamageAmount src
  if asgn.toPlayer < 0 || asgn.toCreatures.any (fun (_, n) => n < 0) then
    throw "Combat damage amounts cannot be negative"
  if !combatNoDupRecipientsList (asgn.toCreatures.toList.map Prod.fst) then
    throw "Duplicate combat damage recipient"
  let recipients := g.legalCombatDamageRecipients src forAttackers
  if !asgn.toCreatures.all (fun (tid, _) => recipients.any (fun r => r.id == tid)) then
    if forAttackers then
      throw s!"{srcName} must assign combat damage to the creatures blocking it (CR 510.1c)"
    else
      throw s!"{srcName} must assign combat damage to the creatures it's blocking (CR 510.1d)"
  let toCreatures := creatureDamageTotal asgn
  let liveDest := g.hasLiveAttackDestination src
  if forAttackers then
    if !src.status.attacking then
      throw s!"{srcName} is not attacking"
    let mayBypass := g.creatureMayAssignDamageAsUnblocked src
    if recipients.isEmpty then
      if asgn.toCreatures.size != 0 then
        throw s!"{srcName} has no blocking creatures to assign combat damage to"
      if src.status.blocked && !g.hasTrample src && !mayBypass then
        if asgn.toPlayer != 0 then
          throw s!"{srcName} is blocked with no remaining blockers and assigns no combat damage (CR 510.1c)"
      else if !liveDest then
        if asgn.toPlayer != 0 then
          if !g.stillInGame defender then
            throw s!"combat damage isn't assigned to a player who has left the game (CR 800.4e)"
          else
            throw s!"{srcName} has no remaining player, planeswalker, or battle in combat to assign damage to (CR 506.4c / 702.19f)"
      else if asgn.toPlayer != dmg && !(src.status.blocked && mayBypass && asgn.toPlayer == 0) then
        throw s!"{srcName} must assign combat damage equal to its power (CR 510.1a)"
    else
      if !liveDest then
        if asgn.toPlayer != 0 then
          if !g.stillInGame defender then
            throw s!"combat damage isn't assigned to a player who has left the game (CR 800.4e)"
          else
            throw s!"{srcName} cannot assign combat damage to the defending player when the planeswalker it was attacking left combat (CR 702.19b / 702.19f)"
        if toCreatures != dmg then
          throw s!"{srcName} must assign combat damage equal to its power (CR 510.1a)"
      else if toCreatures + asgn.toPlayer != dmg then
        throw s!"{srcName} must assign combat damage equal to its power (CR 510.1a)"
      if asgn.toPlayer > 0 then
        if mayBypass && toCreatures == 0 && asgn.toPlayer == dmg then
          pure ()
        else
          if !g.hasTrample src then
            throw s!"{srcName} cannot assign combat damage to the defending player"
          if recipients.any (fun b => g.lethalRemaining b batch > 0) then
            throw s!"{srcName} must assign lethal damage to each blocking creature before trampling (CR 702.19b)"
  else
    if src.status.blocking.isEmpty then
      throw s!"{srcName} is not blocking"
    if asgn.toPlayer != 0 then
      throw s!"{srcName} assigns combat damage to the creatures it's blocking (CR 510.1d)"
    if recipients.isEmpty then
      if toCreatures != 0 then
        throw s!"{srcName} is not blocking any creatures and assigns no combat damage (CR 510.1d)"
    else if toCreatures != dmg then
      throw s!"{srcName} must assign combat damage equal to its power (CR 510.1a)"

/-- CR 510.1e: the total assignment is legal only if every creature complies. -/
def checkCombatAssignmentBatch (g : Game) (forAttackers : Bool)
    (batch : Array CreatureCombatAssignment) : Except String Unit := do
  for a in batch do
    let _ ← checkCombatAssignment g a forAttackers batch
  let expected := (g.creaturesAssigningCombatDamage forAttackers).map (·.id)
  if batch.size != expected.size || !expected.all (fun id => batch.any (·.source == id)) then
    throw "Every attacking or blocking creature must assign combat damage (CR 510.1)"

private inductive CombatDamageStep where
  | checkEmpty (src : ObjectId) (toPlayer : Int)
  | toCreature (src : ObjectId) (target : ObjectId) (amount : Int)
  | toPlayerOrPw (src : ObjectId) (amount : Int)
  | lifelink (src : ObjectId)
deriving Inhabited

private def buildCombatDamageSteps (asgns : Array CreatureCombatAssignment) : Array CombatDamageStep :=
  Id.run do
    let mut steps : Array CombatDamageStep := #[]
    let mut lifelinkSteps : Array CombatDamageStep := #[]
    for asgn in asgns do
      steps := steps.push (.checkEmpty asgn.source asgn.toPlayer)
      for (tid, amt) in asgn.toCreatures do
        if amt > 0 then
          steps := steps.push (.toCreature asgn.source tid amt)
      if asgn.toPlayer > 0 then
        steps := steps.push (.toPlayerOrPw asgn.source asgn.toPlayer)
      lifelinkSteps := lifelinkSteps.push (.lifelink asgn.source)
    return steps ++ lifelinkSteps

/-- Accumulate combat damage packets dealt in `g.events[lo:hi]` belonging to
batch `bid` into `dealtBySrc` (`ObjectId → totalDealt × firstLkiSnap?`). -/
private def recordBatchCombatDamageSlice (evs : Array GameEvent) (bid : BatchId)
    (lo hi : Nat) (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject)) :
    Std.HashMap ObjectId (Nat × Option EventObject) := Id.run do
  let mut acc := dealtBySrc
  for i in [lo : min hi evs.size] do
    if let some e := evs[i]? then
      if e.batch == some bid then
        if let .rules (.damage (.dealt pkts)) := e.change then
          for pkt in pkts do
            if pkt.combat then
              if let some sid := pkt.source.id then
                let (prevAmt, prevSnap?) := acc.getD sid (0, none)
                acc := acc.insert sid (prevAmt + pkt.amount, prevSnap?.orElse (fun _ => some pkt.source))
  return acc

@[noinline] def dealCombatStepToPlayerPrevented (g : Game)
    (src : GameObject) (srcEvent : EventObject) (defn : PlayerId) (defnName : String)
    (rep : DamageReplacementResult) : Game := Id.run do
  let mut g := g
  if rep.preventedAmount > 0 then
    let prevCause :=
      g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
        (fallbackCtrl := (g.controllerOf src).orElse (fun _ => some defn))
    g := g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.player defn)
      rep.preventedAmount prevCause)
  for (backSrcId?, backCtrl?, backAmt, controllerOnly) in rep.dealBackSpecs do
    if backAmt > 0 then
      let backObj? := backSrcId?.bind g.damageSourceById?
      let backSnap? := backSrcId?.bind g.damageSourceEventById?
      let backName := (backObj?.map g.name).orElse (fun _ => backSnap?.map (·.name)) |>.getD "The source"
      let backCause := EventCause.oneShotEffect none backSrcId? backCtrl?
      if controllerOnly then
        if let some sc := (g.controllerOf src).orElse (fun _ => srcEvent.controller) then
          if g.stillInGame sc then
            g := g.chainWork (.dealDamageToPlayer sc backAmt backSnap? false (some backCause) false #[(backSrcId?, sc)])
      else if let some liveSrc := (g.findObject? src.id).filter (·.isOnBattlefield) then
        g := g.chainWork (.dealDamageFrom backName backSnap? liveSrc.id backAmt false (some backCause) false)
  for (tokCtrl, tokCard, tokAmt, tokSrcId?) in rep.createTokenSpecs do
    if tokAmt > 0 && g.stillInGame tokCtrl then
      let tokCause := EventCause.oneShotEffect none tokSrcId? (some tokCtrl)
      g := g.chainWork (.createToken tokCtrl tokCard false false none false #[] false (some tokCause) tokAmt none none)
  for (glCtrl, glAmt, glSrcId?) in rep.gainLifeSpecs do
    if glAmt > 0 && g.stillInGame glCtrl then
      g := g.gainLife glCtrl glAmt (cause := some (.oneShotEffect none glSrcId? (some glCtrl)))
  g := g.queuePreventedDamageReflexive rep.reflexivePreventSpecs rep.cause
  if g.playerProtectedFrom defn (some src) then
    return g.logMsg s!"combat damage to {defnName} is prevented"
  else
    return g.logMsg s!"combat damage from {g.name src} is prevented"

@[noinline] def dealCombatStepToPlayerDealt (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (redirected : Bool := false) :
    Game × Std.HashMap ObjectId (Nat × Option EventObject) := Id.run do
  let mut g := g
  let mut dealtBySrc := dealtBySrc
  if rep.preventedAmount > 0 then
    let prevCause :=
      g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
        (fallbackCtrl := (g.controllerOf src).orElse (fun _ => some defn))
    g := g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.player defn)
      rep.preventedAmount prevCause)
  let toPlayer := rep.amount
  let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
  let hasInf := g.damageSourceHasInfect (some src) srcEvent || g.damageToPlayerAsInfectPreBatch defn
  if toPlayer > 0 then
    g := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn toPlayer.toNat true
      (cause := dealtCause))
  let lifeCantChange := g.playerLifeTotalCantChange defn
  let cantLoseLife := g.playerCantLoseLife defn
  let counterPutter? :=
    srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
  if hasInf then
    if toPlayer > 0 then
      let (poisonAmt, applied, capApplied) :=
        g.resolvePlayerCounterReplacementsSuppressed defn .poison toPlayer.toNat counterPutter? dealtCause (order := g.replacementOrder)
      g := g.consumeReplacementOrder applied
      if capApplied then
        g := g.applyPlayerCounterCapEffect defn .poison dealtCause
      if poisonAmt > 0 then
        g := g.record (GameEvent.poisoned g.turnNumber defn poisonAmt
          (byPlayer := counterPutter?) (cause := dealtCause))
      let defnPoison := (g.findPlayer? defn).map (·.poison) |>.getD 0
      g := g.logMsg s!"{g.name src} deals {toPlayer} combat damage to {defnName} ({defnPoison} poison)"
  else if lifeCantChange then
    g := g.logMsg s!"{defnName}'s life total can't change"
  else if cantLoseLife then
    -- CR 119.8 / 120.3a: Combat damage is still dealt (triggering damage triggers, lifelink,
    -- toxic), but its life-loss result has no effect.
    pure ()
  else if g.damageReducesLifeToAtLeastOne defn then
    -- CR 120.4c / 614.1a: Defer combat damage life-loss clamping until after
    -- simultaneous lifelink gains in this combat damage step have been applied.
    pure ()
  else
    if toPlayer > 0 then
      let (lossAmt0, lossCause) := g.replaceLifeLossAmount defn toPlayer.toNat dealtCause
      if lossAmt0 > 0 then
        g := g.record (GameEvent.life g.turnNumber defn lossAmt0 false true true
          (cause := lossCause))
  if toPlayer > 0 && srcEvent.toxic > 0 then
    let (toxicAmt, applied, ch?, capApplied) :=
      g.resolvePlayerCounterReplacements defn .poison srcEvent.toxic counterPutter? dealtCause (order := g.replacementOrder)
    match ch? with
    | some (chooser, choices) =>
      if !(g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay) then
        g := g.promptChooseReplacement chooser choices
          (.finishGivePlayerCounters #[(defn, .poison, srcEvent.toxic, counterPutter?)] dealtCause)
      else
        let (sToxicAmt, sApplied, sCapApplied) :=
          g.resolvePlayerCounterReplacementsSuppressed defn .poison srcEvent.toxic counterPutter? dealtCause (order := g.replacementOrder)
        g := g.consumeReplacementOrder sApplied
        if sCapApplied then
          g := g.applyPlayerCounterCapEffect defn .poison dealtCause
        if sToxicAmt > 0 then
          g := g.record (GameEvent.poisoned g.turnNumber defn sToxicAmt
            (byPlayer := counterPutter?) (cause := dealtCause))
          g := g.logMsg s!"{defnName} gets {sToxicAmt} poison counter(s) (toxic)"
    | none =>
      g := g.consumeReplacementOrder applied
      if capApplied then
        g := g.applyPlayerCounterCapEffect defn .poison dealtCause
      if toxicAmt > 0 then
        g := g.record (GameEvent.poisoned g.turnNumber defn toxicAmt
          (byPlayer := counterPutter?) (cause := dealtCause))
        g := g.logMsg s!"{defnName} gets {toxicAmt} poison counter(s) (toxic)"
  if !hasInf && !lifeCantChange then
    if cantLoseLife then
      if redirected then
        g := g.logMsg s!"{g.name src} deals {toPlayer} combat damage to {defnName} (redirected; can't lose life, CR 119.8)"
      else if src.status.blocked then
        g := g.logMsg s!"{g.name src} tramples for {toPlayer} to {defnName} (can't lose life, CR 119.8)"
      else
        g := g.logMsg s!"{g.name src} deals {toPlayer} combat damage to {defnName} (can't lose life, CR 119.8)"
    else if g.damageReducesLifeToAtLeastOne defn then
      if redirected then
        g := g.logMsg s!"{g.name src} deals {toPlayer} combat damage to {defnName} (redirected)"
      else if src.status.blocked then
        g := g.logMsg s!"{g.name src} tramples for {toPlayer} to {defnName}"
      else
        g := g.logMsg s!"{g.name src} deals {toPlayer} combat damage to {defnName}"
    else
      let defnLife := (g.findPlayer? defn).map (·.life) |>.getD 0
      if redirected then
        g := g.logMsg
          s!"{g.name src} deals {toPlayer} combat damage to {defnName} ({defnLife} life, redirected)"
      else if src.status.blocked then
        g := g.logMsg
          s!"{g.name src} tramples for {toPlayer} to {defnName} ({defnLife} life)"
      else
        g := g.logMsg
          s!"{g.name src} deals {toPlayer} combat damage to {defnName} ({defnLife} life)"
  if let some (bid, _) := g.currentBatch then
    dealtBySrc := recordBatchCombatDamageSlice g.events bid evBefore g.events.size dealtBySrc
  return (g, dealtBySrc)

/-- Apply a resolved combat-damage replacement result whose final recipient is player `defn`
(including combat damage originally aimed at a creature, planeswalker, or another player that
was redirected to `defn` via `.redirectDamageFromSource`). Handles infect/toxic counter
replacement choices, prevention side effects, deferred life-floor clamping, life-loss
replacements, and split redirects identically across blocked and unblocked paths. -/
@[noinline] def applyCombatDamageToPlayerRep (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (k evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (amt : Int) (rep : DamageReplacementResult)
    (redirected : Bool := false) :
    Game × Std.HashMap ObjectId (Nat × Option EventObject) × Bool :=
  -- CR 616.1 (Melira + Vorinclex, ruling 15379): check player-counter replacement ordering
  -- for combat infect and/or toxic BEFORE consuming `rep.applied` or recording combat damage,
  -- so resuming `.dealAssignedCombatDamage k` cleanly re-runs step `k` with no duplicates.
  let counterChoice? : Option (PlayerId × Array ReplacementId) :=
    if rep.prevented || rep.amount <= 0 || rep.redirectedTo?.isSome ||
        (redirected && !g.stillInGame defn) ||
        g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay then
      none
    else
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let hasInf := g.damageSourceHasInfect (some src) srcEvent || g.damageToPlayerAsInfectPreBatch defn
      let counterPutter? :=
        srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      if hasInf then
        (g.resolvePlayerCounterReplacements defn .poison rep.amount.toNat counterPutter? dealtCause (order := g.replacementOrder)).2.2.1
      else if srcEvent.toxic > 0 then
        (g.resolvePlayerCounterReplacements defn .poison srcEvent.toxic counterPutter? dealtCause (order := g.replacementOrder)).2.2.1
      else none
  if let some (chooser, choices) := counterChoice? then
    (g.promptChooseReplacement chooser choices (.dealAssignedCombatDamage k), dealtBySrc, true)
  else
  let g := g.consumeReplacementOrder rep.applied
  let g := g.consumeFinitePreventions rep.consumedPreventions (cause := rep.cause)
  let g := g.consumeFiniteRedirects rep.consumedRedirects (cause := rep.cause) (deferEventRedirects := true)
  if let some redirObj := rep.redirectedTo?.bind g.findObject? |>.filter (·.isOnBattlefield) then
    let g := g.markDamageOn redirObj amt
      s!"{g.name src} deals {rep.amount} combat damage to {g.name redirObj} (redirected)"
      (deathtouch := g.hasDeathtouch src) (combat := true)
      (source := some srcEvent) (sourceObj := some src)
      (replaced := some { rep with redirectedTo? := none }) (consumeOrder := false) (cause := rep.cause)
    let dealtBySrc :=
      match g.currentBatch with
      | some (bid, _) => recordBatchCombatDamageSlice g.events bid evBefore g.events.size dealtBySrc
      | none => dealtBySrc
    let g := g.applyDrawHalfSpecs rep.drawHalfSpecs
    if g.sbaPaused then
      (g.chainWork (.dealAssignedCombatDamage (k + 1)), dealtBySrc, true)
    else
      (g, dealtBySrc, false)
  else if redirected && !g.stillInGame defn then
    (g, dealtBySrc, false)
  else
    let defnName := g.playerName defn
    let g := rep.putCountersOnSource.foldl (fun g (sid, ck, cnt) =>
      if cnt > 0 && (g.findObject? sid).any (·.isOnBattlefield) then
        let sCtrl := (g.findObject? sid).bind g.controllerOf
        g.recordPutCounters sid ck cnt (byPlayer := sCtrl) (cause := rep.cause)
      else g) g
    let g := rep.millEachOpponentSpecs.foldl (fun g (millCtrl, millAmt, millSrcId?) =>
      if millAmt > 0 && g.stillInGame millCtrl then
        let opps := g.playersInOrderFrom g.activePlayer (fun pl => g.isLivingOpponentOf millCtrl pl.id)
        if opps.isEmpty then g
        else
          let millCause := EventCause.oneShotEffect none millSrcId? (some millCtrl)
          g.chainWork (.finishPostStep (.millOpponentsOnly opps millAmt (some millCause)))
      else g) g
    let (g, dealtBySrc) :=
      if rep.prevented then
        let g := dealCombatStepToPlayerPrevented g src srcEvent defn defnName rep
        if rep.splitRedirectSpecs.isEmpty then (g, dealtBySrc)
        else
          let g :=
            g.applySplitRedirects rep.splitRedirectSpecs
              (g.hasDeathtouch src) true false (some srcEvent) (some src) rep.cause rep.applied
          let dealtBySrc :=
            match g.currentBatch with
            | some (bid, _) => recordBatchCombatDamageSlice g.events bid evBefore g.events.size dealtBySrc
            | none => dealtBySrc
          (g, dealtBySrc)
      else
        let (g, dealtBySrc) :=
          dealCombatStepToPlayerDealt g dealtBySrc fs evBefore src srcEvent defn defnName rep redirected
        if rep.splitRedirectSpecs.isEmpty then (g, dealtBySrc)
        else
          let splitEvBefore := g.events.size
          let g :=
            g.applySplitRedirects rep.splitRedirectSpecs
              (g.hasDeathtouch src) true false (some srcEvent) (some src) rep.cause rep.applied
          let dealtBySrc :=
            match g.currentBatch with
            | some (bid, _) => recordBatchCombatDamageSlice g.events bid splitEvBefore g.events.size dealtBySrc
            | none => dealtBySrc
          (g, dealtBySrc)
    let g := g.applyDrawHalfSpecs rep.drawHalfSpecs
    if g.sbaPaused then
      (g.chainWork (.dealAssignedCombatDamage (k + 1)), dealtBySrc, true)
    else
      (g, dealtBySrc, false)

@[noinline] def dealCombatStepToCreature (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (combatCause : Option EventCause) (k evBefore : Nat)
    (srcId tid : ObjectId) (amt : Int) (fs : Bool := false) :
    Game × Std.HashMap ObjectId (Nat × Option EventObject) × Bool :=
  match (g.findObject? srcId).filter (·.isOnBattlefield),
      (g.findObject? tid).filter (·.isOnBattlefield) with
  | some src, some t =>
    let srcEvent := g.snapshot src
    let rep := g.replaceDamage amt (src? := some src) (srcEvent? := some srcEvent)
      (recipientPerm? := some t) (combat := true) (cause := combatCause)
    if let some (chooser, choices) := rep.choice? then
      (g.promptChooseReplacement chooser choices (.dealAssignedCombatDamage k), dealtBySrc, true)
    else if let some redirP := rep.redirectedToPlayer? then
      applyCombatDamageToPlayerRep g dealtBySrc fs k evBefore src srcEvent redirP amt rep (redirected := true)
    else
      let dealtAmt := rep.amount
      let g := g.markDamageOn t amt
        s!"{g.name src} deals {dealtAmt} combat damage to {g.name t}"
        (deathtouch := g.hasDeathtouch src) (combat := true)
        (source := some srcEvent) (sourceObj := some src)
        (replaced := some rep) (consumeOrder := true) (cause := rep.cause)
      let dealtBySrc :=
        match g.currentBatch with
        | some (bid, _) => recordBatchCombatDamageSlice g.events bid evBefore g.events.size dealtBySrc
        | none => dealtBySrc
      if g.sbaPaused then
        (g.chainWork (.dealAssignedCombatDamage (k + 1)), dealtBySrc, true)
      else
        (g, dealtBySrc, false)
  | _, _ => (g, dealtBySrc, false)

@[noinline] def dealCombatStepToPlayerOrPw (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (combatCause : Option EventCause) (k evBefore : Nat)
    (srcId : ObjectId) (amt : Int) :
    Game × Std.HashMap ObjectId (Nat × Option EventObject) × Bool :=
  match (g.findObject? srcId).filter (·.isOnBattlefield) with
  | none => (g, dealtBySrc, false)
  | some src =>
    let srcEvent := g.snapshot src
    let defn := g.defendingPlayerOf src
    let permTarget? : Option ObjectId :=
      match src.status.attackingTarget with
      | some (.planeswalker pid) | some (.battle pid) => some pid
      | _ => none
    if permTarget?.isSome then
      -- CR 510.1c / 120.3c: damage to the attacked planeswalker removes loyalty; damage to battle removes defense.
      match permTarget?.bind g.findObject? with
      | some pw =>
        if pw.isOnBattlefield then
          let rep := g.replaceDamage amt (src? := some src) (srcEvent? := some srcEvent)
            (recipientPerm? := some pw) (combat := true) (cause := combatCause)
          if let some (chooser, choices) := rep.choice? then
            (g.promptChooseReplacement chooser choices (.dealAssignedCombatDamage k), dealtBySrc, true)
          else if let some redirP := rep.redirectedToPlayer? then
            applyCombatDamageToPlayerRep g dealtBySrc fs k evBefore src srcEvent redirP amt rep (redirected := true)
          else
            let dealtAmt := rep.amount
            let g := g.markDamageOn pw amt s!"{g.name src} deals {dealtAmt} combat damage to {g.name pw}"
              (deathtouch := g.hasDeathtouch src) (combat := true)
              (source := some srcEvent) (sourceObj := some src)
              (replaced := some rep) (consumeOrder := true) (cause := rep.cause)
            let dealtBySrc :=
              match g.currentBatch with
              | some (bid, _) => recordBatchCombatDamageSlice g.events bid evBefore g.events.size dealtBySrc
              | none => dealtBySrc
            if g.sbaPaused then
              (g.chainWork (.dealAssignedCombatDamage (k + 1)), dealtBySrc, true)
            else
              (g, dealtBySrc, false)
        else (g, dealtBySrc, false)
      | none => (g, dealtBySrc, false)
    else if g.isLivingOpponentOf ((g.controllerOf src).getD g.activePlayer) defn then
      let rep := g.replaceDamage amt (src? := some src) (srcEvent? := some srcEvent)
        (recipientPlayer? := some defn) (combat := true) (cause := combatCause)
      if let some (chooser, choices) := rep.choice? then
        (g.promptChooseReplacement chooser choices (.dealAssignedCombatDamage k), dealtBySrc, true)
      else
        let (effDefn, wasRedirected) :=
          match rep.redirectedToPlayer? with
          | some rp => if g.stillInGame rp then (rp, rp != defn) else (defn, false)
          | none => (defn, false)
        applyCombatDamageToPlayerRep g dealtBySrc fs k evBefore src srcEvent effDefn amt rep (redirected := wasRedirected)
    else (g, dealtBySrc, false)

@[noinline] private def dealCombatStepLifelink (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (combatCause : Option EventCause) (k : Nat) (srcId : ObjectId) : Game × Bool :=
  let (totalDealt, lkiSnap?) := dealtBySrc.getD srcId (0, none)
  if totalDealt > 0 then
    let lifelinkCtrl? : Option PlayerId :=
      match (g.findObject? srcId).filter (·.isOnBattlefield) with
      | some src => if g.hasLifelink src then g.controllerOf src else none
      | none => lkiSnap?.bind (fun s => if s.hasLifelink then s.controller else none)
    match lifelinkCtrl? with
    | some pid =>
      if g.stillInGame pid then
        let g := g.gainLife pid totalDealt (cause := combatCause)
        if g.sbaPaused then
          (g.chainWork (.dealAssignedCombatDamage (k + 1)), true)
        else (g, false)
      else (g, false)
    | none => (g, false)
  else (g, false)

/-- Apply assigned combat damage simultaneously (CR 510.2 / 702.15b). -/
def dealAssignedCombatDamageWith (g : Game) (drain : TrampolineDrain) (startIdx : Nat := 0)
    (isResume : Bool := false) : Game :=
  let fs := (g.combatHasFirstStrike || g.hasFirstStrikeAssignmentInCurrentStep) && !g.firstStrikeDamageDone
  let combatCause := some (EventCause.turnBased (.dealCombatDamage fs))
  let isOuterCall := g.currentBatch.isNone && !isResume
  let hadOpenBatch := g.currentBatch.isSome
  let steps := buildCombatDamageSteps g.assignedCombatDamage
  let g := g.withBatch combatCause fun g => Id.run do
    let mut g := g
    let mut dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject) :=
      if startIdx > 0 || hadOpenBatch then
        match g.currentBatch with
        | some (bid, _) =>
          let seedLo := g.openBatch.startIdx?.getD 0
          recordBatchCombatDamageSlice g.events bid seedLo g.events.size {}
        | none => {}
      else {}
    for k in [startIdx:steps.size] do
      let evBefore := g.events.size
      match steps[k]? with
      | none => pure ()
      | some (.checkEmpty srcId toPlayer) =>
        if let some src := (g.findObject? srcId).filter (·.isOnBattlefield) then
          let recipients :=
            if src.status.attacking then g.blockersOf src.id else g.creaturesBlockedBy src
          if src.status.attacking && src.status.blocked && recipients.isEmpty &&
              toPlayer == 0 then
            g := g.logMsg
              s!"{g.name src} is blocked with no remaining blockers and assigns no combat damage (CR 510.1c)"
          else if !src.status.blocking.isEmpty && recipients.isEmpty then
            g := g.logMsg
              s!"{g.name src} is not blocking any creatures and assigns no combat damage (CR 510.1d)"
      | some (.toCreature srcId tid amt) =>
        let (g', dealt', stop) :=
          dealCombatStepToCreature g dealtBySrc combatCause k evBefore srcId tid amt (fs := fs)
        g := g'
        dealtBySrc := dealt'
        if stop then return g
      | some (.toPlayerOrPw srcId amt) =>
        let (g', dealt', stop) :=
          dealCombatStepToPlayerOrPw g dealtBySrc fs combatCause k evBefore srcId amt
        g := g'
        dealtBySrc := dealt'
        if stop then return g
      | some (.lifelink srcId) =>
        let (g', stop) := dealCombatStepLifelink g dealtBySrc combatCause k srcId
        g := g'
        if stop then return g
    let batchStart := g.openBatch.startIdx?.getD 0
    g := g.applyDeferredClampedDamageLossSince batchStart (combat := true) (cause := combatCause)
    g := g.consumeUsedCombatEventRedirectsSince batchStart (cause := combatCause)
    g := g.change (.pending .none)
    return g
  if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
    if isOuterCall then
      let g := if fs then g.chainWork .addExtraCombatDamageStep else g
      g.ensureControlOwner g.activePlayer
    else g
  else if isOuterCall then
    let g :=
      if fs then
        g.record (GameEvent.extraStepAdded g.turnNumber .combatDamage .afterCurrent
          (cause := .gameRule .stepAdvance))
      else g
    g.ensureControlOwnerAndDrainIfIdleWith drain g.activePlayer
  else g

/-- Record a legal assignment batch and append it for later dealing. -/
def storeCombatAssignments (g : Game) (forAttackers : Bool)
    (listed : Array CreatureCombatAssignment) : Except String Game := do
  let batch ← g.completeCombatAssignments forAttackers listed
  let _ ← checkCombatAssignmentBatch g forAttackers batch
  let fs := g.combatHasFirstStrike && !g.firstStrikeDamageDone
  return g.record (GameEvent.combatDamageAssigned g.turnNumber forAttackers batch (firstStrike := fs))

/-- Prompt the next defending player in APNAP order who controls a multi-attacker
blocking creature, or finalize blocker assignments and deal combat damage once
all defending players have chosen (CR 510.1d / 802.5). -/
def continueBlockerCombatAssignmentWith (g : Game) (drain : TrampolineDrain) : Game :=
  let already := g.pendingBlockerAssignments.map (·.source)
  let assigning := g.creaturesAssigningCombatDamage false
  let nextP? := g.apnapOrder.find? (fun p =>
    p != g.activePlayer && g.stillInGame p &&
      assigning.any (fun o =>
        g.controlledBy o p && !already.contains o.id &&
          (g.legalCombatDamageRecipients o false).size ≥ 2 && g.combatDamageAmount o > 0))
  match nextP? with
  | some nextP =>
    g.change (.pending (.assignCombatDamage nextP false))
      |>.logMsg s!"{g.playerName nextP} assigns combat damage (CR 510.1d)"
  | none =>
    let accum := g.pendingBlockerAssignments.filter (fun a =>
      assigning.any (·.id == a.source))
    let g := g.change (.pendingBlockerAssignments #[])
    match g.storeCombatAssignments false accum with
    | .ok g' => g'.dealAssignedCombatDamageWith drain
    | .error e => g.logMsg s!"Combat damage assignment failed: {e}"

/-- After attackers have assigned, each defending player in APNAP order assigns
blocking creatures (CR 510.1d / 802.5) or damage is dealt if none have a
division to announce. -/
def finishAttackerCombatAssignmentWith (g : Game) (drain : TrampolineDrain) : Game :=
  (g.change (.pendingBlockerAssignments #[])).continueBlockerCombatAssignmentWith drain

/-- Start CR 510.1: the active player assigns attacking creatures first. -/
def beginCombatDamageAssignmentWith (g : Game) (drain : TrampolineDrain) : Game :=
  let g := g.changes #[.pending .none, .pendingBlockerAssignments #[]]
  if (g.creaturesAssigningCombatDamage true).isEmpty &&
      (g.creaturesAssigningCombatDamage false).isEmpty then
    g.ensureControlOwnerAndDrainIfIdleWith drain g.activePlayer
  else if g.needsCombatDamageChoice true then
    g.change (.pending (.assignCombatDamage g.activePlayer true))
      |>.logMsg s!"{g.playerName g.activePlayer} assigns combat damage (CR 510.1c)"
  else
    (g.withFreshTaskScope fun g =>
      match g.storeCombatAssignments true #[] with
      | .ok g' => (g'.finishAttackerCombatAssignmentWith drain, ())
      | .error e => (g.logMsg s!"Combat damage assignment failed: {e}", ())).1

/-- Assign and deal combat damage (CR 510.1–510.2). -/
def combatDamageWith (g : Game) (drain : TrampolineDrain) : Game :=
  g.beginCombatDamageAssignmentWith drain

/-- Announce how attacking or blocking creatures assign combat damage (CR 510.1). -/
def announceCombatDamageWith (g : Game) (drain : TrampolineDrain) (p : PlayerId)
    (listed : Array CreatureCombatAssignment) : Except String Game := do
  match g.pending with
  | .assignCombatDamage q forAttackers =>
    if p != q then
      throw s!"Only {g.playerName q} may assign combat damage (CR 510.1)"
    let prevBase := g.taskInsertBase
    let runBody (g : Game) : Except String Game := do
      if forAttackers then
        let g ← g.storeCombatAssignments true listed
        return g.finishAttackerCombatAssignmentWith drain
      else
        let assigning := g.creaturesAssigningCombatDamage false
        let mine := assigning.filter (g.controlledBy · p)
        let mut seen : Array ObjectId := #[]
        let mut acc := g.pendingBlockerAssignments.filter (fun a =>
          !mine.any (·.id == a.source))
        for a in listed do
          if seen.contains a.source then
            throw "Duplicate combat damage source"
          if !mine.any (·.id == a.source) then
            if assigning.any (·.id == a.source) then
              throw "You do not control that blocking creature"
            else
              throw "That creature does not assign combat damage now"
          seen := seen.push a.source
          acc := acc.push a
        for o in mine do
          if !seen.contains o.id then
            let asgn := g.defaultCombatAssignment o false acc
            acc := acc.push asgn
            seen := seen.push o.id
        for a in acc do
          if mine.any (·.id == a.source) then
            let _ ← checkCombatAssignment g a false acc
        let g := g.change (.pendingBlockerAssignments acc)
        return g.continueBlockerCombatAssignmentWith drain
    let g1 ← runBody { g with taskInsertBase := some g.tasks.size }
    let g := { g1 with taskInsertBase := prevBase.map (min · g1.tasks.size) }
    if !g.over && g.pending == .none && g.afterRandom == .none && !g.sbaPaused then
      return drain g 0
    else
      return g
  | _ => throw "Not time to assign combat damage (CR 510.1)"

def clearCombat (g : Game) : Game :=
  let g := g.change (.blockersQueue #[])
  let g := g.battlefield.foldl (fun acc o =>
    if o.status.enlistedThisCombat then acc.changeObject o.id (.enlistedThisCombat false)
    else acc) g
  let inCombat := g.battlefield.filter (fun o =>
    o.status.attacking || !o.status.blocking.isEmpty || o.status.blocked)
  if inCombat.isEmpty then g
  else
    let cause := EventCause.turnBased .removeFromCombatAtEndOfCombat
    g.withBatch (some cause) fun g =>
      inCombat.foldl (fun g o =>
        g.record (GameEvent.removedFromCombat g.turnNumber (g.snapshot o) (cause := cause))) g

end Game
end Mtg.Engine
