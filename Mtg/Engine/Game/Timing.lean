import Mtg.Engine.Game.EvalExpr
import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Game.Layers.PlayPermissions

/-!
# Priority and play timing (CR 117 / 116.2a)

Multiplayer flags, who has priority, sorcery-speed checks, land-play
allowances (CR 305.2b), and permission to play cards from exile, the
graveyard, or the top of the library (CR 118.14 / 400.7).
-/

namespace Mtg.Engine
namespace Game

/-- CR 100.1b: a multiplayer game begins with more than two players. -/
def isMultiplayer (g : Game) : Bool :=
  g.players.size > 2

/-- CR 103.8a–c / 810.6 / 810.11: in a two-player game or a two-team
Two-Headed Giant (or N-Headed Giant) game with equally sized teams, the
starting player or starting team skips the draw step of their first turn.
All other multiplayer games (3+ solo players, 3+ teams, or unequal teams)
do not skip that draw (CR 103.8c). -/
def skipsFirstDraw (g : Game) : Bool :=
  if g.inExtraBeginningPhase || g.inCombatExtraBeginningPhase then false
  else
  let teamReps := g.players.foldl (fun (reps : Array PlayerId) pl =>
    if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
    else reps.push pl.id) #[]
  if htwo : teamReps.size = 2 then
    if g.players.size > 2 &&
        (g.teamMembers (teamReps[0]'(by omega))).size !=
          (g.teamMembers (teamReps[1]'(by omega))).size then false
    else
      let sp := g.startingPlayer
      if g.activePlayer == sp then
        g.isFirstTurn
      else if g.areTeammates sp g.activePlayer then
        let (ok, seen) := g.events.foldl (fun (ok, seen) ev =>
          match ev.change with
          | .engine (.startingPlayer _)
          | .engine (.restartGame _ _) => (true, (#[] : Array PlayerId))
          | .rules (.turn (.turnBegan q extra)) =>
            if ok && !extra && g.areTeammates sp q && !seen.contains q then
              (true, seen.push q)
            else
              (false, seen)
          | _ => (ok, seen)) (true, (#[] : Array PlayerId))
        ok && !seen.isEmpty
      else false
  else false

/-- Whether a rule-modifying static ability on the battlefield/command zone or
active `PlayerRule.skipStep` continuous effect causes the active player to skip
`st` (CR 500.11 / 614.10 / 702.26m, e.g. Necrodominance, Stasis, Savor the Moment). -/
def skipsStepByRule (g : Game) (st : Step) : Bool :=
  g.battlefieldAndEmblems.any (fun o =>
    let oCtrl := (g.controllerOf o).getD o.owner
    let env : EvalEnv := { controller := oCtrl, sourceId := some o.id }
    (g.staticAbilities o).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (EvalExpr.evalCondition g env) &&
          match r with
          | .player (.skipStep pf step) =>
            step == st && EvalExpr.matchesPlayerFilter g env pf g.activePlayer
          | _ => false) ||
  g.activeEffects.any fun (_, eff) =>
    match eff with
    | .playerRule p (.skipStep step) d =>
      p == g.activePlayer && step == st && g.durationActive d
    | _ => false

/-- Whether a player currently receives priority (CR 117.3a, 502.4, 514.3,
103.8a / 500.11). A skipped draw step grants none. -/
def playersReceivePriority (g : Game) : Bool :=
  if g.step == .cleanup then g.cleanupGivesPriority
  else if g.step == .draw && (g.skipsFirstDraw || g.skipsStepByRule .draw) then false
  else g.step.playersReceivePriority

def asSorcery? (g : Game) (p : PlayerId) : Bool :=
  !g.over && g.pending == .none && g.stack.isEmpty &&
  g.step.isMainPhase && g.activePlayer == p && g.priority == p

/-- True while a spell with split second is on the stack (CR 702.61a): either printed
`Keyword.splitSecond` or granted in Layer 6 by a battlefield permanent (Samut). -/
def splitSecondOnStack (g : Game) : Bool :=
  g.stack.any (fun e =>
    match g.findObject? e.objectId with
    | some o =>
      o.abilityEffect.isNone && o.triggeredAbility.isNone && g.hasSplitSecond o
    | none => false)

/-- Yuriko, Blade of the Mighty: during combat, players can't cast spells or
activate abilities that aren't mana abilities. -/
def combatLocksNonManaAbilities (g : Game) : Bool :=
  (g.step == .beginningOfCombat || g.step == .declareAttackers ||
    g.step == .declareBlockers || g.step == .combatDamage || g.step == .endOfCombat) &&
    g.battlefield.any (fun x =>
      let xCtrl := g.controllerOf x |>.getD x.owner
      (g.staticAbilities x).any fun ab =>
        ab.anyRule fun cond? r =>
          cond?.all (EvalExpr.evalCondition g { controller := xCtrl, sourceId := some x.id }) &&
            match r with
            | .game (.lockNonManaDuringPhase .combat _) => true
            | _ => false)

/-- Fixed self-counter removals on `c` other than the specialized `.story`,
`.indestructible`, `.charge`, and `.plusOnePlusOne` tracks (e.g. `.film` on Peter Parker's Camera). -/
def _root_.Mtg.Engine.CostSpec.otherSelfCounterRemovals (c : CostSpec) : Array (CounterKind × Nat) :=
  c.items.foldl (fun acc item =>
    match item with
    | .removeCounters (.count (.const n)) (some k) .self _ _ =>
      if n > 0 && k != .story && k != .indestructible && k != .charge && k != .plusOnePlusOne then
        let cnt := n.toNat
        match h : acc.findIdx? (·.1 == k) with
        | some i =>
          have hi : i < acc.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
          acc.set i (k, (acc[i]'hi).2 + cnt) hi
        | none => acc.push (k, cnt)
      else acc
    | _ => acc) #[]

/-- Whether `ab`'s cost requires its source to be a permanent on the battlefield
(CR 113.6 / 602.2b). -/
def _root_.Mtg.Engine.ActivatedAbility.needsBattlefieldSource (ab : ActivatedAbility) : Bool :=
  ab.cost.tap || ab.cost.untap || ab.cost.exertsSelf || ab.cost.sacrificeSource ||
    ab.cost.sacrificeEquipmentAttachedToSource ||
    ab.cost.isLoyalty ||
    ab.cost.removeStoryCounter || ab.cost.removeIndestructibleCounter ||
    ab.cost.removesCounterFromSelf .charge ||
    !ab.cost.otherSelfCounterRemovals.isEmpty ||
    ab.cost.removeAnyNumberPlusOne || ab.cost.removeOneOrMorePlusOne || ab.cost.putSelfCounterOnSource?.isSome ||
    ab.cost.exileSourceFromBattlefield || ab.cost.crewPower?.isSome ||
    ab.cost.exileManaSymbols?.isSome

/-- Mana abilities (CR 605.1a, 6 November 2026): an activated ability is a
mana ability iff it satisfies all four CR 605.1a criteria (`ab.isManaAbility`). -/
def isManaActivation (ab : ActivatedAbility) : Bool :=
  ab.isManaAbility

def hasPriority (g : Game) (p : PlayerId) : Bool :=
  !g.over && g.pending == .none && g.priority == p && g.playersReceivePriority

/-- Extra land plays from permanents, emblems, and active command-zone cards such as
Thranduil's Company and Two Streams Facility (CR 305.2). Each such source is cumulative
with other extra-land effects (rulings 288 / 306). -/
def extraLandsFromPermanents (g : Game) (p : PlayerId) : Nat :=
  g.battlefieldAndEmblems.foldl (fun acc o =>
    let ctrl := (g.controllerOf o).getD o.owner
    let env : EvalEnv := { controller := ctrl, sourceId := some o.id }
    (g.staticAbilities o).foldl (fun a ab =>
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (EvalExpr.evalCondition g env) then
          rule.flatten.foldl (fun n r =>
            match r with
            | .player (.additionalLands who cnt) =>
              if EvalExpr.matchesPlayerFilter g env who p then n + cnt else n
            | _ => n) a
        else a
      | _ => a) acc) 0

/-- How many lands `p` may play this turn (CR 305.2 / 305.2b). -/
def landPlaysAllowed (g : Game) (p : PlayerId) : Nat :=
  1 + g.additionalLandsThisTurn p + g.extraLandsFromPermanents p

/-- Lands remaining this turn (CR 305.2 / 305.3 / 116.2a). -/
def canPlayLand (g : Game) (p : PlayerId) : Bool :=
  g.asSorcery? p && !g.playerCantPlayLands p && g.loggedLandsPlayed p < g.landPlaysAllowed p

/-- Actual spell mana value of `card` cast as `face` (CR 118.9c / 202.3e / 702.37c). -/
def actualCastManaValue (g : Game) (card : GameObject) (face : CardDef) : Nat :=
  match g.actualPrintedManaCost? card face with
  | none => 0
  | some mc => (mc.substituteX (card.chosenX.getD 0)).manaValue

/-- Count spells matching `spellPred` already cast by `caster` this turn (CR 601.2i). -/
def countMatchingSpellsCastThisTurn (g : Game) (caster : PlayerId) (env : EvalEnv)
    (spellPred : ObjectPred) : Nat :=
  match spellPred with
  | .anyObject => g.loggedSpellsCast caster
  | .hasType .creature => g.loggedCreatureSpells caster
  | _ =>
    let (lo, hi) := g.turnEventRange g.turnNumber
    GameEvent.foldTurnRange g.events g.turnNumber 0 (fun acc e =>
      match e.change with
      | .rules (.cast (.spellCast snap p _)) =>
        if p == caster && EvalExpr.evalObjectPred g env (.lki snap) spellPred then acc + 1
        else acc
      | _ => acc) lo hi

/-- Whether any battlefield permanent or emblem restricts `p` to casting spells
only any time they could cast a sorcery (CR 101.2, e.g. Teferi, Mage of Zhalfir). -/
def castSpellsOnlyAsSorcery (g : Game) (p : PlayerId) : Bool :=
  g.battlefieldAndEmblems.any fun o =>
    let srcCtrl := (g.controllerOf o).getD o.owner
    g.stillInGame srcCtrl &&
      let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
      (g.staticAbilities o).any fun ab =>
        ab.anyRule fun cond? r =>
          match r with
          | .player (.castSpellsOnlyAsSorcery who) =>
            cond?.all (EvalExpr.evalCondition g env) &&
              EvalExpr.matchesPlayerFilter g env who p
          | _ => false

/-- Minimum life payment (if any) that `p` may pay instead of a single colored mana
symbol of color `col` (CR 118.3, e.g. K'rrik, Son of Yawgmoth). -/
def lifeCostForColoredMana? (g : Game) (p : PlayerId) (col : Color) : Option Nat :=
  g.battlefieldAndEmblems.foldl (fun best? o =>
    let srcCtrl := (g.controllerOf o).getD o.owner
    if !g.stillInGame srcCtrl then best?
    else
      let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
      (g.staticAbilities o).foldl (fun b? ab =>
        match ab with
        | .ruleModifying cond? rm =>
          if cond?.all (EvalExpr.evalCondition g env) then
            rm.flatten.foldl (fun acc r =>
              match r with
              | .player (.mayPayLifeForColoredMana who c amt) =>
                if c == col && amt > 0 && EvalExpr.matchesPlayerFilter g env who p then
                  match acc with
                  | none => some amt
                  | some prev => some (min prev amt)
                else acc
              | _ => acc) b?
          else b?
        | _ => b?) best?) none

/-- If `sym` can be paid with life via a static colored-mana life substitution active for `p`
(e.g. K'rrik, Son of Yawgmoth: `{B}`, `{B/R}`, `{2/B}` -> 2 life; never generic/colorless/X),
return `some (color, lifeAmount)`. -/
def symbolLifeSubstitute? (g : Game) (p : PlayerId) (sym : ManaSymbol) : Option (Color × Nat) :=
  match sym with
  | .colored c => (g.lifeCostForColoredMana? p c).map (c, ·)
  | .colorlessHybrid c => (g.lifeCostForColoredMana? p c).map (c, ·)
  | .twobrid c => (g.lifeCostForColoredMana? p c).map (c, ·)
  | .hybrid c1 c2 =>
    match g.lifeCostForColoredMana? p c1, g.lifeCostForColoredMana? p c2 with
    | some a1, some a2 => if a1 <= a2 then some (c1, a1) else some (c2, a2)
    | some a1, none => some (c1, a1)
    | none, some a2 => some (c2, a2)
    | none, none => none
  | _ => none

/-- True when `cost` contains any symbol payable with life by `p` (Phyrexian or K'rrik-style). -/
def costHasLifePayableSymbol (g : Game) (p : PlayerId) (cost : ManaCost) : Bool :=
  cost.hasPhyrexian || cost.symbols.any fun s => (g.symbolLifeSubstitute? p s).isSome

/-- Enumerate `(lifePaid, remainingManaCost)` payment variants of `cost` for `p`, supporting both
CR 107.4f Phyrexian symbols and static colored-mana life substitutions (e.g. K'rrik) up to
`maxLife` total life paid (deduplicated, ordered by ascending `lifePaid`). -/
def manaCostLifeVariants (g : Game) (p : PlayerId) (cost : ManaCost) (maxLife : Nat) :
    Array (Nat × ManaCost) := Id.run do
  let mut states : Array (Nat × Array ManaSymbol) := #[(0, #[])]
  for sym in cost.symbols do
    let choices : Array (Nat × Option ManaSymbol) :=
      match sym with
      | .phyrexian c =>
        let lifeAlt :=
          match g.lifeCostForColoredMana? p c with
          | some amt => min 2 amt
          | none => 2
        #[(0, some (.colored c)), (lifeAlt, none)]
      | .hybridPhyrexian a b =>
        let lifeAlt :=
          match g.lifeCostForColoredMana? p a, g.lifeCostForColoredMana? p b with
          | some x, some y => min 2 (min x y)
          | some x, none => min 2 x
          | none, some y => min 2 y
          | none, none => 2
        #[(0, some (.hybrid a b)), (lifeAlt, none)]
      | .phyrexianColorless =>
        #[(0, some .colorless), (2, none)]
      | _ =>
        match g.symbolLifeSubstitute? p sym with
        | some (_, amt) => #[(0, some sym), (amt, none)]
        | none => #[(0, some sym)]
    let mut next : Array (Nat × Array ManaSymbol) := #[]
    for (usedLife, accSyms) in states do
      for (addLife, keepSym?) in choices do
        let totalLife := usedLife + addLife
        if totalLife <= maxLife then
          let syms' := match keepSym? with | some s => accSyms.push s | none => accSyms
          let dup := next.any fun (l, ss) => l == totalLife && ss == syms'
          if !dup then
            next := next.push (totalLife, syms')
    states := next
  let res := states.map fun (l, ss) => (l, ({ symbols := ss } : ManaCost))
  res.qsort fun a b => a.1 < b.1

/-- Phased-in battlefield permanents controlled by `caster` that may be sacrificed to pay
for `[Quality] offering` (CR 702.48a–b), excluding `spellId` and permanents that can't be
sacrificed. -/
def eligibleOfferingSacrifices (g : Game) (caster : PlayerId) (spellId : ObjectId)
    (quality : ObjectPred) : Array GameObject :=
  let env : EvalEnv := { controller := caster, sourceId := some spellId }
  (g.permanentsOf caster).filter fun perm =>
    perm.id != spellId && !g.cantSacrificeObject caster perm &&
      EvalExpr.evalObjectPred g env (.live perm) quality

/-- All `[Quality] offering` predicates active on `card` (`face`) when cast by `p`
(CR 702.48a: printed or granted keywords in its origin zone or on the stack). -/
def spellOfferingQualities (g : Game) (p : PlayerId) (card : GameObject) (face : CardDef) :
    Array ObjectPred :=
  let actualFace : CardDef :=
    match g.actualPrintedManaCost? card face with
    | some mc => if mc == face.manaCost then face else { face with manaCost := mc }
    | none => if face.name == "" then { face with manaCost := { symbols := #[] } } else face
  let spellObj : GameObject :=
    { card with
      zone := .stack
      controller := some p
      printed := actualFace
      status := { card.status with faceDown := (face.name == "") } }
  let originFaceObj :=
    { card with printed := actualFace, status := { card.status with faceDown := (face.name == "") } }
  let kws := KeywordAbility.merge (g.currentKeywords spellObj) (g.currentKeywords originFaceObj)
  let granted := g.staticSpellKeywordGrants p spellObj ++ g.matchingNextSpellKeywords p spellObj
  KeywordAbility.offeringQualities (KeywordAbility.merge kws granted)

/-- Timing check shared by beginning to cast a spell or an Adventure (CR 601.3),
play-permission ranking (`requirePriority := false`), and CR 601.2b Morph/Impending
vs. printed-face selection (`excludeStackId := some prop.spellId`). -/
def timingAllowsCast (g : Game) (p : PlayerId) (face : CardDef)
    (excludeStackId : Option ObjectId := none)
    (ignorePending : Bool := false)
    (card? : Option GameObject := none)
    (requirePriority : Bool := true) : Bool :=
  let dummy : GameObject :=
    card?.getD
      { id := noSourceSentinelId, owner := p, controller := some p, zone := .hand p,
        printed := face, status := if face.name == "" then { faceDown := true } else {} }
  let actualFace : CardDef :=
    match card?.bind (fun o => g.actualPrintedManaCost? o face) with
    | some mc => if mc == face.manaCost then face else { face with manaCost := mc }
    | none =>
      if face.name == "" then { face with manaCost := { symbols := #[] } }
      else face
  let spellObj : GameObject :=
    { dummy with
      zone := .stack
      controller := some p
      printed := actualFace
      status := { dummy.status with faceDown := (face.name == "") } }
  let faceStatics := g.staticAbilities spellObj
  let selfEnv : EvalEnv := { controller := p, sourceId := card?.map (·.id) }
  let canPayFlashExtra (ec : CostSpec) : Bool :=
    g.canPayLife p ec.payLife &&
      ec.items.all fun
        | .behold sub cnt _ =>
          let exclId := card?.map (·.id)
          let bfN := ((g.permanentsOf p).filter fun perm =>
            exclId.all (perm.id != ·) && g.hasSubtype perm sub).size
          let handN := ((((g.findPlayer? p).map (·.hand)).getD #[]).filter fun id =>
            exclId.all (id != ·) &&
              (g.findObject? id).any (fun o => !o.status.faceDown && (g.baseCard o).subtypes.contains sub)).size
          bfN + handN ≥ cnt
        | .tapObjects cnt pred =>
          let n := match cnt with | .count v => (EvalExpr.evalValue g selfEnv v).toNat | _ => 1
          let matchesN := ((g.permanentsOf p).filter fun perm =>
            !perm.status.tapped && EvalExpr.evalObjectPred g selfEnv (.live perm) pred).size
          matchesN ≥ n
        | _ => true
  let hasSelfFlash :=
    faceStatics.any fun ab =>
      ab.anyRule fun cond? r =>
        match r with
        | .play (.castAsThoughFlash who spellPred true nth? false extraCost? _) =>
          let condOk : Bool :=
            match cond? with
            | none => true
            | some (.exists (.filter (.target 0) tgtPred)) =>
              -- CR 601.3d (Flash Photography): before targets are chosen, flash is available
              -- iff a permanent matching `tgtPred` exists on the battlefield; once targeted on
              -- the stack, verify the actual chosen target satisfies `tgtPred`.
              let chosenTgts := (card?.bind (fun c => g.stackEntry? c.id)).map (·.targets) |>.getD #[]
              if !chosenTgts.isEmpty then
                chosenTgts.any fun
                  | .permanent tid => (g.findObject? tid).any (fun tObj => EvalExpr.evalObjectPred g selfEnv (.live tObj) tgtPred)
                  | _ => false
              else
                g.battlefield.any fun cand =>
                  EvalExpr.evalObjectPred g selfEnv (.live cand) tgtPred
            | some c => EvalExpr.evalCondition g selfEnv c
          EvalExpr.matchesPlayerFilter g selfEnv who p &&
            condOk &&
            extraCost?.all canPayFlashExtra &&
            nth?.all (fun n => g.countMatchingSpellsCastThisTurn p selfEnv spellPred + 1 == n)
        | _ => false
  let spellView := EvalExpr.spellFaceView g dummy actualFace p (g.actualCastManaValue dummy face)
  let hasPeerFlash :=
    g.battlefieldAndEmblems.any fun o =>
      let srcCtrl := (g.controllerOf o).getD o.owner
      let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
      (g.staticAbilities o).any fun ab =>
        (ab.anyRule fun cond? r =>
          match r with
          | .play (.castAsThoughFlash who spellPred false nth? false none _) =>
            EvalExpr.matchesPlayerFilter g env who p &&
              cond?.all (EvalExpr.evalCondition g env) &&
              (match spellPred with
               | .anyObject => true
               | _ => EvalExpr.evalObjectPred g env spellView spellPred) &&
              nth?.all (fun n => g.countMatchingSpellsCastThisTurn p env spellPred + 1 == n)
          | _ => false) ||
        (match ab with
         | .costModifier cond? (.spells casterFilter spellPred nth? notFrom? activeZones fromZone? duringYourTurnOnly onceEachTurn secondFromZone? exceptCtrlTurn) (.alternativeCost cs true) =>
           let origZk := card?.map (·.zone.kind)
           let fromZOk :=
             match fromZone?, secondFromZone? with
             | none, none => true
             | some z1, none => origZk == some z1
             | none, some z2 => origZk == some z2
             | some z1, some z2 => origZk == some z1 || origZk == some z2
           activeZones.contains o.zone.kind &&
             EvalExpr.matchesPlayerFilter g env casterFilter p &&
             (!duringYourTurnOnly || (if casterFilter.relation == .anyPlayer then g.isOnActiveTeam p else g.isOnActiveTeam srcCtrl)) &&
             (!exceptCtrlTurn || !g.isOnActiveTeam p) &&
             (!onceEachTurn || !g.optionalOnceUsedThisTurn o.id) &&
             notFrom?.all (fun zk => origZk != some zk) &&
             fromZOk &&
             cond?.all (EvalExpr.evalCondition g env) &&
             EvalExpr.evalObjectPred g env spellView spellPred &&
             nth?.all (fun n => g.countMatchingSpellsCastThisTurn p env spellPred + 1 == n) &&
             cs.fixedPlayerCounterCosts.all (fun (k, n) => g.canPayPlayerCounters p k n) &&
             g.canPayLife p cs.payLife
         | _ => false)
  let hasNextSpellFlash :=
    g.activeEffects.any fun (_, eff) =>
      match eff with
      | .playerRule q (.nextSpellHasFlash spellPred) d =>
        q == p && g.durationActive d &&
          (match spellPred with
           | .anyObject => true
           | _ => EvalExpr.evalObjectPred g { controller := p } spellView spellPred)
      | _ => false
  let prioOk :=
    if !requirePriority then true
    else if excludeStackId.isSome || ignorePending then
      !g.over && g.priority == p && g.playersReceivePriority
    else g.hasPriority p
  let sorceryOk :=
    match excludeStackId with
    | some sid =>
      !g.over && !(g.stack.any (·.objectId != sid)) &&
        g.step.isMainPhase && g.activePlayer == p && g.priority == p
    | none =>
      if !requirePriority then
        !g.over && !(g.stack.any (fun e => card?.all (fun o => e.objectId != o.id))) &&
          g.step.isMainPhase && g.activePlayer == p && g.priority == p
      else if ignorePending then
        !g.over && g.stack.isEmpty &&
          g.step.isMainPhase && g.activePlayer == p && g.priority == p
      else g.asSorcery? p
  let (faceTypes, _, _) := g.faceCdaCharacteristics spellObj actualFace
  let originHasFlash :=
    match card? with
    | some card =>
      let originFaceObj :=
        { card with printed := actualFace, status := { card.status with faceDown := (face.name == "") } }
      KeywordAbility.hasFlash (g.currentKeywords originFaceObj)
    | none => false
  let hasPermFlash :=
    match card? with
    | some card =>
      (g.playPermissionsFor p card).any (·.asFlash) ||
        (g.exiledBySourcePlayPermission? p card).any (·.asFlash)
    | none => false
  let hasOfferingFlash :=
    match card? with
    | some card =>
      (g.spellOfferingQualities p card actualFace).any fun q =>
        !(g.eligibleOfferingSacrifices p card.id q).isEmpty
    | none => false
  let faceHasSorcerySpeed :=
    !faceTypes.contains .instant && !faceTypes.contains .land &&
      !KeywordAbility.hasFlash (g.currentKeywords spellObj) && !originHasFlash
  let forcedSorcery := g.castSpellsOnlyAsSorcery p
  prioOk &&
  (if forcedSorcery || (faceHasSorcerySpeed && !hasSelfFlash && !hasPeerFlash && !hasNextSpellFlash && !hasPermFlash && !hasOfferingFlash) then
    sorceryOk else true)

/-- When casting `face` (`card`) at instant speed requires paying an extra cost on a
`castAsThoughFlash ... (extraCost? := some ec)` static ability (e.g. Molten Exhale:
"You may cast this spell as though it had flash if you behold a Dragon as an additional
cost to cast it."), return `some ec`. Returns `none` when sorcery timing or another
cost-free flash permission already allows casting. -/
def spellFlashExtraCost? (g : Game) (p : PlayerId) (card : GameObject) (face : CardDef) :
    Option CostSpec :=
  let sorceryOk :=
    !g.over && !(g.stack.any (·.objectId != card.id)) &&
      g.step.isMainPhase && g.activePlayer == p
  if sorceryOk || g.castSpellsOnlyAsSorcery p then none
  else
    let actualFace : CardDef :=
      match g.actualPrintedManaCost? card face with
      | some mc => if mc == face.manaCost then face else { face with manaCost := mc }
      | none => if face.name == "" then { face with manaCost := { symbols := #[] } } else face
    let spellObj : GameObject :=
      { card with
        zone := .stack
        controller := some p
        printed := actualFace
        status := { card.status with faceDown := (face.name == "") } }
    let (faceTypes, _, _) := g.faceCdaCharacteristics spellObj actualFace
    let originFaceObj :=
      { card with printed := actualFace, status := { card.status with faceDown := (face.name == "") } }
    let faceHasSorcerySpeed :=
      !faceTypes.contains .instant && !faceTypes.contains .land &&
        !KeywordAbility.hasFlash (g.currentKeywords spellObj) &&
        !KeywordAbility.hasFlash (g.currentKeywords originFaceObj)
    if !faceHasSorcerySpeed then none
    else
      let selfEnv : EvalEnv := { controller := p, sourceId := some card.id }
      let faceStatics := g.staticAbilities spellObj
      let hasPlainSelfFlash :=
        faceStatics.any fun ab =>
          ab.anyRule fun cond? r =>
            match r with
            | .play (.castAsThoughFlash who spellPred true nth? false none _) =>
              EvalExpr.matchesPlayerFilter g selfEnv who p &&
                cond?.all (EvalExpr.evalCondition g selfEnv) &&
                nth?.all (fun n => g.countMatchingSpellsCastThisTurn p selfEnv spellPred + 1 == n)
            | _ => false
      let spellView := EvalExpr.spellFaceView g card actualFace p (g.actualCastManaValue card face)
      let hasPeerFlash :=
        g.battlefieldAndEmblems.any fun o =>
          let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
          (g.staticAbilities o).any fun ab =>
            ab.anyRule fun cond? r =>
              match r with
              | .play (.castAsThoughFlash who spellPred false nth? false none _) =>
                EvalExpr.matchesPlayerFilter g env who p &&
                  cond?.all (EvalExpr.evalCondition g env) &&
                  (match spellPred with
                   | .anyObject => true
                   | _ => EvalExpr.evalObjectPred g env spellView spellPred) &&
                  nth?.all (fun n => g.countMatchingSpellsCastThisTurn p env spellPred + 1 == n)
              | _ => false
      let hasNextSpellFlash :=
        g.activeEffects.any fun (_, eff) =>
          match eff with
          | .playerRule q (.nextSpellHasFlash spellPred) d =>
            q == p && g.durationActive d &&
              (match spellPred with
               | .anyObject => true
               | _ => EvalExpr.evalObjectPred g { controller := p } spellView spellPred)
          | _ => false
      let hasPermFlash :=
        (g.playPermissionsFor p card).any (fun pm => pm.asFlash || pm.ignoreTiming) ||
          (g.exiledBySourcePlayPermission? p card).any (fun pm => pm.asFlash || pm.ignoreTiming)
      if hasPlainSelfFlash || hasPeerFlash || hasNextSpellFlash || hasPermFlash then none
      else
        faceStatics.findSome? fun ab =>
          match ab with
          | .ruleModifying cond? (.play (.castAsThoughFlash who spellPred true nth? false (some ec) _)) =>
            if EvalExpr.matchesPlayerFilter g selfEnv who p &&
                cond?.all (EvalExpr.evalCondition g selfEnv) &&
                nth?.all (fun n => g.countMatchingSpellsCastThisTurn p selfEnv spellPred + 1 == n) then
              some ec
            else none
          | _ => none

/-- When casting `face` (`card`) at instant speed requires using an `asFlash := true`
static alternative cost (e.g. Primal Prayers: "You may cast creature spells with mana
value 3 or less as though they had flash by paying {E} rather than paying their mana
costs."), return `some (cs, onceSrc?)`. Returns `none` when sorcery timing or another
flash permission already allows casting. -/
def spellFlashAltCostOnly? (g : Game) (p : PlayerId) (card : GameObject) (face : CardDef) :
    Option (CostSpec × Option ObjectId) :=
  let sorceryOk :=
    !g.over && !(g.stack.any (·.objectId != card.id)) &&
      g.step.isMainPhase && g.activePlayer == p
  if sorceryOk || g.castSpellsOnlyAsSorcery p then none
  else
    let actualFace : CardDef :=
      match g.actualPrintedManaCost? card face with
      | some mc => if mc == face.manaCost then face else { face with manaCost := mc }
      | none => if face.name == "" then { face with manaCost := { symbols := #[] } } else face
    let spellObj : GameObject :=
      { card with
        zone := .stack
        controller := some p
        printed := actualFace
        status := { card.status with faceDown := (face.name == "") } }
    let (faceTypes, _, _) := g.faceCdaCharacteristics spellObj actualFace
    let originFaceObj :=
      { card with printed := actualFace, status := { card.status with faceDown := (face.name == "") } }
    let faceHasSorcerySpeed :=
      !faceTypes.contains .instant && !faceTypes.contains .land &&
        !KeywordAbility.hasFlash (g.currentKeywords spellObj) &&
        !KeywordAbility.hasFlash (g.currentKeywords originFaceObj)
    if !faceHasSorcerySpeed then none
    else
      let selfEnv : EvalEnv := { controller := p, sourceId := some card.id }
      let faceStatics := g.staticAbilities spellObj
      let hasPlainSelfFlash :=
        faceStatics.any fun ab =>
          ab.anyRule fun cond? r =>
            match r with
            | .play (.castAsThoughFlash who spellPred true nth? false _ _) =>
              EvalExpr.matchesPlayerFilter g selfEnv who p &&
                cond?.all (EvalExpr.evalCondition g selfEnv) &&
                nth?.all (fun n => g.countMatchingSpellsCastThisTurn p selfEnv spellPred + 1 == n)
            | _ => false
      let spellView := EvalExpr.spellFaceView g card actualFace p (g.actualCastManaValue card face)
      let hasPlainPeerFlash :=
        g.battlefieldAndEmblems.any fun o =>
          let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
          (g.staticAbilities o).any fun ab =>
            ab.anyRule fun cond? r =>
              match r with
              | .play (.castAsThoughFlash who spellPred false nth? false none _) =>
                EvalExpr.matchesPlayerFilter g env who p &&
                  cond?.all (EvalExpr.evalCondition g env) &&
                  (match spellPred with
                   | .anyObject => true
                   | _ => EvalExpr.evalObjectPred g env spellView spellPred) &&
                  nth?.all (fun n => g.countMatchingSpellsCastThisTurn p env spellPred + 1 == n)
              | _ => false
      let hasNextSpellFlash :=
        g.activeEffects.any fun (_, eff) =>
          match eff with
          | .playerRule q (.nextSpellHasFlash spellPred) d =>
            q == p && g.durationActive d &&
              (match spellPred with
               | .anyObject => true
               | _ => EvalExpr.evalObjectPred g { controller := p } spellView spellPred)
          | _ => false
      let hasPermFlash :=
        (g.playPermissionsFor p card).any (fun pm => pm.asFlash || pm.ignoreTiming) ||
          (g.exiledBySourcePlayPermission? p card).any (fun pm => pm.asFlash || pm.ignoreTiming)
      if hasPlainSelfFlash || hasPlainPeerFlash || hasNextSpellFlash || hasPermFlash then none
      else
        g.battlefieldAndEmblems.findSome? fun o =>
          let srcCtrl := (g.controllerOf o).getD o.owner
          let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
          (g.staticAbilities o).findSome? fun ab =>
            match ab with
            | .costModifier cond? (.spells casterFilter spellPred nth? notFrom? activeZones fromZone? duringYourTurnOnly onceEachTurn secondFromZone? exceptCtrlTurn) (.alternativeCost cs true) =>
              let fromZOk :=
                match fromZone?, secondFromZone? with
                | none, none => true
                | some z1, none => card.zone.kind == z1
                | none, some z2 => card.zone.kind == z2
                | some z1, some z2 => card.zone.kind == z1 || card.zone.kind == z2
              if activeZones.contains o.zone.kind &&
                  EvalExpr.matchesPlayerFilter g env casterFilter p &&
                  (!duringYourTurnOnly || (if casterFilter.relation == .anyPlayer then g.isOnActiveTeam p else g.isOnActiveTeam srcCtrl)) &&
                  (!exceptCtrlTurn || !g.isOnActiveTeam p) &&
                  (!onceEachTurn || !g.optionalOnceUsedThisTurn o.id) &&
                  notFrom?.all (fun zk => card.zone.kind != zk) &&
                  fromZOk &&
                  cond?.all (EvalExpr.evalCondition g env) &&
                  EvalExpr.evalObjectPred g env spellView spellPred &&
                  nth?.all (fun n => g.countMatchingSpellsCastThisTurn p env spellPred + 1 == n) &&
                  cs.fixedPlayerCounterCosts.all (fun (k, n) => g.canPayPlayerCounters p k n) &&
                  g.canPayLife p cs.payLife then
                some (cs, if onceEachTurn then some o.id else none)
              else none
            | _ => none

/-- True when casting `face` (`card`) at instant speed requires using `[Quality] offering`
(CR 702.48a), because neither sorcery timing nor any other flash permission allows casting. -/
def spellRequiresOfferingForFlash (g : Game) (p : PlayerId) (card : GameObject) (face : CardDef) :
    Bool :=
  let sorceryOk :=
    !g.over && !(g.stack.any (·.objectId != card.id)) &&
      g.step.isMainPhase && g.activePlayer == p
  if sorceryOk || g.castSpellsOnlyAsSorcery p then false
  else if (g.spellOfferingQualities p card face).isEmpty then false
  else if (g.spellFlashExtraCost? p card face).isSome || (g.spellFlashAltCostOnly? p card face).isSome then false
  else
    let actualFace : CardDef :=
      match g.actualPrintedManaCost? card face with
      | some mc => if mc == face.manaCost then face else { face with manaCost := mc }
      | none => if face.name == "" then { face with manaCost := { symbols := #[] } } else face
    let spellObj : GameObject :=
      { card with
        zone := .stack
        controller := some p
        printed := actualFace
        status := { card.status with faceDown := (face.name == "") } }
    let (faceTypes, _, _) := g.faceCdaCharacteristics spellObj actualFace
    let originFaceObj :=
      { card with printed := actualFace, status := { card.status with faceDown := (face.name == "") } }
    let faceHasSorcerySpeed :=
      !faceTypes.contains .instant && !faceTypes.contains .land &&
        !KeywordAbility.hasFlash (g.currentKeywords spellObj) &&
        !KeywordAbility.hasFlash (g.currentKeywords originFaceObj)
    if !faceHasSorcerySpeed then false
    else
      let selfEnv : EvalEnv := { controller := p, sourceId := some card.id }
      let faceStatics := g.staticAbilities spellObj
      let hasPlainSelfFlash :=
        faceStatics.any fun ab =>
          ab.anyRule fun cond? r =>
            match r with
            | .play (.castAsThoughFlash who spellPred true nth? false none _) =>
              EvalExpr.matchesPlayerFilter g selfEnv who p &&
                cond?.all (EvalExpr.evalCondition g selfEnv) &&
                nth?.all (fun n => g.countMatchingSpellsCastThisTurn p selfEnv spellPred + 1 == n)
            | _ => false
      let spellView := EvalExpr.spellFaceView g card actualFace p (g.actualCastManaValue card face)
      let hasPeerFlash :=
        g.battlefieldAndEmblems.any fun o =>
          let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
          (g.staticAbilities o).any fun ab =>
            ab.anyRule fun cond? r =>
              match r with
              | .play (.castAsThoughFlash who spellPred false nth? false none _) =>
                EvalExpr.matchesPlayerFilter g env who p &&
                  cond?.all (EvalExpr.evalCondition g env) &&
                  (match spellPred with
                   | .anyObject => true
                   | _ => EvalExpr.evalObjectPred g env spellView spellPred) &&
                  nth?.all (fun n => g.countMatchingSpellsCastThisTurn p env spellPred + 1 == n)
              | _ => false
      let hasNextSpellFlash :=
        g.activeEffects.any fun (_, eff) =>
          match eff with
          | .playerRule q (.nextSpellHasFlash spellPred) d =>
            q == p && g.durationActive d &&
              (match spellPred with
               | .anyObject => true
               | _ => EvalExpr.evalObjectPred g { controller := p } spellView spellPred)
          | _ => false
      let hasPermFlash :=
        (g.playPermissionsFor p card).any (fun pm => pm.asFlash || pm.ignoreTiming) ||
          (g.exiledBySourcePlayPermission? p card).any (fun pm => pm.asFlash || pm.ignoreTiming)
      !hasPlainSelfFlash && !hasPeerFlash && !hasNextSpellFlash && !hasPermFlash

/-- True when `perm` is a clean (non-alternative, non-prepare) play permission
usable alongside Morph, Impending, Sneak, or Beam Me Up (CR 118.9a / 601.1a). -/
def _root_.Mtg.Engine.PlayPermission.isCleanAlt (pm : PlayPermission) : Bool :=
  !pm.withoutManaCost && !pm.payLifeEqualManaValue && pm.prepareSource.isNone &&
    pm.foretellCost?.isNone && !pm.waterbendManaValue && pm.altCost?.isNone

/-- Whether `o` with optional `face?` is being evaluated as an Adventure face (CR 716.3). -/
def isAdventureFace (g : Game) (o : GameObject) (face? : Option CardDef) : Bool :=
  let bc :=
    if o.zone == .exile && o.status.faceDown then g.unmaskedCopiableValues o
    else g.baseCard o
  o.isAdventureSpell ||
    face?.any (fun fc =>
      bc.adventure.any (fun adv =>
        adv.toCardDef == fc || (adv.name == fc.name && fc.name != bc.name)))

/-- Whether `o` with optional `face?` is being evaluated as an Omen face (CR 721.3). -/
def isOmenFace (g : Game) (o : GameObject) (face? : Option CardDef) : Bool :=
  let bc :=
    if o.zone == .exile && o.status.faceDown then g.unmaskedCopiableValues o
    else g.baseCard o
  o.isOmenSpell ||
    face?.any (fun fc =>
      bc.omenFace.any (fun om =>
        om.toCardDef == fc || (om.name == fc.name && fc.name != bc.name)))

/-- Mana value of `o` when evaluated as `face?` (CR 118.9c / 202.3 / 702.37c). -/
def faceManaValue (g : Game) (o : GameObject) (face? : Option CardDef) : Nat :=
  let isExiledFaceDown := o.zone == .exile && o.status.faceDown
  let bc := if isExiledFaceDown then g.unmaskedCopiableValues o else g.baseCard o
  match face? with
  | some fc =>
    if !isExiledFaceDown && !g.isAdventureFace o face? && !g.isOmenFace o face? && fc == bc then
      g.objectManaValue o
    else
      match g.actualPrintedManaCost? o fc with
      | none => 0
      | some mc =>
        if o.zone != .stack then mc.manaValue
        else if o.isLkiSnapshot then
          match o.chosenX with
          | some x => (mc.substituteX x).manaValue
          | none => mc.manaValue
        else
          let x := (o.chosenX.orElse (fun _ => g.chosenXOf? o.id)).getD 0
          (mc.substituteX x).manaValue
  | none =>
    if isExiledFaceDown then bc.manaValue
    else g.objectManaValue o

/-- Synthetic `PlayPermission`s for the top card of `p`'s library granted by active
`PlayerRule.mayPlayFromTopLibrary` effects (e.g. Gwenom, Remorseless). -/
def libraryTopPlayPermissionsFor (g : Game) (p : PlayerId) (o : GameObject) :
    Array PlayPermission :=
  if !g.stillInGame p || o.zone != .library p ||
      (g.findPlayer? p).bind (·.library.back?) != some o.id then #[]
  else
    let fromEffs :=
      g.activeEffects.foldl (fun acc (_, eff) =>
        match eff with
        | .playerRule q (.mayPlayFromTopLibrary landsAllowed payLifeInsteadOfMana) d =>
          if q == p && g.durationActive d then
            acc.push {
              player := p
              landsAllowed := landsAllowed
              payLifeEqualManaValue := payLifeInsteadOfMana
            }
          else acc
        | _ => acc) #[]
    g.battlefieldAndEmblems.foldl (fun acc src =>
      let srcCtrl := (g.controllerOf src).getD src.owner
      if !g.stillInGame srcCtrl then acc
      else
        let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
        (g.staticAbilities src).foldl (fun acc ab =>
          match ab with
          | .ruleModifying cond? rm =>
            if cond?.all (EvalExpr.evalCondition g env) then
              rm.flatten.foldl (fun acc r =>
                match r with
                | .play (.mayPlayFrom (who := who) (fromZone := .library) (pred := pred)
                    (landsAllowed := landsAllowed) (linkedExile := false)
                    (payLifeInsteadOfMana := true) ..) =>
                  if EvalExpr.matchesPlayerFilter g env who p &&
                      (!g.isLand o || landsAllowed) &&
                      EvalExpr.evalObjectPred g env (.live o) pred then
                    acc.push {
                      player := p
                      landsAllowed := landsAllowed
                      payLifeEqualManaValue := true
                    }
                  else acc
                | _ => acc) acc
            else acc
          | _ => acc) acc) fromEffs

/-- Synthetic `PlayPermission`s for cards in `p`'s graveyard granted by active battlefield
static `.mayPlayFrom ... (fromZone := .graveyard) (payLifeInsteadOfMana := true)` abilities
(e.g. Eye of Duskmantle: pay life equal to mana value instead of mana cost; lands played normally). -/
def graveyardStaticPayLifePermissionsFor (g : Game) (p : PlayerId) (o : GameObject) :
    Array PlayPermission :=
  if !g.stillInGame p || o.zone != .graveyard p || o.owner != p || !isDiscardableCard o then #[]
  else
    g.battlefieldAndEmblems.foldl (fun acc src =>
      let srcCtrl := (g.controllerOf src).getD src.owner
      if !g.stillInGame srcCtrl then acc
      else
        let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
        (g.staticAbilities src).foldl (fun acc ab =>
          match ab with
          | .ruleModifying cond? rm =>
            if cond?.all (EvalExpr.evalCondition g env) then
              rm.flatten.foldl (fun acc r =>
                match r with
                | .play (.mayPlayFrom (who := who) (fromZone := .graveyard) (pred := pred)
                    (landsAllowed := landsAllowed) (linkedExile := false)
                    (payLifeInsteadOfMana := true) ..) =>
                  if EvalExpr.matchesPlayerFilter g env who p &&
                      (!g.isLand o || landsAllowed) &&
                      EvalExpr.evalObjectPred g env (.live o) pred then
                    acc.push {
                      player := p
                      landsAllowed := landsAllowed
                      payLifeEqualManaValue := true
                      fromGraveyard := true
                    }
                  else acc
                | _ => acc) acc
            else acc
          | _ => acc) acc) #[]

/-- True when casting `face` (`card`) at instant speed relies on its own
`castAsThoughFlash ... (sacrificeAtNextCleanupIfNonSorcery := true)` ability (e.g. Necromancy,
ruling 166: does not apply when sorcery timing or another flash effect already allows casting). -/
def spellFlashSacrificeAtNextCleanup (g : Game) (p : PlayerId) (card : GameObject) (face : CardDef) :
    Bool :=
  let sorceryOk :=
    !g.over && !(g.stack.any (·.objectId != card.id)) &&
      g.step.isMainPhase && g.activePlayer == p
  if sorceryOk || g.castSpellsOnlyAsSorcery p then false
  else
    let actualFace : CardDef :=
      match g.actualPrintedManaCost? card face with
      | some mc => if mc == face.manaCost then face else { face with manaCost := mc }
      | none => if face.name == "" then { face with manaCost := { symbols := #[] } } else face
    let spellObj : GameObject :=
      { card with
        zone := .stack
        controller := some p
        printed := actualFace
        status := { card.status with faceDown := (face.name == "") } }
    let (faceTypes, _, _) := g.faceCdaCharacteristics spellObj actualFace
    let originFaceObj :=
      { card with printed := actualFace, status := { card.status with faceDown := (face.name == "") } }
    let faceHasSorcerySpeed :=
      !faceTypes.contains .instant && !faceTypes.contains .land &&
        !KeywordAbility.hasFlash (g.currentKeywords spellObj) &&
        !KeywordAbility.hasFlash (g.currentKeywords originFaceObj)
    if !faceHasSorcerySpeed then false
    else
      let selfEnv : EvalEnv := { controller := p, sourceId := some card.id }
      let faceStatics := g.staticAbilities spellObj
      let hasOwnSacFlash :=
        faceStatics.any fun ab =>
          ab.anyRule fun cond? r =>
            match r with
            | .play (.castAsThoughFlash who spellPred true nth? false none true) =>
              EvalExpr.matchesPlayerFilter g selfEnv who p &&
                cond?.all (EvalExpr.evalCondition g selfEnv) &&
                nth?.all (fun n => g.countMatchingSpellsCastThisTurn p selfEnv spellPred + 1 == n)
            | _ => false
      if !hasOwnSacFlash then false
      else
        let hasPlainSelfFlash :=
          faceStatics.any fun ab =>
            ab.anyRule fun cond? r =>
              match r with
              | .play (.castAsThoughFlash who spellPred true nth? false none false) =>
                EvalExpr.matchesPlayerFilter g selfEnv who p &&
                  cond?.all (EvalExpr.evalCondition g selfEnv) &&
                  nth?.all (fun n => g.countMatchingSpellsCastThisTurn p selfEnv spellPred + 1 == n)
              | _ => false
        let spellView := EvalExpr.spellFaceView g card actualFace p (g.actualCastManaValue card face)
        let hasPeerFlash :=
          g.battlefieldAndEmblems.any fun o =>
            let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
            (g.staticAbilities o).any fun ab =>
              ab.anyRule fun cond? r =>
                match r with
                | .play (.castAsThoughFlash who spellPred false nth? false none false) =>
                  EvalExpr.matchesPlayerFilter g env who p &&
                    cond?.all (EvalExpr.evalCondition g env) &&
                    (match spellPred with
                     | .anyObject => true
                     | _ => EvalExpr.evalObjectPred g env spellView spellPred) &&
                    nth?.all (fun n => g.countMatchingSpellsCastThisTurn p env spellPred + 1 == n)
                | _ => false
        let hasNextSpellFlash :=
          g.activeEffects.any fun (_, eff) =>
            match eff with
            | .playerRule q (.nextSpellHasFlash spellPred) d =>
              q == p && g.durationActive d &&
                (match spellPred with
                 | .anyObject => true
                 | _ => EvalExpr.evalObjectPred g { controller := p } spellView spellPred)
            | _ => false
        let hasPermFlash :=
          (g.playPermissionsFor p card).any (fun pm => pm.asFlash || pm.ignoreTiming) ||
            (g.exiledBySourcePlayPermission? p card).any (fun pm => pm.asFlash || pm.ignoreTiming)
        !hasPlainSelfFlash && !hasPeerFlash && !hasNextSpellFlash && !hasPermFlash

/-- All `.playFromExile` permissions granting `p` permission to play `o`, optionally
including a synthetic permission for `mayCastExiledBySource` (Null Summoner, Maralen, Dawnhand Dissident)
and active `PlayerRule.mayPlayFromTopLibrary` permissions (Gwenom, Remorseless)
and static pay-life graveyard permissions (Eye of Duskmantle). -/
def allPlayPermissionsFor (g : Game) (p : PlayerId) (o : GameObject)
    (includeNullSummoner : Bool := true) : Array PlayPermission :=
  let base := g.playPermissionsFor p o
  if includeNullSummoner && g.stillInGame p && o.zone == .exile then
    match g.exiledBySourcePlayPermission? p o with
    | some perm => base.push perm
    | none => base
  else if o.zone == .library p then
    base ++ g.libraryTopPlayPermissionsFor p o
  else if o.zone == .graveyard p then
    base ++ g.graveyardStaticPayLifePermissionsFor p o
  else base

/-- Priority score for ranking competing `PlayPermission`s (`lifeOk` > `withoutManaCost` >
payable `payLifeEqualManaValue` > `anyMana` > `ignoreTiming` > `!fromAdventure`). -/
def playPermissionRank (g : Game) (p : PlayerId) (mv : Nat) (perm : PlayPermission) : Nat :=
  let lifeOk := !perm.payLifeEqualManaValue || g.canPayLife p mv
  (if lifeOk then 32 else 0) +
    (if perm.withoutManaCost then 16 else 0) +
    (if perm.payLifeEqualManaValue && lifeOk then 8 else 0) +
    (if perm.anyMana then 4 else 0) +
    (if perm.ignoreTiming then 2 else 0) +
    (if !perm.fromAdventure then 1 else 0)

/-- Choose the highest-ranked permission from `perms` (latest wins on ties). -/
def bestRankedPlayPermission? (g : Game) (p : PlayerId) (mv : Nat)
    (perms : Array PlayPermission) : Option PlayPermission :=
  perms.foldl (fun best? perm =>
    match best? with
    | none => some perm
    | some b =>
      if g.playPermissionRank p mv perm >= g.playPermissionRank p mv b then some perm
      else some b) none

/-- Timing-filtering mode for `Game.selectPlayPermission?`. -/
inductive PermTimingMode where
  /-- Prefer `ignoreTiming` permissions when `baseTimingOk` is false, falling back to all. -/
  | preferLegal
  /-- Require every candidate to satisfy `pm.ignoreTiming || baseTimingOk`. -/
  | requireLegal
  /-- Do not filter candidates by timing. -/
  | none
deriving DecidableEq, Inhabited, BEq

/-- Options controlling unified `PlayPermission` filtering and ranking
(`Game.selectPlayPermission?`). -/
structure PlayPermSelectOpts where
  face? : Option CardDef := none
  asAdventure : Bool := false
  asOmen : Bool := false
  preferNonAlt : Bool := false
  cleanOnly : Bool := false
  strictPaidImprovement : Bool := false
  resolutionIgnoreTiming : Bool := false
  timingMode : PermTimingMode := .preferLegal
  baseTimingOk? : Option Bool := none
  requirePriority : Bool := true
  ignorePending : Bool := false
  excludeStackId : Option ObjectId := none
  extraCleanPerms : Array PlayPermission := #[]
  includeNullSummoner : Bool := true
deriving Inhabited

/-- Unified `PlayPermission` filtering and ranking across `playPermissionFor?`,
`CastSpell.castSpell`, `Casting.paidResolutionOrigPerm?`, `Casting.proposalAltCleanPerm?`,
and `Agent.chooseCast` (CR 601.1a / 611.2a). -/
def selectPlayPermission? (g : Game) (p : PlayerId) (o : GameObject)
    (opts : PlayPermSelectOpts := {}) : Option PlayPermission :=
  let isAdv := opts.asAdventure || g.isAdventureFace o opts.face?
  let isAltSubFace := isAdv || opts.asOmen || g.isOmenFace o opts.face?
  let perms0 :=
    g.allPlayPermissionsFor p o (includeNullSummoner := opts.includeNullSummoner) ++
      opts.extraCleanPerms
  let p1 :=
    if isAdv then perms0.filter (!·.fromAdventure)
    else perms0.filter (!·.asAdventureOnly)
  let p1 :=
    match opts.face? with
    | some fc => p1.filter (fun pm => g.playPermMatchesFace o pm (some fc))
    | none => p1
  let p2 :=
    if opts.cleanOnly then p1.filter PlayPermission.isCleanAlt
    else if opts.preferNonAlt then
      let nonAlt := p1.filter (fun pm => !pm.withoutManaCost && !pm.payLifeEqualManaValue && pm.foretellCost?.isNone && !pm.waterbendManaValue && pm.altCost?.isNone)
      if nonAlt.isEmpty then p1 else nonAlt
    else p1
  if p2.isEmpty then none
  else
    let isExiledFaceDown := o.zone == .exile && o.status.faceDown
    let bc := if isExiledFaceDown then g.unmaskedCopiableValues o else g.baseCard o
    let oKws :=
      if isExiledFaceDown then
        g.currentKeywords { o with printed := bc, status := { o.status with faceDown := false } }
      else g.currentKeywords o
    let defaultFace := { bc with keywords := oKws }
    let timingFace :=
      match opts.face? with
      | some fc =>
        if !isAltSubFace && fc == bc then defaultFace
        else if !isAltSubFace && !fc.name.isEmpty && fc.name == bc.name then
          { fc with keywords := KeywordAbility.merge fc.keywords oKws }
        else fc
      | none => defaultFace
    let mv := g.faceManaValue o opts.face?
    let baseTimingOk :=
      opts.baseTimingOk?.getD
        (g.timingAllowsCast p timingFace
          (excludeStackId := opts.excludeStackId)
          (ignorePending := opts.ignorePending)
          (card? := some o)
          (requirePriority := opts.requirePriority))
    let forcedSorcery := g.castSpellsOnlyAsSorcery p
    let sorceryTimingOk : Bool :=
      match opts.excludeStackId with
      | some sid =>
        !g.over && !(g.stack.any (·.objectId != sid)) &&
          g.step.isMainPhase && g.activePlayer == p && (!opts.requirePriority || g.priority == p)
      | none =>
        if !opts.requirePriority then
          !g.over && !(g.stack.any (·.objectId != o.id)) &&
            g.step.isMainPhase && g.activePlayer == p
        else if opts.ignorePending then
          !g.over && g.stack.isEmpty &&
            g.step.isMainPhase && g.activePlayer == p && g.priority == p
        else g.asSorcery? p
    let permTimingOk (pm : PlayPermission) : Bool :=
      if pm.sorcerySpeedOnly then sorceryTimingOk
      else (!forcedSorcery && pm.ignoreTiming) || baseTimingOk
    let p3 :=
      match opts.timingMode with
      | .none => p2
      | .preferLegal =>
        let legal := p2.filter permTimingOk
        if !legal.isEmpty then legal else p2
      | .requireLegal =>
        p2.filter permTimingOk
    let p4 :=
      if opts.strictPaidImprovement then
        p3.filter fun pm =>
          pm.prepareSource.isNone &&
            (pm.withoutManaCost ||
              (pm.payLifeEqualManaValue && g.canPayLife p mv) ||
              (!pm.payLifeEqualManaValue &&
                (pm.anyMana || pm.extraGenericCost > 0 ||
                  (!opts.resolutionIgnoreTiming && pm.ignoreTiming))))
      else p3
    g.bestRankedPlayPermission? p mv p4

/-- Best active or pre-departure `.playFromExile` permission granting `p` permission
to play `o` from exile (CR 601.1a / 611.2a). -/
def playPermissionFor? (g : Game) (p : PlayerId) (o : GameObject)
    (face? : Option CardDef := none) : Option PlayPermission :=
  g.selectPlayPermission? p o { face?, timingMode := .preferLegal, requirePriority := false }

/-- Best active `.playFromExile` permission across living grantees for unattributed
mana-cost queries (`Costs.playManaCost` when `origPerm == none && card.controller == none`). -/
def bestActivePlayPermission? (g : Game) (o : GameObject)
    (face? : Option CardDef := none) : Option PlayPermission :=
  let perms0 :=
    g.activePlayPermissions o ++
      (if o.zone == .exile then
        g.livingPlayers.filterMap (fun pl => g.exiledBySourcePlayPermission? pl.id o)
       else #[])
  let perms :=
    if g.isAdventureFace o face? then perms0.filter (!·.fromAdventure) else perms0
  let perms :=
    match face? with
    | some fc => perms.filter (fun pm => g.playPermMatchesFace o pm (some fc))
    | none => perms
  if perms.isEmpty then none
  else
    let mv := g.faceManaValue o face?
    perms.foldl (fun best? perm =>
      match best? with
      | none => some perm
      | some b =>
        if g.playPermissionRank perm.player mv perm >= g.playPermissionRank b.player mv b then
          some perm
        else some b) none

/-- Whether `o` (`face`) has an active self-scoped static permission allowing `p` to
play/cast `o` from `zk` (CR 113.6c / 601.3 / 702.178b, e.g. `"You may cast this card
from your graveyard."` or `"Max speed — You may cast this card from your graveyard."`). -/
def hasSelfStaticPlayFromZone (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef)
    (zk : ZoneKind) (landsOnly : Bool := false) : Bool :=
  o.owner == p && isDiscardableCard o && !o.status.faceDown &&
    (if landsOnly then face.isLand else !face.isLand) &&
    let checkObj := if face == g.baseCard o then o else { o with printed := face }
    let kwFace :=
      if face == g.baseCard o then { face with keywords := g.currentKeywords o }
      else face
    let allStatics := g.staticAbilities checkObj ++ (KeywordAbility.expandAll kwFace.keywords).staticAbilities
    let env : EvalEnv := { controller := p, sourceId := some o.id }
    allStatics.any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (EvalExpr.evalCondition g env) &&
          match r with
          | .play (.mayPlayFrom (who := who) (fromZone := z) (pred := pred)
              (landsAllowed := landsAllowed) (linkedExile := false) (secondZone? := z2?)
              (enterCounter? := _) (asBeamMeUp := false) (zoneOwner? := none)
              (extraCost? := none) (altCost? := none) (thisCardOnly := thisCardOnly)
              (asWarp := false) (asBlitz := false) (asBestow := false) ..) =>
            (z == zk || z2? == some zk) &&
              (!landsOnly || landsAllowed) &&
              (thisCardOnly || pred == .sameAs .this) &&
              EvalExpr.matchesPlayerFilter g env who p
          | .play (.castOnlyFromZone z) =>
            z == zk && !landsOnly
          | _ => false

/-- Whether `p` may play `o` from exile under a granted or self-static permission (CR 701.18 / 716.3d / 702.178b). -/
def mayPlayFromExile (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  o.zone == .exile &&
  (g.hasSelfStaticPlayFromZone p o (g.baseCard o) .exile ||
    match g.playPermissionFor? p o with
    | some perm =>
      -- Ruling 744: only the current controller of the prepared permanent may
      -- cast the copy of its prepare spell.
      let mayCast :=
        match perm.prepareSource with
        | some src =>
          match g.findObject? src with
          | some perm => perm.isOnBattlefield && perm.status.prepared && g.controlledBy perm p
          | none => false
        | none => perm.player == p
      mayCast &&
        (match perm.requireSubtype with
         | none => true
         | some t => g.controlsAnySubtype p #[t])
    | none => false)

/-- True when `p` currently can't draw cards (CR 101.2 / 121, e.g. Mornsong Aria,
Spirit of the Labyrinth, Narset, Parter of Veils). -/
def playerCantDrawCards (g : Game) (p : PlayerId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  let drawnThisTurn := GameEvent.draws g.events g.turnNumber p lo hi
  let byEffect := g.activeEffects.any fun (_, eff) =>
    match eff with
    | .playerRule q .cantDrawCards d => q == p && g.durationActive d
    | .playerRule q (.maxDrawsPerTurn lim) d => q == p && g.durationActive d && drawnThisTurn ≥ lim
    | _ => false
  let byStatic (o : GameObject) : Bool :=
    let srcCtrl := (g.controllerOf o).getD o.owner
    g.stillInGame srcCtrl &&
      let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
      (g.staticAbilities o).any fun ab =>
        ab.anyRule fun cond? r =>
          match r with
          | .player (.cantDrawCards who) =>
            cond?.all (EvalExpr.evalCondition g env) &&
              EvalExpr.matchesPlayerFilter g env who p
          | .player (.maxDrawsPerTurn who lim) =>
            drawnThisTurn ≥ lim &&
              cond?.all (EvalExpr.evalCondition g env) &&
              EvalExpr.matchesPlayerFilter g env who p
          | _ => false
  byEffect || g.battlefield.any byStatic || (g.zoneObjects .command).any byStatic

/-- True when `p` currently draws cards from the bottom of their library instead of the top
(River Song). -/
def playerDrawsFromBottom (g : Game) (p : PlayerId) : Bool :=
  let byEffect := g.activeEffects.any fun (_, eff) =>
    match eff with
    | .playerRule q .drawFromBottom d => q == p && g.durationActive d
    | _ => false
  let byStatic (o : GameObject) : Bool :=
    let srcCtrl := (g.controllerOf o).getD o.owner
    g.stillInGame srcCtrl &&
      let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
      (g.staticAbilities o).any fun ab =>
        ab.anyRule fun cond? r =>
          match r with
          | .player (.drawFromBottom who) =>
            cond?.all (EvalExpr.evalCondition g env) &&
              EvalExpr.matchesPlayerFilter g env who p
          | _ => false
  byEffect || g.battlefieldAndEmblems.any byStatic

/-- True when `p` may foretell card `o` from hand via printed/Layer-6 foretell OR a granted
`StaticPlayRule.grantForetell` / `PlayerRule.grantForetell` (CR 702.143a / Singing Towers of Darillium).
Returns `some foretellCost` when granted via `grantForetell` (mana cost reduced by `{reduceGeneric}`). -/
def grantedForetellCost? (g : Game) (p : PlayerId) (o : GameObject) : Option CostSpec := Id.run do
  let bc := g.playBaseCard o
  if bc.isLand || bc.manaCost.symbols.isEmpty then return none
  for (_, eff) in g.activeEffects do
    match eff with
    | .playerRule q (.grantForetell cardPred red) d =>
      if q == p && g.durationActive d &&
          EvalExpr.evalObjectPred g { controller := p } (.live o) cardPred then
        return some (CostSpec.ofMana (bc.manaCost.reduceGeneric red))
    | _ => pure ()
  for src in g.battlefieldAndEmblems do
    let srcCtrl := (g.controllerOf src).getD src.owner
    if g.stillInGame srcCtrl then
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      for ab in g.staticAbilities src do
        match ab with
        | .ruleModifying cond? rm =>
          if cond?.all (EvalExpr.evalCondition g env) then
            for r in rm.flatten do
              match r with
              | .play (.grantForetell who cardPred red) =>
                if EvalExpr.matchesPlayerFilter g env who p &&
                    EvalExpr.evalObjectPred g env (.live o) cardPred then
                  return some (CostSpec.ofMana (bc.manaCost.reduceGeneric red))
              | _ => pure ()
        | _ => pure ()
  return none

/-- Cards in exile that `p` currently may play. -/
def exiledPlayable (g : Game) (p : PlayerId) : Array GameObject :=
  let exiled := g.zoneObjects .exile
  if exiled.isEmpty then #[]
  else
    let nonLinkedCands := g.boardStaticsCandidates staticHasNonLinkedExilePlay
    exiled.filter (fun o => g.mayPlayFromExile p o || g.mayCastExiledBySource p o (some nonLinkedCands))

/-- True when `p` controls a permanent with an active static `.play` rule matching `pred`. -/
def anyControlledPlayRule (g : Game) (p : PlayerId)
    (pred : GameObject → EvalEnv → StaticPlayRule → Bool) : Bool :=
  (g.boardStaticsCandidates staticHasAnyPlayRule).any fun src =>
    src.isOnBattlefield && g.controlledBy src p &&
      let env : EvalEnv := { controller := p, sourceId := some src.id }
      (g.staticAbilities src).any fun ab =>
        ab.anyRule fun cond? r =>
          cond?.all (EvalExpr.evalCondition g env) &&
            match r with
            | .play pr => pred src env pr
            | _ => false

/-- True when `o`'s graveyard owner matches `zoneOwner?` (`none` means only `p`'s own
graveyard; `some pf` allows matching graveyard owners such as `.any` for Coram). -/
private def playFromZoneOwnerMatches (g : Game) (env : EvalEnv) (p : PlayerId)
    (o : GameObject) (zk : ZoneKind) (zoneOwner? : Option PlayerFilter) : Bool :=
  if zk != .graveyard then true
  else
    match o.zone with
    | .graveyard zOwner =>
      match zoneOwner? with
      | none => zOwner == p && o.owner == p
      | some pf => EvalExpr.matchesPlayerFilter g env pf zOwner
    | _ => false

/-- Available `(sourceId, slotCardType)` slots for `p` to play or cast `o`
with `cardTypes` from a graveyard via a per-permanent-type (`Muldrotha, the Gravetide`)
or once-land-and-once-spell (`Coram, the Undertaker`) static permission.
For per-permanent-type, playing a land uses `.land` and casting a permanent spell uses any
unused non-land permanent type; for once-land-and-once-spell, playing a land uses `.land`
and casting any spell uses `.instant`. -/
def availableMuldrothaSlotsFor (g : Game) (p : PlayerId) (o : GameObject)
    (cardTypes : Array CardType) : Array (ObjectId × CardType) := Id.run do
  let permEligible : Array CardType :=
    if cardTypes.contains .land then #[.land]
    else cardTypes.filter (fun ct => ct.isPermanentType && ct != .land)
  let coramEligible : Array CardType :=
    if cardTypes.contains .land then #[.land] else #[.instant]
  let mut out : Array (ObjectId × CardType) := #[]
  for src in g.boardStaticsCandidates staticHasMuldrothaSlot do
    let srcCtrl := (g.controllerOf src).getD src.owner
    if g.stillInGame srcCtrl && g.isOnActiveTeam srcCtrl then
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      let mut slotTypes : Array CardType := #[]
      for ab in g.staticAbilities src do
        let rulePairs : Array (Option Condition × RuleModification) :=
          match ab with
          | .ruleModifying cond? rm => rm.flatten.map (cond?, ·)
          | .continuous cond? _ mod =>
            mod.flatten.foldl (fun acc m =>
              match m with
              | .applyRule rm => acc ++ rm.flatten.map (cond?, ·)
              | _ => acc) #[]
          | _ => #[]
        for (cond?, r) in rulePairs do
          if cond?.all (EvalExpr.evalCondition g env) then
            match r with
            | .play (.mayPlayFrom (who := who) (fromZone := z) (pred := pred)
                (landsAllowed := landsAllowed) (linkedExile := false) (secondZone? := z2?)
                (zoneOwner? := zo?) (asBeamMeUp := false) (extraCost? := none)
                (altCost? := none) (thisCardOnly := false) (asSneak := false)
                (perPermanentTypeEachTurn := perPerm)
                (onceLandAndOnceSpellEachTurn := onceLS) ..) =>
              if (perPerm || onceLS) &&
                  (z == .graveyard || z2? == some .graveyard) &&
                  playFromZoneOwnerMatches g env p o .graveyard zo? &&
                  EvalExpr.matchesPlayerFilter g env who p &&
                  (!cardTypes.contains .land || landsAllowed) &&
                  EvalExpr.evalObjectPred g env (.live o) pred then
                let elig := if perPerm then permEligible else coramEligible
                for ct in elig do
                  if !slotTypes.contains ct then
                    slotTypes := slotTypes.push ct
            | _ => pure ()
      if !slotTypes.isEmpty then
        let used := g.muldrothaUsedTypesThisTurn p src.id
        for ct in slotTypes do
          if !used.contains ct && !out.contains (src.id, ct) then
            out := out.push (src.id, ct)
  return out

/-- Mole Man / Crucible / Serra Paragon / Muldrotha: whether `p` controls a permanent
allowing them to play land cards from their graveyard (CR 305.9). -/
def controlsPlayLandsFromGraveyard (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any (fun (_, eff) =>
    match eff with
    | .playerRule q (.mayPlayFromGraveyard true _ none _ _ _) d => q == p && g.durationActive d
    | _ => false) ||
  g.anyControlledPlayRule p fun src env pr =>
    match pr with
    | .mayPlayFrom (who := who) (fromZone := z) (pred := pred) (landsAllowed := true)
        (linkedExile := false) (onceEachTurn := onceEachTurn) (secondZone? := z2?)
        (asBeamMeUp := false) (extraCost? := none) (altCost? := none)
        (thisCardOnly := false) (asSneak := false)
        (perPermanentTypeEachTurn := perPermType) .. =>
      (z == .graveyard || z2? == some .graveyard) &&
        (!onceEachTurn || (g.isOnActiveTeam env.controller && !g.optionalOnceUsedThisTurn src.id)) &&
        (!perPermType || (g.isOnActiveTeam env.controller && !(g.muldrothaUsedTypesThisTurn p src.id).contains .land)) &&
        (pred == .hasType .land || pred == .anyObject ||
          match pred with | .any ps => ps.contains (.hasType .land) | _ => false) &&
        EvalExpr.matchesPlayerFilter g env who p
    | _ => false

/-- One-shot active `PlayerRule.mayPlayFromGraveyard` permission (`The Tomb of Aclazotz` ruling
12666): returns `(effectId, enterCounter?, enterAddSubtype?)` for the first active one-shot
permission matching `o`. Exposed alongside non-one-shot static permissions (e.g. Muldrotha)
so the caster can choose which graveyard permission to use. -/
def activeGyOneShotGrant? (g : Game) (p : PlayerId) (o : GameObject) :
    Option (EffectId × Option CounterKind × Option CardSubtype) :=
  if o.zone != .graveyard p || o.owner != p then none
  else
    g.activeEffects.findSome? fun (eid, eff) =>
      match eff with
      | .playerRule q (.mayPlayFromGraveyard landsAllowed pred none ck? true sub?) d =>
        if q == p && g.durationActive d && (!g.isLand o || landsAllowed) &&
            EvalExpr.evalObjectPred g { controller := q } (.live o) pred then
          some (eid, ck?, sub?)
        else none
      | _ => none

/-- Whether `p` controls a non-one-shot static permission to play `o` from zone `zk`
(battlefield/emblem static rules, Muldrotha, or non-one-shot active `PlayerRule.mayPlayFromGraveyard`,
excluding one-shot grants handled by `activeGyOneShotGrant?`). -/
def controlsNonOneShotStaticPlayFromZone (g : Game) (p : PlayerId) (o : GameObject) (zk : ZoneKind) : Bool :=
  (zk == .graveyard && o.zone == .graveyard p && o.owner == p &&
    g.activeEffects.any fun (_, eff) =>
      match eff with
      | .playerRule q (.mayPlayFromGraveyard landsAllowed pred none _ false _) d =>
        q == p && g.durationActive d && (!g.isLand o || landsAllowed) &&
          EvalExpr.evalObjectPred g { controller := q } (.live o) pred
      | _ => false) ||
  g.anyControlledPlayRule p fun src env pr =>
    match pr with
    | .mayPlayFrom (who := who) (fromZone := z) (pred := pred) (landsAllowed := landsAllowed)
        (linkedExile := false) (onceEachTurn := onceEachTurn) (secondZone? := z2?)
        (zoneOwner? := zo?) (asBeamMeUp := false) (extraCost? := none) (altCost? := none)
        (thisCardOnly := false) (asSneak := false)
        (duringYourTurnOnly := duringYourTurn)
        (perPermanentTypeEachTurn := perPermType) (payLifeInsteadOfMana := false)
        (onceLandAndOnceSpellEachTurn := onceLandAndSpell) .. =>
      (z == zk || z2? == some zk) &&
        playFromZoneOwnerMatches g env p o zk zo? &&
        (!duringYourTurn || g.isOnActiveTeam env.controller) &&
        (!onceEachTurn || (g.isOnActiveTeam env.controller && !g.optionalOnceUsedThisTurn src.id)) &&
        (!perPermType ||
          (zk == .graveyard && g.isOnActiveTeam env.controller &&
            let cts := g.types o
            let eligible :=
              if cts.contains .land then #[.land]
              else cts.filter (fun ct => ct.isPermanentType && ct != .land)
            let used := g.muldrothaUsedTypesThisTurn p src.id
            eligible.any (!used.contains ·))) &&
        (!onceLandAndSpell ||
          (zk == .graveyard && g.isOnActiveTeam env.controller &&
            let slot := if g.isLand o then CardType.land else CardType.instant
            !(g.muldrothaUsedTypesThisTurn p src.id).contains slot)) &&
        EvalExpr.matchesPlayerFilter g env who p &&
        (!g.isLand o || landsAllowed) &&
        (EvalExpr.evalObjectPred g env (.live o) pred ||
          (zk == .library && o.zone == .library p && !g.isLand o &&
            (g.baseCard o).manaCost.containsX &&
            let rec hasMvGe : ObjectPred → Bool
              | .stat .manaValue .ge _ | .stat .manaValue .gt _ => true
              | .any ps => ps.any hasMvGe
              | .all ps => ps.any hasMvGe
              | _ => false
            hasMvGe pred))
    | _ => false

/-- True when `p` controls a permanent or active graveyard rule allowing `p` to
play or cast `o` from zone `zk` (CR 601.3 / 305.1). -/
def controlsStaticPlayFromZone (g : Game) (p : PlayerId) (o : GameObject) (zk : ZoneKind) : Bool :=
  g.controlsNonOneShotStaticPlayFromZone p o zk ||
    (zk == .graveyard && (g.activeGyOneShotGrant? p o).isSome)

/-- True when `p` controls a permanent with a static `.mayPlayFrom ... (asSneak := true)`
allowing `p` to cast `o` from zone `zk` using a sneak ability (e.g. Ninja Teen level 3). -/
def controlsStaticPlayFromZoneAsSneak (g : Game) (p : PlayerId) (o : GameObject) (zk : ZoneKind) : Bool :=
  g.anyControlledPlayRule p fun src env pr =>
    match pr with
    | .mayPlayFrom (who := who) (fromZone := z) (pred := pred) (landsAllowed := landsAllowed)
        (linkedExile := false) (onceEachTurn := onceEachTurn) (secondZone? := z2?)
        (asBeamMeUp := false) (extraCost? := none) (altCost? := none)
        (thisCardOnly := false) (asSneak := true) (perPermanentTypeEachTurn := false) .. =>
      (z == zk || z2? == some zk) &&
        (!onceEachTurn || (g.isOnActiveTeam env.controller && !g.optionalOnceUsedThisTurn src.id)) &&
        EvalExpr.matchesPlayerFilter g env who p &&
        (!g.isLand o || landsAllowed) &&
        (EvalExpr.evalObjectPred g env (.live o) pred ||
          (zk == .library && o.zone == .library p && !g.isLand o &&
            (g.baseCard o).manaCost.containsX &&
            let rec hasMvGe : ObjectPred → Bool
              | .stat .manaValue .ge _ | .stat .manaValue .gt _ => true
              | .any ps => ps.any hasMvGe
              | .all ps => ps.any hasMvGe
              | _ => false
            hasMvGe pred))
    | _ => false

/-- All payable sneak mana costs for casting `o` (`kwFace`), combining `kwFace.sneakCost`
and active battlefield/command `StaticPlayRule.grantSneak` abilities (e.g. Ninja Teen level 3). -/
def effectiveSneakCosts (g : Game) (p : PlayerId) (o : GameObject) (kwFace : CardDef) :
    Array ManaCost := Id.run do
  let mut out : Array ManaCost :=
    match kwFace.sneakCost with
    | some c => #[c]
    | none => #[]
  if o.zone == .graveyard p && o.owner == p && isDiscardableCard o && !kwFace.isLand then
    for src in g.battlefieldAndEmblems do
      let srcCtrl := (g.controllerOf src).getD src.owner
      if g.stillInGame srcCtrl then
        let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
        for ab in g.staticAbilities src do
          match ab with
          | .continuous cond? sc mod =>
            if sc.zones.zones.contains .graveyard &&
                cond?.all (EvalExpr.evalCondition g env) &&
                (match sc.zones.owner with
                 | .any => true
                 | .matching pf => EvalExpr.matchesPlayerFilter g env pf o.owner
                 | .ofPlayer pe => (EvalExpr.evalPlayer g env pe).contains o.owner) &&
                EvalExpr.evalObjectPred g env (.live o) sc.pred then
              for m in mod.flatten do
                match m with
                | .grantKeywords kws =>
                  for kw in kws do
                    if let .sneak cs := kw then
                      if !out.contains cs.mana then
                        out := out.push cs.mana
                | _ => pure ()
          | _ => pure ()
          let rulePairs : Array (Option Condition × RuleModification) :=
            match ab with
            | .ruleModifying cond? rm => rm.flatten.map (cond?, ·)
            | .continuous cond? _ mod =>
              mod.flatten.foldl (fun acc m =>
                match m with
                | .applyRule rm => acc ++ rm.flatten.map (cond?, ·)
                | _ => acc) #[]
            | _ => #[]
          for (cond?, r) in rulePairs do
            if cond?.all (EvalExpr.evalCondition g env) then
              match r with
              | .play (.grantSneak who cardPred cs) =>
                if EvalExpr.matchesPlayerFilter g env who p &&
                    EvalExpr.evalObjectPred g env (.live o) cardPred then
                  if !out.contains cs.mana then
                    out := out.push cs.mana
              | _ => pure ()
  return out

/-- If `p` relies on a static `.mayPlayFrom` permission to play/cast `o` from zone `zk`,
returns `(onceSourceId?, grantDieExileGainLife?, enterCounter?)` for the matching permission
(preferring an unrestricted permission without `onceEachTurn`, `grantDieExileGainLife?`, or a
`.finality` entry counter when one exists, e.g. Crucible of Worlds alongside Serra Paragon). -/
def staticPlayFromZoneGrants? (g : Game) (p : PlayerId) (o : GameObject) (zk : ZoneKind) :
    Option (Option ObjectId × Option Nat × Option CounterKind) := Id.run do
  let mut best? : Option (Option ObjectId × Option Nat × Option CounterKind) := none
  if zk == .graveyard && o.zone == .graveyard p && o.owner == p then
    for (_, eff) in g.activeEffects do
      match eff with
      | .playerRule q (.mayPlayFromGraveyard landsAllowed pred extraCost? (some ck) oneShot _) d =>
        if !oneShot && q == p && g.durationActive d && (!g.isLand o || landsAllowed) &&
            (extraCost?.isNone || !g.controlsNonOneShotStaticPlayFromZone p o .graveyard) &&
            EvalExpr.evalObjectPred g { controller := q } (.live o) pred then
          best? := some (none, none, some ck)
      | _ => pure ()
  for src in g.battlefieldAndEmblems do
    let srcCtrl := (g.controllerOf src).getD src.owner
    if g.stillInGame srcCtrl then
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      for ab in g.staticAbilities src do
        let rulePairs : Array (Option Condition × RuleModification) :=
          match ab with
          | .ruleModifying cond? rm => rm.flatten.map (cond?, ·)
          | .continuous cond? _ mod =>
            mod.flatten.foldl (fun acc m =>
              match m with
              | .applyRule rm => acc ++ rm.flatten.map (cond?, ·)
              | _ => acc) #[]
          | _ => #[]
        for (cond?, r) in rulePairs do
          if cond?.all (EvalExpr.evalCondition g env) then
            match r with
            | .play (.mayPlayFrom (who := who) (fromZone := z) (pred := pred)
                (landsAllowed := landsAllowed) (linkedExile := false)
                (onceEachTurn := onceEachTurn) (secondZone? := z2?)
                (enterCounter? := enterCtr?) (asBeamMeUp := false) (zoneOwner? := zo?)
                (extraCost? := none) (altCost? := none) (thisCardOnly := false)
                (grantDieExileGainLife? := grantDie?) (asSneak := false)
                (enterCounterCreaturesOnly := enterCtrCreaturesOnly)
                (duringYourTurnOnly := duringYourTurn)
                (perPermanentTypeEachTurn := false)
                (onceLandAndOnceSpellEachTurn := false) ..) =>
              if (z == zk || z2? == some zk) &&
                  playFromZoneOwnerMatches g env p o zk zo? &&
                  (!duringYourTurn || g.isOnActiveTeam srcCtrl) &&
                  (!onceEachTurn || (g.isOnActiveTeam srcCtrl && !g.optionalOnceUsedThisTurn src.id)) &&
                  EvalExpr.matchesPlayerFilter g env who p &&
                  (!g.isLand o || landsAllowed) &&
                  EvalExpr.evalObjectPred g env (.live o) pred then
                let effCtr? :=
                  if enterCtrCreaturesOnly && !g.isCreature o then none else enterCtr?
                let entry := (if onceEachTurn then some src.id else none, grantDie?, effCtr?)
                let noDownside := entry.1.isNone && entry.2.1.isNone && entry.2.2 != some .finality
                if noDownside && entry.2.2.isSome then
                  return some entry
                else if noDownside then
                  best? := some entry
                else if best?.isNone then
                  best? := some entry
            | _ => pure ()
  if o.owner == p && isDiscardableCard o && !o.status.faceDown then
    let selfEnv : EvalEnv := { controller := p, sourceId := some o.id }
    for ab in g.staticAbilities o do
      let rulePairs : Array (Option Condition × RuleModification) :=
        match ab with
        | .ruleModifying cond? rm => rm.flatten.map (cond?, ·)
        | .continuous cond? _ mod =>
          mod.flatten.foldl (fun acc m =>
            match m with
            | .applyRule rm => acc ++ rm.flatten.map (cond?, ·)
            | _ => acc) #[]
        | _ => #[]
      for (cond?, r) in rulePairs do
        if cond?.all (EvalExpr.evalCondition g selfEnv) then
          match r with
          | .play (.mayPlayFrom (who := who) (fromZone := z) (pred := pred)
              (landsAllowed := landsAllowed) (linkedExile := false)
              (onceEachTurn := onceEachTurn) (secondZone? := z2?)
              (enterCounter? := enterCtr?) (asBeamMeUp := false) (zoneOwner? := none)
              (extraCost? := none) (altCost? := none) (thisCardOnly := thisCardOnly)
              (grantDieExileGainLife? := grantDie?) (asWarp := false) (asBlitz := false) (asBestow := false)
              (asSneak := false) (enterCounterCreaturesOnly := enterCtrCreaturesOnly)
              (perPermanentTypeEachTurn := false) ..) =>
            if (z == zk || z2? == some zk) &&
                (thisCardOnly || pred == .sameAs .this) &&
                (!g.isLand o || landsAllowed) &&
                EvalExpr.matchesPlayerFilter g selfEnv who p then
              let effCtr? :=
                if enterCtrCreaturesOnly && !g.isCreature o then none else enterCtr?
              let entry := (if onceEachTurn then some o.id else none, grantDie?, effCtr?)
              let noDownside := entry.1.isNone && entry.2.1.isNone && entry.2.2 != some .finality
              if noDownside && entry.2.2.isSome then
                return some entry
              else if noDownside then
                best? := some entry
              else if best?.isNone then
                best? := some entry
          | _ => pure ()
  return best?

/-- Whether `p` relies on a static `.mayPlayFrom ... (entersTapped := true)` permission
(e.g. Edgar, Master Machinist) to cast `o` from zone `zk`, and no non-tapped static permission
applies. -/
def staticPlayFromZoneEntersTapped (g : Game) (p : PlayerId) (o : GameObject) (zk : ZoneKind) : Bool := Id.run do
  let mut hasTapped := false
  let mut hasUntapped := false
  for src in g.battlefieldAndEmblems do
    let srcCtrl := (g.controllerOf src).getD src.owner
    if g.stillInGame srcCtrl then
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      for ab in g.staticAbilities src do
        let rulePairs : Array (Option Condition × RuleModification) :=
          match ab with
          | .ruleModifying cond? rm => rm.flatten.map (cond?, ·)
          | .continuous cond? _ mod =>
            mod.flatten.foldl (fun acc m =>
              match m with
              | .applyRule rm => acc ++ rm.flatten.map (cond?, ·)
              | _ => acc) #[]
          | _ => #[]
        for (cond?, r) in rulePairs do
          if cond?.all (EvalExpr.evalCondition g env) then
            match r with
            | .play (.mayPlayFrom (who := who) (fromZone := z) (pred := pred)
                (landsAllowed := landsAllowed) (linkedExile := false)
                (onceEachTurn := onceEachTurn) (secondZone? := z2?)
                (asBeamMeUp := false) (extraCost? := none) (altCost? := none)
                (thisCardOnly := false) (asSneak := false)
                (perPermanentTypeEachTurn := false) (entersTapped := entTap) ..) =>
              if (z == zk || z2? == some zk) &&
                  (!onceEachTurn || (g.isOnActiveTeam srcCtrl && !g.optionalOnceUsedThisTurn src.id)) &&
                  EvalExpr.matchesPlayerFilter g env who p &&
                  (!g.isLand o || landsAllowed) &&
                  EvalExpr.evalObjectPred g env (.live o) pred then
                if entTap then hasTapped := true else hasUntapped := true
            | _ => pure ()
  return hasTapped && !hasUntapped

/-- Whether `p` has a matching static `.mayPlayFrom ... (grantHaste := true)` permission
(e.g. Thundermane Dragon) to cast `o` from zone `zk`. -/
def staticPlayFromZoneGrantsHaste (g : Game) (p : PlayerId) (o : GameObject) (zk : ZoneKind) : Bool := Id.run do
  for src in g.battlefieldAndEmblems do
    let srcCtrl := (g.controllerOf src).getD src.owner
    if g.stillInGame srcCtrl then
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      for ab in g.staticAbilities src do
        let rulePairs : Array (Option Condition × RuleModification) :=
          match ab with
          | .ruleModifying cond? rm => rm.flatten.map (cond?, ·)
          | .continuous cond? _ mod =>
            mod.flatten.foldl (fun acc m =>
              match m with
              | .applyRule rm => acc ++ rm.flatten.map (cond?, ·)
              | _ => acc) #[]
          | _ => #[]
        for (cond?, r) in rulePairs do
          if cond?.all (EvalExpr.evalCondition g env) then
            match r with
            | .play (.mayPlayFrom (who := who) (fromZone := z) (pred := pred)
                (landsAllowed := landsAllowed) (linkedExile := false)
                (onceEachTurn := onceEachTurn) (secondZone? := z2?)
                (asBeamMeUp := false) (extraCost? := none) (altCost? := none)
                (thisCardOnly := false) (asSneak := false)
                (perPermanentTypeEachTurn := false) (grantHaste := true) ..) =>
              if (z == zk || z2? == some zk) &&
                  (!onceEachTurn || (g.isOnActiveTeam srcCtrl && !g.optionalOnceUsedThisTurn src.id)) &&
                  EvalExpr.matchesPlayerFilter g env who p &&
                  (!g.isLand o || landsAllowed) &&
                  EvalExpr.evalObjectPred g env (.live o) pred then
                return true
            | _ => pure ()
  return false

/-- If `p` relies on a static `.mayPlayFrom ... (extraCost? := some ec)` permission
(e.g. Exploration Broodship) to cast `o` from zone `zk`, returns `(ec, onceSourceId?)`.
Returns `none` when an unrestricted (`extraCost? := none`) static permission applies. -/
def staticPlayFromZoneExtraCost? (g : Game) (p : PlayerId) (o : GameObject) (zk : ZoneKind) :
    Option (CostSpec × Option ObjectId) := Id.run do
  if g.isLand o || g.controlsNonOneShotStaticPlayFromZone p o zk then return none
  if zk == .graveyard && o.zone == .graveyard p && o.owner == p then
    for (_, eff) in g.activeEffects do
      match eff with
      | .playerRule q (.mayPlayFromGraveyard landsAllowed pred (some ec) _ _ _) d =>
        if q == p && g.durationActive d && (!g.isLand o || landsAllowed) &&
            EvalExpr.evalObjectPred g { controller := q } (.live o) pred then
          return some (ec, none)
      | _ => pure ()
  for src in g.battlefieldAndEmblems do
    let srcCtrl := (g.controllerOf src).getD src.owner
    if g.stillInGame srcCtrl then
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      for ab in g.staticAbilities src do
        let rulePairs : Array (Option Condition × RuleModification) :=
          match ab with
          | .ruleModifying cond? rm => rm.flatten.map (cond?, ·)
          | .continuous cond? _ mod =>
            mod.flatten.foldl (fun acc m =>
              match m with
              | .applyRule rm => acc ++ rm.flatten.map (cond?, ·)
              | _ => acc) #[]
          | _ => #[]
        for (cond?, r) in rulePairs do
          if cond?.all (EvalExpr.evalCondition g env) then
            match r with
            | .play (.mayPlayFrom (who := who) (fromZone := z) (pred := pred)
                (linkedExile := false) (onceEachTurn := onceEachTurn)
                (secondZone? := z2?) (asBeamMeUp := false)
                (extraCost? := some ec) (altCost? := none) (thisCardOnly := false)
                (asSneak := false) (perPermanentTypeEachTurn := false) ..) =>
              if (z == zk || z2? == some zk) &&
                  (!onceEachTurn || (g.isOnActiveTeam srcCtrl && !g.optionalOnceUsedThisTurn src.id)) &&
                  EvalExpr.matchesPlayerFilter g env who p &&
                  EvalExpr.evalObjectPred g env (.live o) pred then
                return some (ec, if onceEachTurn then some src.id else none)
            | _ => pure ()
  return none

/-- Beam me up cost granted to `o` in `p`'s graveyard when optionally returning
`returnedId?`, either printed on `o` or granted by a static
`.mayPlayFrom ... (asBeamMeUp := true)` (CR 702.196a; TRK ruling 1172: a grantor
with `cantReturnSource := true` cannot be returned for its own granted permission,
but can still be returned for a card's printed beam me up ability). -/
def effectiveBeamMeUpCostFor? (g : Game) (p : PlayerId) (o : GameObject)
    (returnedId? : Option ObjectId := none) : Option CostSpec :=
  match ({ g.baseCard o with keywords := g.currentKeywords o }).beamMeUpCost? with
  | some c => some c
  | none =>
    if o.zone != .graveyard p || !g.isInstantOrSorcery o then none
    else
      let granted := g.anyControlledPlayRule p fun src env pr =>
        match pr with
        | .mayPlayFrom (who := who) (fromZone := z) (pred := pred) (linkedExile := false)
            (secondZone? := z2?) (asBeamMeUp := true) (cantReturnSource := cantRetSrc) .. =>
          (z == .graveyard || z2? == some .graveyard) &&
            (!cantRetSrc || returnedId?.all (· != src.id)) &&
            EvalExpr.matchesPlayerFilter g env who p &&
            EvalExpr.evalObjectPred g env (.live o) pred
        | _ => false
      if granted then some (CostSpec.ofMana (g.baseCard o).manaCost) else none

/-- Beam me up cost granted to `o` in `p`'s graveyard, either printed on `o` or
granted by a static `.mayPlayFrom ... (asBeamMeUp := true)` (CR 702.196a). -/
def effectiveBeamMeUpCost? (g : Game) (p : PlayerId) (o : GameObject) : Option CostSpec :=
  g.effectiveBeamMeUpCostFor? p o none

/-- All payable escape costs for casting `o` (`face`) from `p`'s graveyard (CR 702.138a),
combining printed/Layer-6 `.escape` keywords and battlefield `StaticPlayRule.grantEscape`
(e.g. Underworld Breach). Excludes lands and faces with no mana cost (`face.manaCost.symbols.isEmpty`,
CR 118.6). -/
def playableEscapeCosts (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef) :
    Array CostSpec := Id.run do
  if o.zone != .graveyard p || o.owner != p || !isDiscardableCard o || face.isLand then
    return #[]
  let mut out : Array CostSpec := #[]
  let kwFace :=
    if face == g.baseCard o then { face with keywords := g.currentKeywords o }
    else face
  for kw in kwFace.keywords do
    if let .escape cs := kw then
      if !cs.items.isEmpty && !out.contains cs then
        out := out.push cs
  if !face.manaCost.symbols.isEmpty then
    for src in g.battlefieldAndEmblems do
      let srcCtrl := (g.controllerOf src).getD src.owner
      if g.stillInGame srcCtrl then
        let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
        for ab in g.staticAbilities src do
          match ab with
          | .ruleModifying cond? rm =>
            if cond?.all (EvalExpr.evalCondition g env) then
              for r in rm.flatten do
                match r with
                | .play (.grantEscape who cardPred extraCost) =>
                  if EvalExpr.matchesPlayerFilter g env who p &&
                      EvalExpr.evalObjectPred g env (.live o) cardPred then
                    let escCs : CostSpec :=
                      { items := #[.mana face.manaCost] ++ extraCost.items }
                    if !out.contains escCs then
                      out := out.push escCs
                | _ => pure ()
          | _ => pure ()
  return out

/-- All flashback costs granted to `o` (`face`) in `p`'s graveyard by active
battlefield/command `StaticPlayRule.grantFlashback` abilities (e.g. Iroh, Grand Lotus;
CR 702.34a / 118.6). -/
def staticGrantedFlashbackCosts (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef) :
    Array CostSpec := Id.run do
  if o.zone != .graveyard p || o.owner != p || !isDiscardableCard o || face.isLand then
    return #[]
  let mut out : Array CostSpec := #[]
  let sources := (g.battlefield ++ g.zoneObjects .command).push o
  for src in sources do
    let isSelfGy := src.id == o.id
    let srcCtrl := if isSelfGy then p else (g.controllerOf src).getD src.owner
    if g.stillInGame srcCtrl then
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      let abs := if isSelfGy then face.staticAbilities else g.staticAbilities src
      for ab in abs do
        match ab with
        | .ruleModifying cond? rm =>
          if cond?.all (EvalExpr.evalCondition g env) then
            for r in rm.flatten do
              match r with
              | .play (.grantFlashback who cardPred fixedCost?) =>
                let checkObj := if face == g.baseCard o then o else { o with printed := face }
                let selfPredOk := !isSelfGy || cardPred == .sameAs .this
                if selfPredOk && EvalExpr.matchesPlayerFilter g env who p &&
                    EvalExpr.evalObjectPred g env (.live checkObj) cardPred then
                  let fbCs? : Option CostSpec :=
                    match fixedCost? with
                    | some cs => if cs.items.isEmpty then none else some cs
                    | none =>
                      if face.manaCost.symbols.isEmpty then none
                      else some (CostSpec.ofMana face.manaCost)
                  if let some fbCs := fbCs? then
                    if !out.contains fbCs then
                      out := out.push fbCs
              | _ => pure ()
        | _ => pure ()
  return out

/-- True when `oid` was discarded this turn (CR 702.187b Mayhem). -/
def wasDiscardedThisTurn (g : Game) (oid : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  let hi' := min hi g.events.size
  Id.run do
    for h : i in [lo : hi'] do
      match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))).change with
      | .rules (.zone (.moved before after _ _ .discard _ _ _)) =>
        if after.id == some oid || before.id == some oid then
          return true
      | _ => pure ()
    return false

/-- All payable Mayhem costs for casting `o` (`face`) from `p`'s graveyard (CR 702.187b),
combining printed `Mayhem` keywords and static `StaticPlayRule.grantMayhem` (e.g. Green Goblin). -/
def playableMayhemCosts (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef) :
    Array CostSpec := Id.run do
  if o.zone != .graveyard p || o.owner != p || !isDiscardableCard o || face.isLand ||
      !g.wasDiscardedThisTurn o.id then
    return #[]
  let mut out : Array CostSpec := #[]
  let kwFace :=
    if face == g.baseCard o then { face with keywords := g.currentKeywords o }
    else face
  for kw in kwFace.keywords do
    if let .mayhem cs := kw then
      if !out.contains cs then
        out := out.push cs
  let checkObj := if face == g.baseCard o then o else { o with printed := face }
  for src in g.battlefieldAndEmblems do
    let srcCtrl := (g.controllerOf src).getD src.owner
    if g.stillInGame srcCtrl then
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      for ab in g.staticAbilities src do
        match ab with
        | .ruleModifying cond? rm =>
          if cond?.all (EvalExpr.evalCondition g env) then
            for r in rm.flatten do
              match r with
              | .play (.grantMayhem who pred fixedCost?) =>
                if EvalExpr.matchesPlayerFilter g env who p &&
                    EvalExpr.evalObjectPred g env (.live checkObj) pred then
                  let cs : CostSpec := fixedCost?.getD (CostSpec.ofMana face.manaCost)
                  if !out.contains cs then
                    out := out.push cs
              | _ => pure ()
        | _ => pure ()
  return out

/-- True when `o` is a land card with costless Mayhem in `p`'s graveyard that was discarded this turn
(CR 702.187c, e.g. Oscorp Industries). -/
def mayPlayLandWithMayhem (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  o.zone == .graveyard p && o.owner == p && isDiscardableCard o &&
    g.isLand o && g.wasDiscardedThisTurn o.id &&
    (g.currentKeywords o).any (fun | .mayhem _ => true | _ => false)

/-- Optional discard card predicate on a `CostSpec` (e.g. Retrace requires a land card). -/
def discardPredOfCostSpec? (cs : CostSpec) : Option ObjectPred :=
  cs.items.findSome? fun
    | .discard _ (.matching pred) => some pred
    | _ => none

/-- True when `cs` contains only at most one single-card discard (`.discard (.exact 1)`)
and/or life payment, handled via the single-card `needsDiscardCard` proposal slot
(e.g. Alien Symbiosis, Retrace). Multi-card discards (e.g. Me, the Immortal's
`"discard two cards"`) or other object-pick extra costs route through
`costPicksOfCostSpec` via `origPerm.extraCost?`. -/
def isSimpleSelfGyExtraCost (cs : CostSpec) : Bool :=
  let discCount := (cs.items.filter fun | .discard .. => true | _ => false).size
  discCount ≤ 1 &&
    cs.items.all fun
      | .discard (.exact 1) .hand | .discard (.exact 1) (.matching _)
      | .payLife _ => true
      | _ => false

/-- Discardable cards in `p`'s hand matching an optional `ObjectPred`, excluding `excludeId?`. -/
def discardableHandIdsMatching (g : Game) (p : PlayerId)
    (pred? : Option ObjectPred := none) (excludeId? : Option ObjectId := none) : Array ObjectId :=
  let env : EvalEnv := { controller := p }
  (g.discardableHandIds p).filter fun cid =>
    excludeId? != some cid &&
      match pred? with
      | none => true
      | some pred =>
        (g.findObject? cid).any fun c => EvalExpr.evalObjectPred g env (.live c) pred

/-- Self-static graveyard play permissions with an extra additional cost
(e.g. Alien Symbiosis, Dragon Man, Retrace CR 702.81a: "You may cast this card
from your graveyard by discarding a [land] card in addition to paying its other costs"). -/
def selfGraveyardExtraCosts (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef) :
    Array CostSpec := Id.run do
  if o.zone != .graveyard p || o.owner != p || !isDiscardableCard o || face.isLand then
    return #[]
  let env : EvalEnv := { controller := p, sourceId := some o.id }
  let checkObj := if face == g.baseCard o then o else { o with printed := face }
  let kwFace :=
    if face == g.baseCard o then
      { face with keywords := (g.currentKeywords o).filter (· != Keyword.jumpStart) }
    else
      { face with keywords := face.keywords.filter (· != Keyword.jumpStart) }
  let allStatics := g.staticAbilities checkObj ++ (KeywordAbility.expandAll kwFace.keywords).staticAbilities
  let mut out : Array CostSpec := #[]
  for ab in allStatics do
    match ab with
    | .ruleModifying cond? rm =>
      if cond?.all (EvalExpr.evalCondition g env) then
        for r in rm.flatten do
          match r with
          | .play (.mayPlayFrom (who := who) (fromZone := .graveyard) (pred := pred)
              (extraCost? := some extraCs) (altCost? := none)
              (thisCardOnly := thisCardOnly) ..) =>
            if EvalExpr.matchesPlayerFilter g env who p &&
                (thisCardOnly || EvalExpr.evalObjectPred g env (.live o) pred) then
              if !out.contains extraCs then
                out := out.push extraCs
          | _ => pure ()
    | _ => pure ()
  return out

/-- Mandatory single-card discard additional cost predicate on `face` (if any), e.g.,
`"As an additional cost to cast this spell, discard a card"` (CR 118.8 / 601.2h). -/
def spellMandatoryDiscardPred? (g : Game) (o : GameObject) (face : CardDef) :
    Option (Option ObjectPred) :=
  (g.additionalCostsFor o face).findSome? fun ac =>
    if !ac.optional && !ac.repeatable then
      ac.cost.items.findSome? fun
        | .discard (.exact 1) .hand => some none
        | .discard (.exact 1) (.matching pred) => some (some pred)
        | _ => none
    else none

/-- True when `o` in `p`'s graveyard has Jump-start (CR 702.133a) and casting it as `face`
would result in an instant or sorcery spell. Does not check hand discard availability
(checked by `canCastWithJumpStart` / `legalGraveyardCastOptions`). -/
def hasJumpStartInGraveyardForFace (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef) :
    Bool :=
  if o.zone != .graveyard p || o.owner != p || !isDiscardableCard o || !face.isInstantOrSorcery then
    false
  else
    let gyObj := (g.findObject? o.id).getD o
    if g.hasJumpStart gyObj then true
    else if face != g.baseCard gyObj then
      KeywordAbility.hasJumpStart face.keywords && g.hasJumpStart { gyObj with printed := face }
    else
      (g.baseCard gyObj).splitFace.any fun sf =>
        KeywordAbility.hasJumpStart sf.keywords && g.hasJumpStart { gyObj with printed := sf.toCardDef }

/-- True when `p` can legally choose Jump-start (CR 702.133a) to cast `o` as `face` from their
graveyard: `o` has Jump-start in `p`'s graveyard, the resulting spell `face` is an instant or
sorcery spell, and `p` has enough discardable cards in hand to pay both Jump-start's additional
discard cost and any mandatory single-card discard additional cost on `face` (CR 601.2b,h). -/
def canCastWithJumpStart (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef) : Bool :=
  g.hasJumpStartInGraveyardForFace p o face &&
    match g.spellMandatoryDiscardPred? o face with
    | none => !(g.discardableHandIds p).isEmpty
    | some pred? =>
      (g.discardableHandIds p).size ≥ 2 && !(g.discardableHandIdsMatching p pred?).isEmpty

/-- True when `p` currently has enough legal discardable hand cards (excluding `prop.spellId`
and `removedIds`) to satisfy `prop.needsDiscardCard` and `prop.needsJumpStartDiscard`
simultaneously (CR 601.2h / 702.133a). -/
def proposalDiscardPayable (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (removedIds : Array ObjectId := #[]) : Bool :=
  let okTotal := (g.discardableHandIds p).filter fun id =>
    id != prop.spellId && !removedIds.contains id
  match prop.needsDiscardCard, prop.needsJumpStartDiscard with
  | false, false => true
  | false, true => !okTotal.isEmpty
  | true, false =>
    (g.discardableHandIdsMatching p prop.discardCardPred? (some prop.spellId)).any
      (!removedIds.contains ·)
  | true, true =>
    okTotal.size ≥ 2 &&
      (g.discardableHandIdsMatching p prop.discardCardPred? (some prop.spellId)).any
        (!removedIds.contains ·)

/-- Self-static graveyard play permissions with an alternative cost
(e.g. Raffine's Guidance: "You may cast this card from your graveyard by paying {2}{W}
rather than paying its mana cost"). -/
def selfGraveyardAltCosts (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef) :
    Array CostSpec := Id.run do
  if o.zone != .graveyard p || o.owner != p || !isDiscardableCard o || face.isLand then
    return #[]
  let env : EvalEnv := { controller := p, sourceId := some o.id }
  let checkObj := if face == g.baseCard o then o else { o with printed := face }
  let kwFace :=
    if face == g.baseCard o then { face with keywords := g.currentKeywords o }
    else face
  let allStatics := g.staticAbilities checkObj ++ (KeywordAbility.expandAll kwFace.keywords).staticAbilities
  let mut out : Array CostSpec := #[]
  for ab in allStatics do
    match ab with
    | .ruleModifying cond? rm =>
      if cond?.all (EvalExpr.evalCondition g env) then
        for r in rm.flatten do
          match r with
          | .play (.mayPlayFrom (who := who) (fromZone := .graveyard) (pred := pred)
              (extraCost? := none) (altCost? := some altCs)
              (thisCardOnly := thisCardOnly) ..) =>
            if EvalExpr.matchesPlayerFilter g env who p &&
                (thisCardOnly || EvalExpr.evalObjectPred g env (.live o) pred) then
              if !out.contains altCs then
                out := out.push altCs
          | _ => pure ()
    | _ => pure ()
  return out

/-- Active Miracle cost for card `o` in `p`'s hand (CR 702.94a), combining printed
`.miracle` keywords and battlefield hand-zone `.grantKeywords` statics (e.g. Molecule Man). -/
def miracleCostOf? (g : Game) (p : PlayerId) (o : GameObject) : Option CostSpec :=
  if o.zone != .hand p || !isDiscardableCard o || g.isLand o then none
  else
    let printed? := (g.currentKeywords o).findSome? fun
      | .miracle cs => some cs
      | _ => none
    printed?.orElse fun _ =>
      g.battlefieldAndEmblems.findSome? fun src =>
        let srcCtrl := (g.controllerOf src).getD src.owner
        if !g.stillInGame srcCtrl then none
        else
          let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
          (g.staticAbilities src).findSome? fun ab =>
            match ab with
            | .continuous cond? sc (.grantKeywords kws) =>
              if sc.zones.zones.contains .hand &&
                  cond?.all (EvalExpr.evalCondition g env) &&
                  (match sc.zones.owner with
                   | .any => true
                   | .matching pf => EvalExpr.matchesPlayerFilter g env pf o.owner
                   | .ofPlayer pe => (EvalExpr.evalPlayer g env pe).contains o.owner) &&
                  EvalExpr.evalObjectPred g env (.live o) sc.pred then
                kws.findSome? fun | .miracle cs => some cs | _ => none
              else none
            | .ruleModifying cond? rm =>
              if cond?.all (EvalExpr.evalCondition g env) then
                rm.flatten.findSome? fun
                  | .play (.grantMiracle who pred cs manaCostReducedBy?) =>
                    if EvalExpr.matchesPlayerFilter g env who p &&
                        EvalExpr.evalObjectPred g env (.live o) pred then
                      match manaCostReducedBy? with
                      | some red =>
                        let bc := g.baseCard o
                        if bc.manaCost.symbols.isEmpty then none
                        else some (CostSpec.ofMana (bc.manaCost.reduceGeneric red))
                      | none => some cs
                    else none
                  | _ => none
              else none
            | _ => none

/-- All active Warp costs for casting `o` (`face`) by `p` (CR 702.185a), combining
printed `Warp` keywords and battlefield `StaticPlayRule.grantWarp` abilities (e.g. Tannuk,
Steadfast Second) when `o` is in `p`'s hand. -/
def effectiveWarpCosts (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef) :
    Array CostSpec := Id.run do
  if face.isLand then return #[]
  let mut out : Array CostSpec := #[]
  let kwFace :=
    if face == g.baseCard o then { face with keywords := g.currentKeywords o }
    else face
  for kw in kwFace.keywords do
    if let .warp cs := kw then
      if !out.contains cs then
        out := out.push cs
  if o.zone == .hand p && o.owner == p && isDiscardableCard o then
    let checkObj := if face == g.baseCard o then o else { o with printed := face }
    for src in g.battlefieldAndEmblems do
      let srcCtrl := (g.controllerOf src).getD src.owner
      if g.stillInGame srcCtrl then
        let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
        for ab in g.staticAbilities src do
          match ab with
          | .ruleModifying cond? rm =>
            if cond?.all (EvalExpr.evalCondition g env) then
              for r in rm.flatten do
                match r with
                | .play (.grantWarp who pred cs) =>
                  if EvalExpr.matchesPlayerFilter g env who p &&
                      EvalExpr.evalObjectPred g env (.live checkObj) pred then
                    if !out.contains cs then
                      out := out.push cs
                | _ => pure ()
          | _ => pure ()
  return out

/-- Whether `o` (`face`) has a self-static permission to be cast from zone `zk` using its
warp ability (e.g. Timeline Culler's static ability: "You may cast this card from your
graveyard using its warp ability"). CR 702.185a grants warp casting from hand; this card
static supplies the graveyard zone permission, after which the CR 702.185a warp cost is
paid under CR 601.2b. -/
def hasSelfStaticPlayFromZoneAsWarp (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef)
    (zk : ZoneKind) : Bool :=
  o.owner == p && isDiscardableCard o && !o.status.faceDown && !face.isLand &&
    let checkObj := if face == g.baseCard o then o else { o with printed := face }
    let kwFace :=
      if face == g.baseCard o then { face with keywords := g.currentKeywords o }
      else face
    let allStatics := g.staticAbilities checkObj ++ (KeywordAbility.expandAll kwFace.keywords).staticAbilities
    let env : EvalEnv := { controller := p, sourceId := some o.id }
    allStatics.any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (EvalExpr.evalCondition g env) &&
          match r with
          | .play (.mayPlayFrom (who := who) (fromZone := z) (pred := pred)
              (thisCardOnly := thisCardOnly) (asWarp := true) ..) =>
            z == zk &&
              (thisCardOnly || pred == .sameAs .this || EvalExpr.evalObjectPred g env (.live checkObj) pred) &&
              EvalExpr.matchesPlayerFilter g env who p
          | _ => false

/-- All playable Warp costs for casting `o` (`face`) from `p`'s graveyard when permitted by
the card's own graveyard static ability (e.g. Timeline Culler), paying the CR 702.185a warp
alternative cost under CR 601.2b. -/
def playableGraveyardWarpCosts (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef) :
    Array CostSpec :=
  if o.zone != .graveyard p || o.owner != p || !isDiscardableCard o || face.isLand then #[]
  else if !g.hasSelfStaticPlayFromZoneAsWarp p o face .graveyard then #[]
  else (g.effectiveWarpCosts p o face).filter (fun cs => g.canPayLife p cs.payLife)

/-- All active Blitz costs for casting `o` (`face`) by `p` (CR 702.152a). -/
def effectiveBlitzCosts (g : Game) (_p : PlayerId) (o : GameObject) (face : CardDef) :
    Array CostSpec := Id.run do
  if face.isLand then return #[]
  let mut out : Array CostSpec := #[]
  let kwFace :=
    if face == g.baseCard o then { face with keywords := g.currentKeywords o }
    else face
  for kw in kwFace.keywords do
    if let .blitz cs := kw then
      if !out.contains cs then
        out := out.push cs
  return out

/-- Whether `o` (`face`) has a self-static permission to be cast from zone `zk` using its
blitz ability (e.g. Sabin, Master Monk: "You may cast this card from your graveyard using
its blitz ability", CR 702.152a). -/
def hasSelfStaticPlayFromZoneAsBlitz (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef)
    (zk : ZoneKind) : Bool :=
  o.owner == p && isDiscardableCard o && !o.status.faceDown && !face.isLand &&
    let checkObj := if face == g.baseCard o then o else { o with printed := face }
    let kwFace :=
      if face == g.baseCard o then { face with keywords := g.currentKeywords o }
      else face
    let allStatics := g.staticAbilities checkObj ++ (KeywordAbility.expandAll kwFace.keywords).staticAbilities
    let env : EvalEnv := { controller := p, sourceId := some o.id }
    allStatics.any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (EvalExpr.evalCondition g env) &&
          match r with
          | .play (.mayPlayFrom (who := who) (fromZone := z) (pred := pred)
              (thisCardOnly := thisCardOnly) (asBlitz := true) ..) =>
            z == zk &&
              (thisCardOnly || pred == .sameAs .this || EvalExpr.evalObjectPred g env (.live checkObj) pred) &&
              EvalExpr.matchesPlayerFilter g env who p
          | _ => false

/-- All playable Blitz costs for casting `o` (`face`) from `p`'s graveyard when permitted by
the card's own graveyard static ability (e.g. Sabin, Master Monk, CR 702.152a / 601.2b). -/
def playableGraveyardBlitzCosts (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef) :
    Array CostSpec :=
  if o.zone != .graveyard p || o.owner != p || !isDiscardableCard o || face.isLand then #[]
  else if !g.hasSelfStaticPlayFromZoneAsBlitz p o face .graveyard then #[]
  else (g.effectiveBlitzCosts p o face).filter (fun cs => g.canPayLife p cs.payLife)

/-- All active Bestow costs for casting `o` (`face`) by `p` (CR 702.103a). -/
def effectiveBestowCosts (g : Game) (_p : PlayerId) (o : GameObject) (face : CardDef) :
    Array CostSpec := Id.run do
  if face.isLand then return #[]
  let mut out : Array CostSpec := #[]
  let kwFace :=
    if face == g.baseCard o then { face with keywords := g.currentKeywords o }
    else face
  for kw in kwFace.keywords do
    if let .bestow cs := kw then
      if !out.contains cs then
        out := out.push cs
  return out

/-- Whether `o` (`face`) has a self-static permission to be cast from zone `zk` using its
bestow ability (e.g. Detective's Phoenix: "You may cast this card from your graveyard using
its bestow ability", CR 702.103a). -/
def hasSelfStaticPlayFromZoneAsBestow (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef)
    (zk : ZoneKind) : Bool :=
  o.owner == p && isDiscardableCard o && !o.status.faceDown && !face.isLand &&
    let checkObj := if face == g.baseCard o then o else { o with printed := face }
    let kwFace :=
      if face == g.baseCard o then { face with keywords := g.currentKeywords o }
      else face
    let allStatics := g.staticAbilities checkObj ++ (KeywordAbility.expandAll kwFace.keywords).staticAbilities
    let env : EvalEnv := { controller := p, sourceId := some o.id }
    allStatics.any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (EvalExpr.evalCondition g env) &&
          match r with
          | .play (.mayPlayFrom (who := who) (fromZone := z) (pred := pred)
              (thisCardOnly := thisCardOnly) (asBestow := true) ..) =>
            z == zk &&
              (thisCardOnly || pred == .sameAs .this || EvalExpr.evalObjectPred g env (.live checkObj) pred) &&
              EvalExpr.matchesPlayerFilter g env who p
          | _ => false

/-- All playable Bestow costs for casting `o` (`face`) from `p`'s graveyard when permitted by
the card's own graveyard static ability (e.g. Detective's Phoenix, CR 702.103a / 601.2b). -/
def playableGraveyardBestowCosts (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef) :
    Array CostSpec :=
  if o.zone != .graveyard p || o.owner != p || !isDiscardableCard o || face.isLand then #[]
  else if !g.hasSelfStaticPlayFromZoneAsBestow p o face .graveyard then #[]
  else (g.effectiveBestowCosts p o face).filter (fun cs => g.canPayLife p cs.payLife)

/-- Characteristics of a face-down Morph or Disguise spell on the stack (CR 202.3b / 702.37a /
702.168a / 708.2a): nameless, colorless 2/2 creature with no mana cost (mana value 0), plus
`ward {2}` when cast via Disguise. Use `morphSpellFace` only for the `{3}` alternative cost. -/
def morphCharacteristicFace (isDisguise : Bool := false) : CardDef :=
  { name := ""
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    keywords := if isDisguise then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[] }

/-- Probe `GameObject` representing `orig` evaluated as a face-down Morph/Disguise spell
(CR 202.3b / 601.3 / 708.2a) against origin-zone play-permission filters. -/
def morphFaceDownProbe (g : Game) (orig : GameObject) : GameObject :=
  let kwFace := { g.playBaseCard orig with keywords := g.currentKeywords (unmaskExiledForPlay orig) }
  { orig with
    id := noSourceSentinelId
    printed := morphCharacteristicFace kwFace.disguiseCost?.isSome
    status := { orig.status with faceDown := false }
    adventurerCard := none }

def mayPlayFromGraveyard (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  let bc := g.baseCard o
  let kwFace := { bc with keywords := g.currentKeywords o }
  let hasPlayableFb :=
    kwFace.flashbackCosts.any (fun cs => !cs.items.isEmpty) ||
      !(g.staticGrantedFlashbackCosts p o bc).isEmpty ||
      bc.adventure.any (fun adv => !(g.staticGrantedFlashbackCosts p o adv.toCardDef).isEmpty) ||
      bc.omenFace.any (fun om => !(g.staticGrantedFlashbackCosts p o om.toCardDef).isEmpty) ||
      !(g.grantedFlashbackCosts o bc).isEmpty ||
        bc.adventure.any (fun adv => !(g.grantedFlashbackCosts o adv.toCardDef).isEmpty) ||
        bc.omenFace.any (fun om => !(g.grantedFlashbackCosts o om.toCardDef).isEmpty)
  let hasPlayableHarmonize :=
    kwFace.harmonizeCosts.any (fun cs => !cs.items.isEmpty) ||
      (g.harmonizeUntilEot o &&
        (!bc.manaCost.symbols.isEmpty ||
          bc.adventure.any (fun adv => !adv.manaCost.symbols.isEmpty)))
  let hasPlayableEsc :=
    !(g.playableEscapeCosts p o bc).isEmpty ||
      bc.adventure.any (fun adv => !(g.playableEscapeCosts p o adv.toCardDef).isEmpty)
  let hasPlayableMayhem :=
    !(g.playableMayhemCosts p o bc).isEmpty ||
      bc.otherFace.any (fun back => !back.isLand && !(g.playableMayhemCosts p o back).isEmpty) ||
      bc.adventure.any (fun adv => !(g.playableMayhemCosts p o adv.toCardDef).isEmpty) ||
      g.mayPlayLandWithMayhem p o
  let hasSelfGyExtra :=
    !(g.selfGraveyardExtraCosts p o bc).isEmpty
  let hasSelfGyAlt :=
    !(g.selfGraveyardAltCosts p o bc).isEmpty
  let hasPlayableGyWarp :=
    !(g.playableGraveyardWarpCosts p o bc).isEmpty
  let hasPlayableGyBlitz :=
    !(g.playableGraveyardBlitzCosts p o bc).isEmpty
  let hasPlayableGyBestow :=
    !(g.playableGraveyardBestowCosts p o bc).isEmpty
  let hasPlayableDisturb :=
    bc.otherFace.any (!·.isLand) &&
      kwFace.disturbCosts.any (fun cs => !cs.items.isEmpty)
  let hasPlayableJumpStart :=
    g.canCastWithJumpStart p o bc ||
      bc.rightSplitCardDef?.any (g.canCastWithJumpStart p o) ||
      bc.adventure.any (fun adv => g.canCastWithJumpStart p o adv.toCardDef) ||
      bc.omenFace.any (fun om => g.canCastWithJumpStart p o om.toCardDef) ||
      bc.otherFace.any (fun back =>
        !back.isLand && !back.manaCost.symbols.isEmpty && g.canCastWithJumpStart p o back)
  let hasExplicitGyPerm :=
    (match o.zone with | .graveyard _ => true | _ => false) &&
      isDiscardableCard o && !((g.playPermissionsFor p o).filter (·.fromGraveyard)).isEmpty
  let hasAnyGyStaticPerm :=
    (match o.zone with | .graveyard _ => true | _ => false) && isDiscardableCard o &&
      (g.controlsStaticPlayFromZone p o .graveyard ||
        (kwFace.morphCost?.isSome &&
          g.controlsStaticPlayFromZone p (g.morphFaceDownProbe o) .graveyard))
  hasExplicitGyPerm || hasAnyGyStaticPerm ||
    (o.zone == .graveyard p && o.owner == p && isDiscardableCard o &&
    (hasPlayableFb ||
      hasPlayableHarmonize ||
      hasPlayableEsc ||
      hasPlayableMayhem ||
      hasSelfGyExtra ||
      hasSelfGyAlt ||
      hasPlayableGyWarp ||
      hasPlayableGyBlitz ||
      hasPlayableGyBestow ||
      hasPlayableDisturb ||
      hasPlayableJumpStart ||
      (g.effectiveBeamMeUpCost? p o).isSome ||
      (g.controlsStaticPlayFromZoneAsSneak p o .graveyard && !(g.effectiveSneakCosts p o kwFace).isEmpty) ||
      (g.isLand o && g.controlsPlayLandsFromGraveyard p) ||
      g.hasSelfStaticPlayFromZone p o bc .graveyard ||
      bc.rightSplitCardDef?.any (fun rf => g.hasSelfStaticPlayFromZone p o rf .graveyard) ||
      g.controlsStaticPlayFromZone p o .graveyard ||
      (kwFace.morphCost?.isSome &&
        let fdProbe := g.morphFaceDownProbe o
        g.controlsStaticPlayFromZone p fdProbe .graveyard ||
          (g.staticPlayFromZoneExtraCost? p fdProbe .graveyard).isSome) ||
      (g.staticPlayFromZoneExtraCost? p o .graveyard).isSome ||
      (g.graveyardStaticPayLifePermissionsFor p o).any (fun pm => !g.isLand o || pm.landsAllowed)))

/-- If `p` controls a permanent with a static `.mayPlayFrom (reflexiveCreateFood := true)`
permission matching `o` from zone `zk` (The Fourth Doctor), return that source permanent. -/
def staticPlayReflexiveFoodSource? (g : Game) (p : PlayerId) (o : GameObject)
    (zk : ZoneKind) : Option GameObject :=
  g.battlefieldAndEmblems.find? fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    srcCtrl == p &&
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      (g.staticAbilities src).any fun ab =>
        ab.anyRule fun cond? r =>
          cond?.all (EvalExpr.evalCondition g env) &&
            match r with
            | .play (.mayPlayFrom (who := who) (fromZone := z) (pred := pred)
                (landsAllowed := landsAllowed) (reflexiveCreateFood := true) ..) =>
              z == zk &&
                (!g.isLand o || landsAllowed) &&
                EvalExpr.matchesPlayerFilter g env who p &&
                EvalExpr.evalObjectPred g env (.live o) pred
            | _ => false

/-- True when `p` controls a permanent with a static `.mayPlayFrom (exileIfWouldLeaveBattlefield := true)`
permission matching `o` from zone `zk` (The Eighth Doctor). -/
def staticPlayExileOnLeave? (g : Game) (p : PlayerId) (o : GameObject)
    (zk : ZoneKind) : Bool :=
  g.battlefieldAndEmblems.any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    srcCtrl == p &&
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      (g.staticAbilities src).any fun ab =>
        ab.anyRule fun cond? r =>
          cond?.all (EvalExpr.evalCondition g env) &&
            match r with
            | .play (.mayPlayFrom (who := who) (fromZone := z) (pred := pred)
                (landsAllowed := landsAllowed) (exileIfWouldLeaveBattlefield := true) ..) =>
              z == zk &&
                (!g.isLand o || landsAllowed) &&
                EvalExpr.matchesPlayerFilter g env who p &&
                EvalExpr.evalObjectPred g env (.live o) pred
            | _ => false

/-- True when `p` controls a permanent or active effect that lets them look at the library top. -/
def controlsLookAtTop (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any (fun (_, eff) =>
    match eff with
    | .playerRule q .lookAtTopOfLibrary d => q == p && g.durationActive d
    | _ => false) ||
  g.anyControlledPlayRule p fun _ env pr =>
    match pr with
    | .lookAtTopOfLibrary who => EvalExpr.matchesPlayerFilter g env who p
    | _ => false

/-- True when `p` may look at the top card of their library right now.
Elven Chorus does not reveal a new top while a spell from that top is
still being cast. -/
def canLookAtLibraryTop (g : Game) (p : PlayerId) : Bool :=
  g.controlsLookAtTop p && !g.castingFromTop

/-- True when `p` controls a permanent allowing them to look at face-down
permanents their opponents control (CR 708.5, e.g. Found Footage). -/
def controlsLookAtOpponentsFaceDown (g : Game) (p : PlayerId) : Bool :=
  g.anyControlledPlayRule p fun _ env pr =>
    match pr with
    | .lookAtOpponentsFaceDown who => EvalExpr.matchesPlayerFilter g env who p
    | _ => false

/-- True when `p` controls a permanent that lets them cast creatures from
the top of their library. Does not grant flash or change timing. -/
def controlsCastCreaturesFromTop (g : Game) (p : PlayerId) : Bool :=
  g.anyControlledPlayRule p fun _ env pr =>
    match pr with
    | .mayPlayFrom (who := who) (fromZone := .library) (pred := .hasType .creature)
        (landsAllowed := false) (linkedExile := false) .. =>
      EvalExpr.matchesPlayerFilter g env who p
    | _ => false

/-- True when `o` is the top card of `p`'s library and they may cast it as
a creature spell from there. Timing is still checked by `canCast`. -/
def controlsPlayLandsFromTop (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any (fun (_, eff) =>
    match eff with
    | .playerRule q (.mayPlayFromTopLibrary true _) d => q == p && g.durationActive d
    | _ => false) ||
  g.anyControlledPlayRule p fun _ env pr =>
    match pr with
    | .mayPlayFrom (who := who) (fromZone := .library) (pred := pred)
        (landsAllowed := true) (linkedExile := false) .. =>
      (pred == .hasType .land || pred == .anyObject ||
          (match pred with | .any ps => ps.contains (.hasType .land) | _ => false)) &&
        EvalExpr.matchesPlayerFilter g env who p
    | _ => false

def mayPlayFromLibraryTop (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  o.zone == .library p &&
    (g.findPlayer? p).bind (·.library.back?) == some o.id &&
    (((g.isCreature o || ({ g.baseCard o with keywords := g.currentKeywords o }).morphCost?.isSome) &&
        g.controlsCastCreaturesFromTop p) ||
      (g.isLand o && g.controlsPlayLandsFromTop p) ||
      (g.libraryTopPlayPermissionsFor p o).any (fun pm => !g.isLand o || pm.landsAllowed) ||
      g.controlsStaticPlayFromZone p o .library ||
      (({ g.baseCard o with keywords := g.currentKeywords o }).morphCost?.isSome &&
        g.controlsStaticPlayFromZone p (g.morphFaceDownProbe o) .library))

/-- Whether `p` may play `o` as a land from exile under a non-cast-only permission (CR 305.9). -/
def mayPlayLandFromExile (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  o.zone == .exile &&
    ((g.playPermissionsFor p o).any (fun perm =>
      perm.player == p &&
        (perm.landsAllowed || perm.fromAdventure) &&
        (!perm.withoutManaCost || perm.allowLandsWithoutManaCost) &&
        !perm.payLifeEqualManaValue &&
        !perm.waterbendManaValue &&
        perm.altCost?.isNone &&
        perm.prepareSource.isNone &&
        g.playPermMatchesFace o perm none &&
        match perm.requireSubtype with
        | none => true
        | some t => g.controlsAnySubtype p #[t]) ||
      (g.exiledBySourcePlayPermission? p o).any fun perm =>
        perm.player == p &&
          perm.landsAllowed &&
          !perm.withoutManaCost &&
          perm.altCost?.isNone &&
          perm.extraCost?.isNone)

/-- Whether `p` may play `o` as a land from a graveyard (CR 305.9). Excludes flashback. -/
def mayPlayLandFromGraveyard (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  isDiscardableCard o && g.isLand o &&
    (((match o.zone with | .graveyard _ => true | _ => false) &&
        ((g.playPermissionsFor p o).any (fun perm =>
          perm.fromGraveyard && perm.player == p && perm.landsAllowed &&
            !perm.withoutManaCost && !perm.payLifeEqualManaValue &&
            !perm.waterbendManaValue && perm.altCost?.isNone && perm.prepareSource.isNone) ||
          g.controlsStaticPlayFromZone p o .graveyard)) ||
      (o.zone == .graveyard p && o.owner == p &&
        (g.controlsPlayLandsFromGraveyard p ||
          g.mayPlayLandWithMayhem p o ||
          g.hasSelfStaticPlayFromZone p o (g.baseCard o) .graveyard (landsOnly := true) ||
          (g.graveyardStaticPayLifePermissionsFor p o).any (·.landsAllowed))))

/-- Whether `p` may play `o` as a land from the top of their library (CR 305.9).
Excludes cast-only creature permissions such as Elven Chorus. -/
def mayPlayLandFromLibraryTop (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  o.zone == .library p &&
    (g.findPlayer? p).bind (·.library.back?) == some o.id &&
    g.isLand o &&
    (g.controlsPlayLandsFromTop p || g.controlsStaticPlayFromZone p o .library)

/-- Whether `p` may play or cast `o` from another player's hand (e.g. Sen Triplets, CR 601.3 / 305.1). -/
def mayPlayFromOtherHand (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  match o.zone with
  | .hand owner =>
    owner != p && isDiscardableCard o &&
      g.mayPlayFromHandOfThisTurn p owner (g.isLand o)
  | _ => false

/-- Whether `p` may play `o` as a land from another player's hand (e.g. Sen Triplets, CR 305.1). -/
def mayPlayLandFromOtherHand (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  match o.zone with
  | .hand owner =>
    owner != p && isDiscardableCard o && g.isLand o &&
      g.mayPlayFromHandOfThisTurn p owner true
  | _ => false

/-- Whether `p` may play `o` as a land from its current zone (CR 305.9 / 716.3d),
excluding cast-only permissions (Elven Chorus creature-only library top, flashback,
`mayCastExiledBySource`, and exile permissions that only allow casting such as
`withoutManaCost`, `payLifeEqualManaValue`, or `prepareSource`; `fromAdventure`
exile permissions allow playing Adventure lands under CR 716.3d). -/
def mayPlayLand (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  let isLandCard := if isFaceDownExiled o then (g.unmaskedCopiableValues o).isLand else g.isLand o
  isDiscardableCard o && isLandCard && !g.cantPlayLandCardFromZone p o &&
    ((g.findPlayer? p).any (·.hand.contains o.id) || g.mayPlayLandFromExile p o ||
      g.mayPlayLandFromGraveyard p o || g.mayPlayLandFromLibraryTop p o ||
      g.mayPlayLandFromOtherHand p o)

/-- Whether `p` may cast their commander `o` from the command zone (CR 903.8). -/
def mayPlayFromCommand (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  o.zone == .command && o.isCommander && o.owner == p && !g.isLand o

def mayPlay (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  isCastableObject o &&
    ((g.findPlayer? p).any (·.hand.contains o.id) || g.mayPlayFromExile p o || g.mayCastExiledBySource p o ||
      g.mayPlayFromGraveyard p o || g.mayPlayFromLibraryTop p o ||
      g.mayPlayFromOtherHand p o || g.mayPlayFromCommand p o)

def playZoneError (g : Game) (p : PlayerId) (o : GameObject) : String :=
  if o.zone == .exile && !g.mayPlayFromExile p o && !g.mayCastExiledBySource p o then
    "You may not play that card from exile"
  else if o.zone == .graveyard p && !g.mayPlayFromGraveyard p o then
    "You may not play that card from your graveyard"
  else if o.zone == .library p && !g.mayPlayFromLibraryTop p o then
    "You may not play that card from the top of your library"
  else
    "That card is not in your hand"

def playLandZoneError (g : Game) (p : PlayerId) (o : GameObject) : String :=
  if g.cantPlayLandCardFromZone p o then
    "You can't play cards from that zone (CR 101.2)"
  else if o.zone == .exile && !g.mayPlayLandFromExile p o then
    "You may not play that card from exile"
  else if o.zone == .graveyard p && !g.mayPlayLandFromGraveyard p o then
    "You may not play that card from your graveyard"
  else if o.zone == .library p && !g.mayPlayLandFromLibraryTop p o then
    "You may not play that card from the top of your library"
  else
    "That card is not in your hand"

/-- Enrich `spend` with active CR 609.4b any-color mana-spending effects for `p`
(Chromatic Orrery for any mana, Quicksilver Elemental for `{U}` on its activated
abilities). Leaves `ManaCost` symbols untouched so `{C}` (CR 107.4c), `{A/B}` /
`{2/C}` (CR 107.4e), and `{C/P}` pay-2-life alternatives (CR 107.4f) are preserved. -/
def withSpendAsAnyColor (g : Game) (p : PlayerId) (spend : ManaSpend := {})
    (forSource? : Option ObjectId := none) : ManaSpend :=
  let hasSpendEff := g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q (.spendManaAsAnyColor ..) _ => q == p
    | _ => false
  let (anyColor, anyType, wild) : Bool × Bool × ColorSet :=
    if !hasSpendEff && (g.boardStaticsCandidates staticHasSpendManaAsAnyColor).isEmpty then
      (spend.spendAsAnyColor, spend.spendAsAnyType, spend.spendColorAsAny)
    else if g.playerCanSpendManaAsAnyType p forSource? then
      (true, true, spend.spendColorAsAny)
    else if g.playerCanSpendManaAsAnyColor p none forSource? then
      (true, spend.spendAsAnyType, spend.spendColorAsAny)
    else
      let w := Color.all.foldl (fun acc c =>
        if g.playerCanSpendManaAsAnyColor p (some c) forSource? then
          acc.union (ColorSet.singleton c)
        else acc) spend.spendColorAsAny
      (spend.spendAsAnyColor, spend.spendAsAnyType, w)
  { spend with spendAsAnyColor := anyColor, spendAsAnyType := anyType, spendColorAsAny := wild }

end Game
end Mtg.Engine
