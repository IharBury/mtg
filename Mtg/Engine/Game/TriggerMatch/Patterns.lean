import Mtg.Engine.Game.TriggerMatch.Tasks
import Mtg.Engine.Game.SpellTargets

/-!
# Pattern-Driven Trigger Matchers (`Game.TriggerMatch.Patterns`)

`BatchEventMask`, `TriggerMatchPayload`, `extraTriggerCopies`,
`triggerConditionHolds`, and per-family `matchAtomicPattern` evaluators
(zone/resource, permanent-state, combat, damage/life, cast/target, step/misc),
compiling in parallel with `TriggerMatch.Replay`.
-/

namespace Mtg.Engine
namespace Game

/-- Extra times a trigger of `source` fires from Bifur / Chief / Wizard's Staff /
Dr. Beverly Crusher statics (CR 603.2d). Each such ability adds its extra count; they stack. -/
def extraTriggerCopies (g : Game) (controller : PlayerId) (source : GameObject)
    (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (matchedDamagePackets : Array DamagePacket := #[]) : Nat :=
  let srcIsEmblem := source.zone == .command && (g.baseCard source).types.isEmpty
  let srcIsSpell := source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone
  if !source.isOnBattlefield && !srcIsEmblem && !srcIsSpell then 0
  else
  let story :=
    (g.findPlayer? controller).any (·.enduringStory) ||
      (g.controlsStoried controller && g.storiedPermanentCount controller >= 3)
  (g.permanentsOf controller).foldl (fun acc o =>
    (g.staticAbilities o).foldl (fun acc ab =>
      match ab with
      | .ruleModifying cond? rule =>
        let condOk :=
          match cond? with
          | none => true
          | some c =>
            if c == StaticAbility.condEnduringStory then story
            else g.evalStaticCondFull o controller c
        if condOk then
          rule.flatten.foldl (fun a r =>
            match r with
            | .trigger (.extraTrigger sc extra evPat? includeEmblemsOwnedByYou includeControlledSpellsPred?) =>
              let evOk :=
                match evPat?, causeEv? with
                | none, _ => true
                | some _, none => false
                | some pat, some ev =>
                  match pat, ev.change with
                  | .gainedLife minAmt, .rules (.life (.gained _ amt)) => amt ≥ minAmt
                  | .lostLife minAmt, .rules (.life (.lost _ amt _ _)) => amt ≥ minAmt
                  | .permanentEntered pred _, .rules (.zone (.moved _ after fromZ .battlefield ..)) =>
                    fromZ != .battlefield && !after.phasedOut &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject after) pred
                  | .permanentEntered pred _, .rules (.zone (.created obj _)) =>
                    obj.zone == .battlefield && !obj.phasedOut &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject obj) pred
                  | .permanentDied pred _, .rules (.zone (.moved before _ .battlefield (.graveyard _) ..)) =>
                    let patOk :=
                      match matchedPat? with
                      | none | some (.zoneChange ..) => true
                      | _ => false
                    patOk && !before.phasedOut &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
                  | .permanentLeftBattlefield pred, .rules (.zone (.moved before _ .battlefield toZ ..)) =>
                    toZ != .battlefield && !before.phasedOut &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
                  | .permanentEnteredOrLeft pred, .rules (.zone (.moved _ after fromZ .battlefield ..)) =>
                    let patOk :=
                      match matchedPat? with
                      | none | some (.zoneChange ..) | some .entersViaEscapeReplacement => true
                      | _ => false
                    patOk && fromZ != .battlefield && !after.phasedOut &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject after) pred
                  | .permanentEnteredOrLeft pred, .rules (.zone (.created obj _)) =>
                    let patOk :=
                      match matchedPat? with
                      | none | some (.zoneChange ..) => true
                      | _ => false
                    patOk && obj.zone == .battlefield && !obj.phasedOut &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject obj) pred
                  | .permanentEnteredOrLeft pred, .rules (.zone (.moved before _ .battlefield toZ ..)) =>
                    let patOk :=
                      match matchedPat? with
                      | none | some (.zoneChange ..) => true
                      | _ => false
                    patOk && toZ != .battlefield && !before.phasedOut &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
                  | .permanentReturnedToHand pred intoMatchingHand, .rules (.zone (.moved before _ .battlefield (.hand handOwner) ..)) =>
                    !before.phasedOut &&
                      (!intoMatchingHand || handOwner == controller) &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
                  | .castSpell pred, .rules (.cast (.spellCast eo _ _)) =>
                    g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred
                  | .castOrCopySpell pred, .rules (.cast (.spellCast eo casterP _)) =>
                    casterP == controller && g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred
                  | .castOrCopySpell pred, .rules (.stackObject (.copied _ copy copier)) =>
                    copier == controller && g.evalStaticPredFull o controller (lkiEventObjectAsGameObject copy) pred
                  | .drewCard _, .rules (.zone (.moved _ _ (.library _) (.hand _) (.draw _) ..)) => true
                  | .discardedCard pred, .rules (.zone (.moved before _ (.hand _) _ .discard ..)) =>
                    g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
                  | .milledCard _, .rules (.zone (.moved _ _ (.library _) _ .mill ..)) => true
                  | .proliferated, .rules (.player (.proliferated ..)) => true
                  | .facedDilemma _, .rules (.player (.facedDilemma _)) => true
                  | .attackedWith pred _, .rules (.combat (.attackersDeclared _ decls)) =>
                    decls.any (fun (eo, _) => g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred)
                  | .dealtDamage combatOnly noncombatOnly minAmt srcPred? toPlayerOnly, .rules (.damage (.dealt pkts)) =>
                    let patOk :=
                      match matchedPat? with
                      | none | some (.damageDealt ..) => true
                      | _ => false
                    let effPkts := if !matchedDamagePackets.isEmpty then matchedDamagePackets else pkts
                    patOk && effPkts.any fun pkt =>
                      pkt.amount ≥ minAmt && (!combatOnly || pkt.combat) && (!noncombatOnly || !pkt.combat) &&
                        (!toPlayerOnly || match pkt.recipient with | .player _ => true | _ => false) &&
                        srcPred?.all (fun sp => g.evalStaticPredFull o controller (lkiEventObjectAsGameObject pkt.source) sp)
                  | .permanentDealtDamage pred, .rules (.damage (.dealt pkts)) =>
                    let patOk :=
                      match matchedPat? with
                      | none | some (.damageDealt ..) => true
                      | _ => false
                    let effPkts := if !matchedDamagePackets.isEmpty then matchedDamagePackets else pkts
                    patOk && effPkts.any fun pkt =>
                      pkt.amount > 0 &&
                        match pkt.recipient with
                        | .permanent eo => g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred
                        | _ => false
                  | .turnedFaceUp pred, .rules (.permanent (.turnedFaceUp eo _)) =>
                    let patOk :=
                      match matchedPat? with
                      | none | some (.turnedFaceUp ..) => true
                      | _ => false
                    patOk && !eo.phasedOut &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred
                  | _, _ => false
              let scopeOk :=
                if srcIsEmblem then includeEmblemsOwnedByYou && source.owner == controller
                else if srcIsSpell then
                  includeControlledSpellsPred?.any fun spPred =>
                    g.controlledBy source controller && g.evalStaticPredFull o controller source spPred
                else g.matchesStaticScopeFull o controller source sc
              if evOk && scopeOk then a + extra else a
            | _ => a) acc
        else acc
      | _ => acc) acc) 0
  + g.activeEffects.foldl (fun acc (_, eff) =>
      match eff with
      | .gameRule (.extraTrigger oid extra) d =>
        if oid == source.id && g.durationActive d then acc + extra else acc
      | _ => acc) 0

/-- Append waiting-trigger snapshots, skipping any controller who has already
lost or left the game (CR 800.4d). -/
def enqueueWaitingTriggers (g : Game) (wts : Array WaitingTrigger) : Game :=
  let wts := wts.filter (fun wt => g.stillInGame wt.controller)
  if wts.isEmpty then g
  else
    let e := GameEvent.engine g.turnNumber (.enqueueWaitingTriggers wts)
    (g.pushEvent e).applyEngineChange (.enqueueWaitingTriggers wts)

/-- Karn, Argent Defender / Elesh Norn, Mother of Machines: matching permanent(s)
entering don't cause abilities (optionally restricted to permanents matching `trigSc?`)
to trigger (CR 603.2 / 101.2; rulings 891–893, 15316–15318, 15395). -/
def eventSuppressedByKarn (g : Game) (e : GameEvent) (trigSrc? : Option GameObject := none) : Bool :=
  let enteringObj? : Option EventObject :=
    match e.change with
    | .rules (.zone (.moved _ after fromZone .battlefield ..)) =>
      if fromZone != .battlefield && !after.phasedOut then some after else none
    | .rules (.zone (.created obj _)) =>
      if obj.zone == .battlefield && !obj.phasedOut then some obj else none
    | _ => none
  match enteringObj? with
  | none => false
  | some eo =>
    let eoObj := damageSourceObjectFromLki eo
    (g.boardStaticsCandidates staticHasSuppressEnteringTriggers).any fun src =>
      src.isOnBattlefield &&
        let srcCtrl := g.controllerOf src |>.getD src.owner
        (g.staticAbilities src).any fun ab =>
        ab.anyRule fun cond? r =>
          cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            match r with
            | .trigger (.suppressEnteringTriggers sc trigSc?) =>
              g.evalStaticPredFull src srcCtrl eoObj sc.pred &&
                trigSc?.all (fun ts => trigSrc?.any (fun tsrc => g.evalStaticPredFull src srcCtrl tsrc ts.pred))
            | _ => false

/-- True when any CR 603.4 intervening `"if"` clause (and optional-once-per-turn
guard) holds for `ab` given `controller`, `source`, and `cause`. -/
def triggerConditionHolds (g : Game) (controller : PlayerId) (ab : TriggeredAbility)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) : Bool :=
  let optOnceOk :=
    !ab.optionalOnceEachTurn ||
      match source with
      | some s => !g.optionalOnceUsedThisTurn s.id
      | none => true
  let whenOk :=
    ab.pattern.outerWhenConds.all
      (g.evalTriggerCondWithTargeting controller source cause ·
        (some Game.spellCouldTargetPerm) (causeController := causeController))
  optOnceOk && whenOk &&
    ab.interveningIf?.all
      (g.evalTriggerCondWithTargeting controller source cause ·
        (some Game.spellCouldTargetPerm) (causeController := causeController))

/-- Cheap event-family bitmask over a committed `batch` so `matchTriggers` skips
non-matching `TriggerPattern`s in O(1) without running predicate evaluators. -/
structure BatchEventMask where
  hasZoneEnter : Bool := false
  hasZoneLeave : Bool := false
  hasZoneMove : Bool := false
  hasCreate : Bool := false
  hasSacrifice : Bool := false
  hasDraw : Bool := false
  hasDiscard : Bool := false
  hasCountered : Bool := false
  hasTap : Bool := false
  hasUntap : Bool := false
  hasTransform : Bool := false
  hasExert : Bool := false
  hasConnive : Bool := false
  hasExplore : Bool := false
  hasExiledWhileActivating : Bool := false
  hasEvolve : Bool := false
  hasTrain : Bool := false
  hasMentor : Bool := false
  hasExploit : Bool := false
  hasPhaseOut : Bool := false
  hasPhaseIn : Bool := false
  hasAttach : Bool := false
  hasUnattach : Bool := false
  hasPlotted : Bool := false
  hasDesignation : Bool := false
  hasCounters : Bool := false
  hasControlLost : Bool := false
  hasAttack : Bool := false
  hasRemainedUnblocked : Bool := false
  hasBlock : Bool := false
  hasBecameBlocked : Bool := false
  hasAddedBlockers : Bool := false
  hasDamage : Bool := false
  hasLifeGain : Bool := false
  hasLifeLoss : Bool := false
  hasCast : Bool := false
  hasCopySpell : Bool := false
  hasPlayLand : Bool := false
  hasActivate : Bool := false
  hasTarget : Bool := false
  hasPlayerAction : Bool := false
  hasPlayerLost : Bool := false
  hasStep : Bool := false
  hasStackResolve : Bool := false
  hasTriggered : Bool := false
  hasTurnedFaceUp : Bool := false
  hasDoorChange : Bool := false
  hasManaSpent : Bool := false
  hasMutate : Bool := false
  hasDieRoll : Bool := false
  hasDamagePrevented : Bool := false

@[noinline] def BatchEventMask.addZoneChange (m : BatchEventMask) :
    ZoneEvent → BatchEventMask
  | .created obj _ =>
    if obj.zone == .battlefield && !obj.phasedOut then
      { m with hasZoneEnter := true, hasCreate := true, hasZoneMove := true,
               hasAttach := m.hasAttach || obj.attachedTo.isSome }
    else m
  | .moved before after fromZ toZ verb _ _ _ _ =>
    let isEnter := fromZ != .battlefield && toZ == .battlefield
    let isAttach := isEnter && !after.phasedOut && after.attachedTo.isSome
    let isLeave := fromZ == .battlefield && toZ != .battlefield && !before.phasedOut
    let isSac := isLeave && verb == .sacrifice
    let isDraw := match fromZ, toZ, verb with | .library _, .hand _, .draw _ _ => true | _, _, _ => false
    let isDisc := match fromZ, verb with | .hand p, .discard => toZ != .hand p | _, _ => false
    let isCtr := fromZ == .stack && verb == .counter
    let isPlayLand := isEnter && verb == .playLand
    { m with
      hasZoneMove := true
      hasZoneEnter := m.hasZoneEnter || isEnter
      hasZoneLeave := m.hasZoneLeave || isLeave
      hasAttach := m.hasAttach || isAttach
      hasSacrifice := m.hasSacrifice || isSac
      hasDraw := m.hasDraw || isDraw
      hasDiscard := m.hasDiscard || isDisc
      hasCountered := m.hasCountered || isCtr
      hasPlayLand := m.hasPlayLand || isPlayLand }
  | .ceasedToExist snap =>
    if snap.zone == .battlefield && !snap.phasedOut then
      { m with hasZoneLeave := true, hasZoneMove := true }
    else m

@[noinline] def BatchEventMask.addPermanentChange (m : BatchEventMask) :
    PermanentEvent → BatchEventMask
  | .tapped _ _ _ => { m with hasTap := true }
  | .untapped _ => { m with hasUntap := true }
  | .transformed _ _ => { m with hasTransform := true }
  | .exerted _ _ => { m with hasExert := true }
  | .connived _ _ => { m with hasConnive := true }
  | .explored .. => { m with hasExplore := true }
  | .exiledWhileActivating .. => { m with hasExiledWhileActivating := true }
  | .evolved _ _ => { m with hasEvolve := true }
  | .trained _ _ => { m with hasTrain := true }
  | .mentored _ _ _ => { m with hasMentor := true }
  | .exploited _ _ _ => { m with hasExploit := true }
  | .phasedOut _ _ => { m with hasPhaseOut := true }
  | .phasedIn _ _ => { m with hasPhaseIn := true }
  | .unattached _ _ => { m with hasUnattach := true }
  | .attached _ host (some prev) => { m with hasAttach := true, hasUnattach := m.hasUnattach || (prev != host) }
  | .attached _ _ none => { m with hasAttach := true }
  | .becamePlotted .. => { m with hasPlotted := true }
  | .designation .. => { m with hasDesignation := true }
  | .counters .. => { m with hasCounters := true }
  | .turnedFaceUp _ _ => { m with hasTurnedFaceUp := true }
  | .doorChanged .. => { m with hasDoorChange := true }
  | .mutated .. => { m with hasMutate := true }
  | _ => m

@[noinline] def BatchEventMask.addRuleChange (m : BatchEventMask) :
    RulesEvent → BatchEventMask
  | .zone z => m.addZoneChange z
  | .permanent p => m.addPermanentChange p
  | .combat (.attackersDeclared _ _) => { m with hasAttack := true }
  | .combat (.remainedUnblocked _) => { m with hasRemainedUnblocked := true }
  | .combat (.blockersDeclared _ _) => { m with hasBlock := true }
  | .combat (.becameBlocked _ _ _) => { m with hasBecameBlocked := true }
  | .combat (.addedBlockers _ _ _ _ _) => { m with hasAddedBlockers := true }
  | .combat _ => m
  | .damage (.dealt _) => { m with hasDamage := true }
  | .damage (.prevented _ _ _) => { m with hasDamagePrevented := true }
  | .damage _ => m
  | .life (.gained _ _) => { m with hasLifeGain := true }
  | .life (.lost _ _ _ _) => { m with hasLifeLoss := true }
  | .cast (.spellCast _ _ _) => { m with hasCast := true, hasTarget := true }
  | .cast (.abilityActivated _ _ _ _) => { m with hasActivate := true, hasTarget := true }
  | .cast (.targeted _ _ _ _) => { m with hasTarget := true }
  | .cast _ => m
  | .player (.lost _ _) => { m with hasPlayerLost := true, hasPlayerAction := true }
  | .player (.scried ..) | .player (.surveilled ..) | .player (.proliferated ..)
  | .player (.timeTraveled ..)
  | .player (.ringTempted ..) | .player (.manaAdded ..) | .player (.facedDilemma ..)
  | .player (.randomAction ..) | .player (.searched ..) | .player (.bent ..)
  | .player (.committedCrime ..) | .player (.becameMonarch ..) | .player (.coinFlipped ..)
  | .player (.manifestedDread ..) | .player (.schemeSetInMotion ..) | .player (.schemeAbandoned ..)
  | .player (.expended ..) | .player (.foraged ..) | .player (.collectedEvidence ..) | .player (.gaveGift ..)
  | .player (.investigated ..) | .player (.wonClash ..) | .player (.discovered ..)
  | .player (.finishedVoting ..) | .player (.planeswalked ..) | .player (.chaosEnsued ..)
  | .player (.rolledPlanarDie ..) | .player (.encounteredPhenomenon ..) =>
    { m with hasPlayerAction := true }
  | .player (.manaSpent ..) => { m with hasManaSpent := true }
  | .player (.dieRolled ..) => { m with hasDieRoll := true }
  | .player _ => m
  | .turn (.stepBegan _ _) => { m with hasStep := true }
  | .turn _ => m
  | .stackObject (.resolved ..) => { m with hasStackResolve := true }
  | .stackObject (.copied ..) => { m with hasCopySpell := true }
  | .stackObject _ => m
  | .triggerQueue (.triggered ..) | .triggerQueue (.putOnStack ..) => { m with hasTriggered := true }
  | .triggerQueue _ => m
  | .continuousEffect _ | .delayedTrigger _ => m

def BatchEventMask.ofBatch (batch : Array GameEvent) (hasControlLost : Bool) :
    BatchEventMask :=
  batch.foldl (fun m e =>
    let m :=
      if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then
        { m with hasCounters := true }
      else m
    match e.change with
    | .engine _ => m
    | .rules r => m.addRuleChange r)
    { hasControlLost := hasControlLost }

def patternCouldMatchMask (m : BatchEventMask) : TriggerPattern → Bool
  | .zoneChange _ fromZ toZ _ _ _ _ =>
    if !fromZ.isBattlefieldOnly && toZ.isBattlefieldOnly then m.hasZoneEnter
    else if fromZ.isBattlefieldOnly && !toZ.isBattlefieldOnly then m.hasZoneLeave
    else m.hasZoneMove
  | .createTokens .. => m.hasCreate
  | .sacrifice .. => m.hasSacrifice
  | .drawCard .. => m.hasDraw
  | .discard .. => m.hasDiscard
  | .playLand .. => m.hasPlayLand
  | .championed .. | .hauntedCreatureDies => m.hasZoneLeave
  | .entersViaEscapeReplacement => m.hasZoneEnter
  | .becomesTapped .. | .saddlesOrCrews .. => m.hasTap
  | .becomesUntapped .. => m.hasUntap
  | .transformsInto .. => m.hasTransform
  | .turnedFaceUp _ _ => m.hasTurnedFaceUp
  | .unlockThisDoor | .fullyUnlockRoom _ => m.hasDoorChange
  | .attacksInBand .. => m.hasAttack
  | .paysTax .. => m.hasManaSpent
  | .playLandOrCastSpell _ _ => m.hasPlayLand || m.hasCast
  | .setSchemeInMotion .. | .planeswalkToThis | .planeswalkAwayFromThis | .planeswalk | .chaosEnsues
  | .encounterThis | .rollPlanarDie .. => m.hasPlayerAction
  | .gainCardAdvantage _ => m.hasStackResolve
  | .enchantedZoneCardMove => m.hasZoneMove
  | .exerts .. => m.hasExert
  | .connives .. => m.hasConnive
  | .explores .. => m.hasExplore
  | .evolves .. => m.hasEvolve
  | .trains .. => m.hasTrain
  | .mentors .. => m.hasMentor
  | .mutates .. => m.hasMutate
  | .exploits .. => m.hasExploit
  | .phasesOut .. => m.hasPhaseOut
  | .phasesIn .. => m.hasPhaseIn
  | .becomesAttached .. => m.hasAttach
  | .becomesUnattached .. => m.hasUnattach || m.hasZoneLeave
  | .becomesPlotted .. => m.hasPlotted
  | .becomesDesignation .. => m.hasDesignation
  | .controlLost .. => m.hasControlLost
  | .putCounters .. | .getPlayerCounters .. | .lastCounterRemoved .. | .counterRemoved .. => m.hasCounters
  | .attacks .. | .attacksWithGreaterPower .. => m.hasAttack
  | .attackersUnblocked .. => m.hasRemainedUnblocked
  | .blocks .. | .blocksCreature .. => m.hasBlock
  | .becomesBlocked _ minBlockers =>
    if minBlockers ≥ 2 then m.hasBecameBlocked || m.hasAddedBlockers else m.hasBecameBlocked
  | .becomesBlockedBy .. => m.hasBecameBlocked || m.hasAddedBlockers
  | .damageDealt .. | .excessDamageDealt .. => m.hasDamage
  | .exiledWhileActivating .. => m.hasExiledWhileActivating
  | .damagePrevented .. => m.hasDamagePrevented
  | .gainLife .. => m.hasLifeGain
  | .loseLife .. => m.hasLifeLoss
  | .castSpell .. => m.hasCast
  | .copySpell .. => m.hasCopySpell
  | .activateAbility _ _ (.tappedForMana _ _ false) .. => m.hasActivate || m.hasPlayerAction
  | .activateAbility .. => m.hasActivate
  | .becomesTarget .. => m.hasTarget
  | .spellCountered .. => m.hasCountered
  | .playerAction _ .losesGame _ _ => m.hasPlayerLost
  | .playerAction .. => m.hasPlayerAction
  | .bend .. => m.hasPlayerAction
  | .rollDie .. => m.hasDieRoll
  | .stepBegins .. => m.hasStep
  | .stackObjectResolves .. => m.hasStackResolve
  | .abilityTriggers .. => m.hasTriggered
  | .whenCond inner _ => patternCouldMatchMask m inner
  | .or a b => patternCouldMatchMask m a || patternCouldMatchMask m b
  | .stateCondition _ => false

/-- Matched trigger occurrence payload before `BatchGrouping` aggregation. -/
structure TriggerMatchPayload where
  eventIdx : Nat := 0
  cause : Option GameObject := none
  causeIds : Array ObjectId := #[]
  causeAttachmentId? : Option ObjectId := none
  causeController : Option PlayerId := none
  causePlayers : Array PlayerId := #[]
  causeVotes : Array (PlayerId × VoteChoice) := #[]
  lastKnownPower : Option Int := none
  lastKnownToughness : Option Int := none
  eventCause : Option EventCause := none
  overrideAbility : Option TriggeredAbility := none
  eventCounters : CounterBag := #[]
  groupPlayer? : Option PlayerId := none
  groupSourceId? : Option ObjectId := none
  matchedDamagePackets : Array DamagePacket := #[]
deriving Inhabited

def isFullEventSnapshot (eo : EventObject) : Bool :=
  !eo.types.isEmpty || eo.printed.isSome || eo.copiable.isSome || !eo.name.isEmpty

def findTriggerEventObj (board : Game) (eo : EventObject) : GameObject :=
  match eo.id.bind board.findObject? with
  | some o =>
    if isFullEventSnapshot eo &&
        ((!eo.phasedOut && o.zone == .battlefield && o.status.phasedOut) ||
          (eo.zone == .battlefield && !eo.phasedOut && !o.isOnBattlefield)) then
      damageSourceObjectFromLki eo
    else o
  | none => damageSourceObjectFromLki eo

def resolveTriggerDamageSrc (pre : GameSnapshot) (post : Game) (eo : EventObject) : GameObject :=
  let filterLive (o : GameObject) : Bool :=
    !(o.zone == .battlefield && o.status.phasedOut && !eo.phasedOut)
  let postSrc? := (eo.id.bind post.findObject?).filter filterLive
  let preSrc? := (eo.id.bind pre.findObject?).filter filterLive
  match postSrc? with
  | some so =>
    if eo.zone == Zone.battlefield && !eo.phasedOut &&
        !so.isOnBattlefield && isFullEventSnapshot eo then
      damageSourceObjectFromLki eo
    else so
  | none =>
    if isFullEventSnapshot eo && eo.id.isSome then
      damageSourceObjectFromLki eo
    else preSrc?.getD (findTriggerEventObj post eo)

def zoneEndpointMatches (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (spec : ZoneEndpointSpec) (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) : Bool :=
  let (zk, owner?) : ZoneKind × Option PlayerId :=
    match z with
    | .library p => (.library, some p)
    | .hand p => (.hand, some p)
    | .battlefield => (.battlefield, none)
    | .graveyard p => (.graveyard, some p)
    | .stack => (.stack, none)
    | .exile => (.exile, none)
    | .command => (.command, none)
    | .ante => (.ante, none)
    | .outside p => (.outside, some p)
  match spec with
  | .any => true
  | .notIn forbidden => zk != forbidden
  | .inZones zs =>
    zs.zones.contains zk &&
      match zs.owner with
      | .any => true
      | .matching pf => owner?.any (board.matchTriggerPlayerFilter src srcCtrl pf · (matchCtx? := matchCtx?))
      | .ofPlayer pe =>
        let ps := board.evalTriggerPlayerExpr src srcCtrl pe (matchCtx? := matchCtx?)
        owner?.any ps.contains

def uniquePermTargetsOn (board : Game) (targets : Array Target) : Array GameObject :=
  Id.run do
    let mut seen : Array ObjectId := #[]
    let mut out : Array GameObject := #[]
    for t in targets do
      match t with
      | .permanent id =>
        if !seen.contains id then
          seen := seen.push id
          match board.findObject? id with
          | some o => if o.isOnBattlefield then out := out.push o
          | none => pure ()
      | _ => pure ()
    return out

def targetMatchesRecipient (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (t : Target) (rf : RecipientFilter) (matchCtx? : Option TriggerMatchCtx := none) : Bool :=
  match rf with
  | .any =>
    match t with
    | .player p => board.stillInGame p
    | .permanent id => (board.findObject? id).any (·.isOnBattlefield)
    | .card _ => false
  | .player pf =>
    match t with
    | .player p => board.stillInGame p && board.matchTriggerPlayerFilter src srcCtrl pf p (matchCtx? := matchCtx?)
    | _ => false
  | .object f =>
    match t with
    | .permanent id =>
      (board.findObject? id).any fun o =>
        o.isOnBattlefield && board.evalTriggerPred src srcCtrl o f.pred (matchCtx? := matchCtx?)
    | _ => false
  | .playerOrObject pf f =>
    match t with
    | .player p => board.stillInGame p && board.matchTriggerPlayerFilter src srcCtrl pf p (matchCtx? := matchCtx?)
    | .permanent id =>
      (board.findObject? id).any fun o =>
        o.isOnBattlefield && board.evalTriggerPred src srcCtrl o f.pred (matchCtx? := matchCtx?)
    | _ => false
  | .ownerOfSource =>
    match t with
    | .player p => board.stillInGame p && p == src.owner
    | _ => false

/-- Collapse raw per-occurrence `TriggerMatchPayload`s according to CR 603.2c / 700.1
`BatchGrouping` semantics. When `countHitsIntoLk` is true and no counter bag is attached,
populate `lastKnownPower` with the number of distinct matched objects/hits in the batch
(e.g. `"Whenever one or more nonland cards are milled, ... X is the number of nonland cards milled this way"`). -/
def applyBatchGrouping (grouping : BatchGrouping) (hits : Array TriggerMatchPayload)
    (countHitsIntoLk : Bool := false) :
    Array TriggerMatchPayload :=
  if hits.isEmpty then #[]
  else
    let mergeIds (xs : Array TriggerMatchPayload) : Array ObjectId :=
      xs.foldl (fun acc p =>
        let acc := match p.cause with
          | some o => if acc.contains o.id then acc else acc.push o.id
          | none => acc
        p.causeIds.foldl (fun a id => if a.contains id then a else a.push id) acc) #[]
    let mergeCounters (xs : Array TriggerMatchPayload) : CounterBag :=
      xs.foldl (fun acc p =>
        p.eventCounters.foldl (fun bag (k, n) =>
          match h : bag.findIdx? (fun (bk, _) => bk == k) with
          | some i =>
            have hi : i < bag.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
            let (_, cur) := bag[i]'hi
            Array.set bag i (k, cur + n) hi
          | none => if n > 0 then bag.push (k, n) else bag) acc) #[]
    let sumCounterBag (bag : CounterBag) : Int :=
      Int.ofNat (bag.foldl (fun s (_, k) => s + k) 0)
    match grouping with
    | .perOccurrence | .counterThreshold .. => hits
    | .oncePerBatch =>
      match hits[0]? with
      | none => #[]
      | some first =>
        let merged := mergeCounters hits
        let mergedIds := if first.causeIds.isEmpty then #[] else mergeIds hits
        let lkp' :=
          if first.lastKnownPower.isSome && !merged.isEmpty then some (sumCounterBag merged)
          else if countHitsIntoLk && merged.isEmpty then
            some (Int.ofNat (if !mergedIds.isEmpty then mergedIds.size else hits.size))
          else first.lastKnownPower
        #[{ first with
            causeIds := mergedIds
            eventCounters := merged
            lastKnownPower := lkp' }]
    | .perPlayerInBatch =>
      Id.run do
        let mut seen : Array PlayerId := #[]
        let mut out : Array TriggerMatchPayload := #[]
        for h in hits do
          match h.groupPlayer?.orElse (fun _ => h.causeController) with
          | some pid =>
            if !seen.contains pid then
              seen := seen.push pid
              let group := hits.filter (fun x => x.groupPlayer?.orElse (fun _ => x.causeController) == some pid)
              let merged := if h.causeIds.isEmpty then #[] else mergeIds group
              let mergedC := mergeCounters group
              let lkp' :=
                if h.lastKnownPower.isSome && !mergedC.isEmpty then some (sumCounterBag mergedC)
                else if countHitsIntoLk && mergedC.isEmpty then
                  some (Int.ofNat (if !merged.isEmpty then merged.size else group.size))
                else h.lastKnownPower
              out := out.push { h with causeIds := merged, eventCounters := mergedC, lastKnownPower := lkp' }
          | none =>
            out := out.push h
        return out
    | .perSourceInBatch =>
      Id.run do
        let mut seen : Array ObjectId := #[]
        let mut out : Array TriggerMatchPayload := #[]
        for h in hits do
          match h.groupSourceId?.orElse (fun _ => h.cause.map (·.id)) with
          | some sid =>
            if !seen.contains sid then
              seen := seen.push sid
              let group := hits.filter (fun x => x.groupSourceId?.orElse (fun _ => x.cause.map (·.id)) == some sid)
              let mergedC := mergeCounters group
              let lkp' :=
                if h.lastKnownPower.isSome && !mergedC.isEmpty then some (sumCounterBag mergedC)
                else if countHitsIntoLk && mergedC.isEmpty then
                  some (Int.ofNat group.size)
                else h.lastKnownPower
              out := out.push { h with eventCounters := mergedC, lastKnownPower := lkp' }
          | none =>
            out := out.push h
        return out

private def eventCausedBySpellOrAbilityOf (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (e : GameEvent) (pf : PlayerFilter) (matchCtx? : Option TriggerMatchCtx := none) : Bool :=
  match e.cause?.map EventCause.unreplaced with
  | some (.oneShotEffect _ _ (some ctrl)) =>
    board.matchTriggerPlayerFilter src srcCtrl pf ctrl (matchCtx? := matchCtx?)
  | _ => false

@[noinline] def matchZoneChangeOne (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (pat : TriggerPattern) (subj : ObjectPred) (fromZ toZ : ZoneEndpointSpec)
    (verb? : Option ZoneVerb) (actor? : Option PlayerFilter) (causedBy? : Option PlayerFilter)
    (enteredTapped? : Option Bool)
    (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (e : GameEvent) :
    Option TriggerMatchPayload :=
  match e.change with
  | .rules (.zone (.created obj ctrl)) =>
    if obj.zone == .battlefield && !obj.phasedOut && !post.eventSuppressedByKarn e (some src) then
      let enterCtrl := obj.controller.getD ctrl
      let zOk :=
        zoneEndpointMatches board src srcCtrl fromZ (.outside ctrl) matchCtx? &&
          zoneEndpointMatches board src srcCtrl toZ .battlefield matchCtx?
      let verbOk := verb?.isNone
      let actorOk := actor?.all (board.matchTriggerPlayerFilter src srcCtrl · ctrl (matchCtx? := matchCtx?))
      let causeOk := causedBy?.all (eventCausedBySpellOrAbilityOf board src srcCtrl e · matchCtx?)
      let tappedOk := enteredTapped?.all (· == obj.tapped)
      if tappedOk && (zOk && verbOk && actorOk && causeOk) then
        let entered := findTriggerEventObj board { obj with controller := some enterCtrl }
        if board.evalTriggerPred src srcCtrl entered subj (matchCtx? := matchCtx?) then
          let ids := if grouping == .oncePerBatch || grouping == .perPlayerInBatch then #[entered.id] else #[]
          some {
            eventIdx := eIdx, cause := some entered, causeIds := ids,
            causeController := some enterCtrl,
            groupPlayer? := some enterCtrl, groupSourceId? := some entered.id }
        else none
      else none
    else none
  | .rules (.zone (.moved before after evFrom evTo evVerb evActor _ _ meldSec)) =>
    let isEnter := evFrom != .battlefield && evTo == .battlefield
    let isLeaveBf := evFrom == .battlefield && evTo != .battlefield
    let suppressed := isEnter && (after.phasedOut || post.eventSuppressedByKarn e (some src))
    let phasedLeave := isLeaveBf && before.phasedOut
    -- CR 713.8: A melded permanent leaving the battlefield is one permanent leaving
    -- (look-back dies/LTB/sacrifice triggers fire once) and two cards entering the
    -- destination zone (arrival triggers like "put into a graveyard from anywhere" fire twice).
    let skipMeldLookBack := meldSec && pat.usesLookBack
    if !suppressed && !phasedLeave && !skipMeldLookBack then
      let zOk :=
        (fromZ != .any || evFrom != evTo) &&
        zoneEndpointMatches board src srcCtrl fromZ evFrom matchCtx? &&
          zoneEndpointMatches board src srcCtrl toZ evTo matchCtx?
      let verbOk := verb?.all (· == evVerb)
      let actorOk := actor?.all (fun pf => evActor.any (board.matchTriggerPlayerFilter src srcCtrl pf · (matchCtx? := matchCtx?)))
      let causeOk := causedBy?.all (eventCausedBySpellOrAbilityOf board src srcCtrl e · matchCtx?)
      let tappedOk := enteredTapped?.all (· == after.tapped)
      if tappedOk && (zOk && verbOk && actorOk && causeOk) then
        let subjObj :=
          if pat.usesLookBack then findTriggerEventObj pre before
          else if isEnter then findTriggerEventObj post after
          else findTriggerEventObj board after
        let subjCtrl :=
          if pat.usesLookBack then
            (before.controller.orElse (fun _ => pre.controllerOf subjObj)).getD before.owner
          else
            (after.controller.orElse (fun _ => board.controllerOf subjObj)).getD after.owner
        if board.evalTriggerPred src srcCtrl subjObj subj (matchCtx? := matchCtx?) then
          let lkp := if isLeaveBf then some (pre.snapshotPower subjObj) else none
          let ids := if grouping == .oncePerBatch || grouping == .perPlayerInBatch then #[subjObj.id] else #[]
          let causeSpellCtrl? : Option PlayerId :=
            if causedBy?.isSome then
              match e.cause?.map EventCause.unreplaced with
              | some (.oneShotEffect _ _ (some c)) => some c
              | _ => none
            else none
          some {
            eventIdx := eIdx, cause := some subjObj, causeIds := ids,
            causeController := causeSpellCtrl?.orElse (fun _ => some subjCtrl),
            lastKnownPower := lkp, groupPlayer? := some subjCtrl,
            groupSourceId? := some subjObj.id }
        else none
      else none
    else none
  | .rules (.zone (.ceasedToExist snap)) =>
    if enteredTapped?.isNone && (verb?.isNone && actor?.isNone && snap.zone == .battlefield && !snap.phasedOut) then
      let zOk :=
        zoneEndpointMatches board src srcCtrl fromZ .battlefield matchCtx? &&
          zoneEndpointMatches board src srcCtrl toZ (.outside snap.owner) matchCtx?
      let causeOk := causedBy?.all (eventCausedBySpellOrAbilityOf board src srcCtrl e · matchCtx?)
      if zOk && causeOk then
        let beforeObj := findTriggerEventObj pre snap
        let ctrl := (snap.controller.orElse (fun _ => pre.controllerOf beforeObj)).getD snap.owner
        if board.evalTriggerPred src srcCtrl beforeObj subj (matchCtx? := matchCtx?) then
          let ids := if grouping == .oncePerBatch || grouping == .perPlayerInBatch then #[beforeObj.id] else #[]
          some {
            eventIdx := eIdx, cause := some beforeObj, causeIds := ids,
            causeController := some ctrl,
            lastKnownPower := some (pre.snapshotPower beforeObj),
            groupPlayer? := some ctrl, groupSourceId? := some beforeObj.id }
        else none
      else none
    else none
  | _ => none

@[noinline] private def matchCreateSacDrawOne (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (pat : TriggerPattern) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (e : GameEvent) :
    Option TriggerMatchPayload :=
  match pat, e.change with
  | .createTokens who tokenPred, .rules (.zone (.created obj ctrl)) =>
    if obj.zone == .battlefield && !obj.phasedOut && obj.token then
      let enterCtrl := obj.controller.getD ctrl
      let entered := findTriggerEventObj post { obj with controller := some enterCtrl }
      -- CR 111.2 / 701.7a: `who` is the player who created the token (`ctrl`),
      -- even if the token enters under another player's control (`enterCtrl`).
      if post.matchTriggerPlayerFilter src srcCtrl who ctrl (matchCtx? := matchCtx?) &&
          post.evalTriggerPred src srcCtrl entered tokenPred (matchCtx? := matchCtx?) then
        some {
          eventIdx := eIdx, cause := some entered, causeController := some ctrl,
          groupPlayer? := some ctrl, groupSourceId? := some entered.id }
      else none
    else none
  | .sacrifice who subj,
      .rules (.zone (.moved before _ .battlefield toZ .sacrifice actor _ _)) =>
    if toZ != .battlefield && !before.phasedOut then
      let beforeObj := findTriggerEventObj pre before
      let sacPlayer := actor.getD ((before.controller.orElse (fun _ => pre.controllerOf beforeObj)).getD before.owner)
      if pre.matchTriggerPlayerFilter src srcCtrl who sacPlayer (matchCtx? := matchCtx?) &&
          pre.evalTriggerPred src srcCtrl beforeObj subj (matchCtx? := matchCtx?) then
        some {
          eventIdx := eIdx, cause := some beforeObj, causeController := some sacPlayer,
          lastKnownPower := some (pre.snapshotPower beforeObj),
          groupPlayer? := some sacPlayer, groupSourceId? := some beforeObj.id }
      else none
    else none
  | .drawCard who exceptFirstDrawStep nth?,
      .rules (.zone (.moved _ _ (.library libP) (.hand handP) (.draw drawIdx inDrawStep) _ _ _)) =>
    if libP == handP && (post.findPlayer? handP).any (·.keptOpeningHand) &&
        post.matchTriggerPlayerFilter src srcCtrl who handP (matchCtx? := matchCtx?) &&
        (!exceptFirstDrawStep || !(inDrawStep && drawIdx == 1)) then
      let nthOk :=
        (match nth? with
         | some n => drawIdx == n
         | none => true) &&
        (match limit with
         | .nthEachTurn n => drawIdx == n
         | _ => true)
      if nthOk then
        some { eventIdx := eIdx, causeController := some handP, groupPlayer? := some handP }
      else none
    else none
  | _, _ => none

@[noinline] private def matchDiscardCounterPlayChampOne (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping) (pat : TriggerPattern)
    (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (e : GameEvent) :
    Option TriggerMatchPayload :=
  match pat, e.change with
  | .discard who cardPred mustBeCycle,
      .rules (.zone (.moved _ after (.hand handP) toZ .discard _ _ _)) =>
    if toZ != .hand handP && post.matchTriggerPlayerFilter src srcCtrl who handP (matchCtx? := matchCtx?) then
      let cycleOk :=
        !mustBeCycle ||
          (match e.cause? with | some (.costPayment .cycle _ _) => true | _ => false)
      if cycleOk then
        let afterObj := findTriggerEventObj post after
        if post.evalTriggerPred src srcCtrl afterObj cardPred (matchCtx? := matchCtx?) then
          let lkp :=
            if mustBeCycle then
              ((post.proposedSpell.bind (fun prop => post.chosenXOf? prop.spellId)).orElse
                (fun _ => post.chosenXOf? afterObj.id)).map Int.ofNat
            else none
          let isBatchDiscard :=
            !mustBeCycle && (grouping == .perPlayerInBatch || grouping == .oncePerBatch)
          some {
            eventIdx := eIdx,
            cause := if isBatchDiscard then none else some afterObj,
            causeController := if isBatchDiscard then none else some handP,
            lastKnownPower := lkp, groupPlayer? := some handP,
            groupSourceId? := some afterObj.id }
        else none
      else none
    else none
  | .spellCountered spellPred byCtrl?,
      .rules (.zone (.moved before _ .stack toZ .counter actor? _ _)) =>
    if toZ != .stack then
      let byOk : Bool :=
        match byCtrl? with
        | none => true
        | some byPf =>
          match e.cause?.map EventCause.unreplaced with
          | some (.oneShotEffect _ _ ctrl?) =>
            (ctrl?.orElse (fun _ => actor?)).any
              (post.matchTriggerPlayerFilter src srcCtrl byPf · (matchCtx? := matchCtx?))
          | _ => false
      if byOk then
        let beforeObj := findTriggerEventObj pre before
        if pre.evalTriggerPred src srcCtrl beforeObj spellPred (matchCtx? := matchCtx?) then
          some {
            eventIdx := eIdx, cause := some beforeObj,
            causeController := before.controller.orElse (fun _ => pre.controllerOf beforeObj),
            groupSourceId? := some beforeObj.id }
        else none
      else none
    else none
  | .playLand who landPred fromZone? notFromZone?,
      .rules (.zone (.moved before after fromZ .battlefield .playLand actor? _ _)) =>
    if fromZ != .battlefield && !after.phasedOut &&
        fromZone?.all (fun z => fromZ.kind == z) &&
        notFromZone?.all (fun z => fromZ.kind != z) then
      let entered := findTriggerEventObj post after
      let actor := actor?.getD ((after.controller.orElse (fun _ => post.controllerOf entered)).getD after.owner)
      let landPredOk :=
        post.evalTriggerPred src srcCtrl entered landPred (matchCtx? := matchCtx?) ||
          (landPred == .isKind .exiledWithSource && fromZ == .exile &&
            before.id.any (post.allLinkedExilesOf src.id).contains)
      if post.matchTriggerPlayerFilter src srcCtrl who actor (matchCtx? := matchCtx?) && landPredOk then
        some {
          eventIdx := eIdx, cause := some entered, causeController := some actor,
          groupPlayer? := some actor, groupSourceId? := some entered.id }
      else none
    else none
  | .championed subj byPred,
      .rules (.zone (.moved before after .battlefield .exile .exile _ _ _)) =>
    if !before.phasedOut then
      let champSrc? : Option GameObject :=
        e.cause?.bind EventCause.oneShotSourceId? |>.bind fun sid =>
          (post.findObject? sid).filter fun cObj =>
            cObj.isOnBattlefield &&
              (post.currentKeywords cObj).any (fun | .champion _ => true | _ => false) &&
              after.id.any (post.allLinkedExilesOf cObj.id).contains
      if let some champSrc := champSrc? then
        if post.evalTriggerPred src srcCtrl champSrc byPred (matchCtx? := matchCtx?) then
          let beforeObj := findTriggerEventObj pre before
          if pre.evalTriggerPred src srcCtrl beforeObj subj (matchCtx? := matchCtx?) then
            some {
              eventIdx := eIdx, cause := some beforeObj,
              causeController := (before.controller.orElse (fun _ => pre.controllerOf beforeObj)),
              groupSourceId? := some beforeObj.id }
          else none
        else none
      else none
    else none
  | _, _ => none

/-- Pattern family 1: zone changes, token creation, sacrifice, draw, discard/cycle,
and spell countered (CR 603.6a/c / 603.10a,e / 701.6 / 701.9 / 701.21 / 702.29a). -/
@[noinline] def matchZoneAndResourcePattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (pat : TriggerPattern) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx := none) :
    Array TriggerMatchPayload := Id.run do
  let mut hits : Array TriggerMatchPayload := #[]
  for eIdx in [0:batch.size] do
    let some e := batch[eIdx]? | continue
    let hit? :=
      match pat with
      | .zoneChange subj fromZ toZ verb? actor? causedBy? enteredTapped? =>
        matchZoneChangeOne pre post board src srcCtrl grouping pat
          subj fromZ toZ verb? actor? causedBy? enteredTapped? matchCtx? eIdx e
      | .createTokens .. | .sacrifice .. | .drawCard .. =>
        matchCreateSacDrawOne pre post src srcCtrl pat limit matchCtx? eIdx e
      | .discard .. | .spellCountered .. | .playLand .. | .championed .. =>
        matchDiscardCounterPlayChampOne pre post src srcCtrl grouping pat matchCtx? eIdx e
      | .hauntedCreatureDies =>
        if src.zone != .exile then none
        else
          match src.status.hauntingId, e with
          | some hid, .rules _ (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _ meldSec)) _ _ =>
            if !before.phasedOut && !meldSec && before.id == some hid then
              let beforeObj := findTriggerEventObj pre before
              some {
                eventIdx := eIdx, cause := some beforeObj,
                causeController := (before.controller.orElse (fun _ => pre.controllerOf beforeObj)),
                lastKnownPower := some (pre.snapshotPower beforeObj),
                groupSourceId? := some beforeObj.id }
            else none
          | _, _ => none
      | .entersViaEscapeReplacement =>
        match e.change with
        | .rules (.zone (.moved _ after evFrom .battlefield _ _ _ _ _)) =>
          if evFrom != .battlefield && !after.phasedOut &&
              !post.eventSuppressedByKarn e (some src) &&
              after.id == some src.id && after.escapeReplacementApplied then
            let subjObj := findTriggerEventObj post after
            let subjCtrl :=
              (after.controller.orElse (fun _ => post.controllerOf subjObj)).getD after.owner
            some {
              eventIdx := eIdx, cause := some subjObj,
              causeController := some subjCtrl,
              groupPlayer? := some subjCtrl, groupSourceId? := some subjObj.id }
          else none
        | _ => none
      | _ => none
    if let some h := hit? then
      hits := hits.push h
  return hits

/-- Pattern family 2: permanent state changes — tap/untap, phase-out, unattach,
control-lost, and counter placement including Saga chapters and plan thresholds
(CR 122.6 / 603.2e / 603.10b–d / 715.2b). -/
@[noinline] def matchPermanentStatePattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (pat : TriggerPattern)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool := false)
    (matchCtx? : Option TriggerMatchCtx := none) : Array TriggerMatchPayload := Id.run do
  let mut hits : Array TriggerMatchPayload := #[]
  match pat with
  | .controlLost subj formerCtrl newCtrl? =>
    for (o, oldCtrl) in controlLostList do
      let newCtrlOk :=
        match newCtrl? with
        | none => true
        | some nf =>
          let postObj := (post.findObject? o.id).getD o
          let newCtrl := (post.controllerOf postObj).getD postObj.owner
          post.matchTriggerPlayerFilter src srcCtrl nf newCtrl (matchCtx? := matchCtx?)
      if newCtrlOk &&
          pre.matchTriggerPlayerFilter src srcCtrl formerCtrl oldCtrl (matchCtx? := matchCtx?) &&
          pre.evalTriggerPred src srcCtrl o subj (matchCtx? := matchCtx?) then
        hits := hits.push {
          -- Non-colliding synthetic occurrence id above all real batch indices `[0..batch.size-1]`
          -- so `.or` disjuncts never collide with batch event 0 while two `.controlLost`
          -- disjuncts matching the same permanent still deduplicate under CR 603.2c.
          eventIdx := batch.size + o.id.raw, cause := some o, causeController := some oldCtrl,
          groupPlayer? := some oldCtrl, groupSourceId? := some o.id }
    return hits
  | _ => pure ()
  let mut tappedBeforeThisIdx : Array ObjectId := #[]
  let mut counterPutBeforeThisIdx : Array ObjectId := #[]
  let isFirstCounterIf : Bool :=
    ab.interveningIf? == some (.exists (.filter .triggerSubject (.history .firstCounterPutThisTurn))) ||
    ab.interveningIf? == some (.forAll .triggerSubject (.history .firstCounterPutThisTurn))
  for eIdx in [0:batch.size] do
    let some e := batch[eIdx]? | continue
    match pat with
    | .putCounters putter? kind? subj includePlayers =>
      let isZoneArrival : Bool :=
        match e.change with
        | .rules (.zone (.moved _ after fromZone .battlefield ..)) =>
          fromZone != .battlefield && !after.phasedOut
        | .rules (.zone (.created obj _)) => obj.zone == .battlefield && !obj.phasedOut
        | _ => false
      for (eo, kind, n, actor?) in e.countersPutInEvent do
        if n > 0 then
          match ab.grouping with
          | .counterThreshold targetKind chapters =>
            if kind == targetKind && !src.status.faceDown then
              let counterObj? : Option GameObject :=
                match (eo.id.bind post.findObject?).filter (·.isOnBattlefield) with
                | some postObj => if !postObj.status.faceDown then some postObj else none
                | none =>
                  if eo.zone == .battlefield && !eo.phasedOut && !eo.faceDown && isFullEventSnapshot eo then
                    some (damageSourceObjectFromLki eo)
                  else none
              match counterObj? with
              | some postObj =>
                if post.evalTriggerPred src srcCtrl postObj subj (matchCtx? := matchCtx?) then
                  let prevCnt := if isZoneArrival then 0 else eo.counters.count targetKind
                  let newCnt := prevCnt + n
                  for ch in chapters do
                    -- CR 702.155b: A chapter ability of a Saga with read ahead can't trigger on the turn
                    -- that Saga entered the battlefield unless it has become the number of lore counters on it.
                    let readAheadSkip : Bool :=
                      targetKind == .lore &&
                        post.hasSimpleKeyword postObj (.mechanic .readAhead) &&
                        (isZoneArrival ||
                          let (lo, hi) := post.turnEventRange post.turnNumber
                          GameEvent.objectEntered post.events post.turnNumber postObj.id lo hi) &&
                        ch != newCnt
                    if prevCnt < ch && ch ≤ newCnt && !readAheadSkip then
                      let abForCh : TriggeredAbility :=
                        if targetKind == .lore then
                          { ab with grouping := .counterThreshold .lore #[ch] }
                        else ab
                      hits := hits.push {
                        eventIdx := eIdx, cause := some postObj,
                        overrideAbility := some abForCh,
                        groupSourceId? := some postObj.id }
              | none => pure ()
          | _ =>
            let kindOk := kind?.all (· == kind)
            let putterOk :=
              putter?.all fun pf =>
                actor?.any (post.matchTriggerPlayerFilter src srcCtrl pf · (matchCtx? := matchCtx?))
            if kindOk && putterOk then
              let targetObj :=
                match (eo.id.bind post.findObject?).filter (·.isOnBattlefield) with
                | some live => live
                | none => damageSourceObjectFromLki eo
              let firstCounterOk :=
                if isFirstCounterIf then
                  let (lo, hi) := pre.turnEventRange pre.turnNumber
                  let preHadCounter :=
                    GameEvent.anyTurnRange pre.events pre.turnNumber (fun ev =>
                      ev.countersPutInEvent.any (fun (evObj, _, cnt, _) =>
                        evObj.id == some targetObj.id && cnt > 0)) lo hi
                  !preHadCounter && !counterPutBeforeThisIdx.contains targetObj.id
                else true
              if isFirstCounterIf && !counterPutBeforeThisIdx.contains targetObj.id then
                counterPutBeforeThisIdx := counterPutBeforeThisIdx.push targetObj.id
              if firstCounterOk && post.evalTriggerPred src srcCtrl targetObj subj (matchCtx? := matchCtx?) then
                let hitCount := if ab.grouping == .perOccurrence then n else 1
                let perHitAmt := if ab.grouping == .perOccurrence then 1 else n
                for _ in [0:hitCount] do
                  hits := hits.push {
                    eventIdx := eIdx, cause := some targetObj,
                    causeController := actor?.orElse (fun _ => eo.controller),
                    eventCounters := #[(kind, perHitAmt)],
                    lastKnownPower := if countIntoLk then some (Int.ofNat perHitAmt) else none,
                    groupPlayer? := actor?, groupSourceId? := some targetObj.id }
      if includePlayers then
        match ab.grouping with
        | .counterThreshold .. => pure ()
        | _ =>
          for (targetPl, kind, n, actor?) in e.playerCountersPutInEvent do
            if n > 0 then
              let kindOk := kind?.all (· == kind)
              let putterOk :=
                putter?.all fun pf =>
                  actor?.any (post.matchTriggerPlayerFilter src srcCtrl pf · (matchCtx? := matchCtx?))
              if kindOk && putterOk then
                hits := hits.push {
                  eventIdx := eIdx, cause := none,
                  causeController := some targetPl,
                  eventCounters := #[(kind, n)],
                  lastKnownPower := if countIntoLk then some (Int.ofNat n) else none,
                  groupPlayer? := some targetPl, groupSourceId? := none }
    | .getPlayerCounters who kind =>
      for (targetPl, k, n, _) in e.playerCountersPutInEvent do
        if n > 0 && k == kind &&
            post.matchTriggerPlayerFilter src srcCtrl who targetPl (matchCtx? := matchCtx?) then
          hits := hits.push {
            eventIdx := eIdx, cause := none,
            causeController := some targetPl,
            eventCounters := #[(k, n)],
            lastKnownPower := some (Int.ofNat n),
            groupPlayer? := some targetPl, groupSourceId? := none }
    | _ =>
      match pat, e.change with
      | .becomesTapped subj onlyYourTurn firstTime costKind? byPlayer?, .rules (.permanent (.tapped obj _ actor?)) =>
        if !obj.phasedOut then
          let tObj := findTriggerEventObj post obj
          let priorTapped := pre.becameTappedThisTurn tObj.id || tappedBeforeThisIdx.contains tObj.id
          tappedBeforeThisIdx := tappedBeforeThisIdx.push tObj.id
          let turnOk := !onlyYourTurn || board.isOnActiveTeam srcCtrl
          let firstOk := !firstTime || !priorTapped
          let costOk :=
            costKind?.all fun ck =>
              match e.cause? with
              | some (.costPayment k _ _) => k == ck
              | _ => false
          let actorOk :=
            byPlayer?.all fun pf =>
              match actor? with
              | some act => board.matchTriggerPlayerFilter src srcCtrl pf act (matchCtx? := matchCtx?)
              | none => false
          if turnOk && firstOk && costOk && actorOk && board.evalTriggerPred src srcCtrl tObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some tObj,
              causeController := (board.controllerOf tObj).orElse (fun _ => obj.controller),
              groupSourceId? := some tObj.id }
      | .saddlesOrCrews crewPred targetPred duringYourMainPhase, .rules (.permanent (.tapped crewSnap _ _)) =>
        if !crewSnap.phasedOut then
          let mainOk :=
            !duringYourMainPhase ||
              (board.isOnActiveTeam srcCtrl && (board.step == .precombatMain || board.step == .postcombatMain))
          if mainOk then
            match e.cause? with
            | some (.costPayment ck _ (some abilityId)) =>
              if ck == .crew || ck == .saddle then
                let crewObj := findTriggerEventObj post crewSnap
                if board.evalTriggerPred src srcCtrl crewObj crewPred (matchCtx? := matchCtx?) then
                  let targetId? : Option ObjectId :=
                    ((post.findObject? abilityId).bind (·.sourceId)).orElse fun _ =>
                      (post.proposedSpell.bind fun pr =>
                        if pr.spellId == abilityId then pr.sourceId else none).orElse fun _ =>
                          post.events.findSomeRev? fun ev =>
                            match ev.change with
                            | .rules (.cast (.abilityActivated aid srcSnap _ _)) =>
                              if aid == abilityId then srcSnap.id else none
                            | _ => none
                  match targetId?.bind post.findObject? with
                  | some tgtObj =>
                    if board.evalTriggerPred src srcCtrl tgtObj targetPred (matchCtx? := matchCtx?) then
                      hits := hits.push {
                        eventIdx := eIdx, cause := some tgtObj,
                        causeController := (board.controllerOf tgtObj).orElse (fun _ => crewSnap.controller),
                        groupSourceId? := some tgtObj.id }
                  | none => pure ()
            | _ => pure ()
      | .becomesUntapped subj duringYourUntapStep, .rules (.permanent (.untapped obj)) =>
        if !obj.phasedOut && (!duringYourUntapStep || (post.step == .untap && post.isOnActiveTeam srcCtrl)) then
          let uObj := findTriggerEventObj post obj
          if post.evalTriggerPred src srcCtrl uObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some uObj,
              causeController := (post.controllerOf uObj).orElse (fun _ => obj.controller),
              groupSourceId? := some uObj.id }
      | .transformsInto subj faceName? intoPred?, .rules (.permanent (.transformed obj _)) =>
        if !obj.phasedOut then
          let trObj := findTriggerEventObj post obj
          let nameOk := faceName?.all fun nm => post.name trObj == nm
          let predOk := intoPred?.all fun p => post.evalTriggerPred src srcCtrl trObj p (matchCtx? := matchCtx?)
          if nameOk && predOk && post.evalTriggerPred src srcCtrl trObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some trObj,
              causeController := (post.controllerOf trObj).orElse (fun _ => obj.controller),
              groupSourceId? := some trObj.id }
      | .exerts subj who asItAttacksOnly, .rules (.permanent (.exerted obj actor)) =>
        let causeOk :=
          !asItAttacksOnly ||
            match e.cause? with
            | some c => c.unreplaced == .turnBased .declareAttackers
            | none => false
        if !obj.phasedOut && causeOk &&
            post.matchTriggerPlayerFilter src srcCtrl who actor (matchCtx? := matchCtx?) then
          let exObj := findTriggerEventObj post obj
          if post.evalTriggerPred src srcCtrl exObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some exObj,
              causeController := some actor,
              groupSourceId? := some exObj.id }
      | .connives subj, .rules (.permanent (.connived obj ctrl)) =>
        let cObj := findTriggerEventObj post obj
        if post.evalTriggerPred src srcCtrl cObj subj (matchCtx? := matchCtx?) then
          hits := hits.push {
            eventIdx := eIdx, cause := some cObj,
            causeController := (post.controllerOf cObj).orElse (fun _ => some ctrl),
            groupPlayer? := (post.controllerOf cObj).orElse (fun _ => some ctrl),
            groupSourceId? := some cObj.id }
      | .explores subj cardPred?, .rules (.permanent (.explored explorerSnap ctrl revealed?)) =>
        -- CR 701.44 / Nicanzil ruling 12615 & 12682: match explorer using live or LKI object,
        -- and check revealed card characteristics as revealed (empty library => `revealed? = none`).
        let eObj :=
          match explorerSnap.id.bind post.findObject? with
          | some liveO => if liveO.isOnBattlefield then liveO else Game.lkiEventObjectAsGameObject explorerSnap
          | none => Game.lkiEventObjectAsGameObject explorerSnap
        let cardOk : Bool :=
          match cardPred? with
          | none => true
          | some cp =>
            match revealed? with
            | none => false
            | some cardSnap =>
              let envC : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
              EvalExpr.evalObjectPred post envC (.lki cardSnap) cp
        if cardOk && post.evalTriggerPred src srcCtrl eObj subj (matchCtx? := matchCtx?) then
          hits := hits.push {
            eventIdx := eIdx, cause := some eObj,
            causeController := (post.controllerOf eObj).orElse (fun _ => some ctrl),
            groupPlayer? := (post.controllerOf eObj).orElse (fun _ => some ctrl),
            groupSourceId? := some eObj.id }
      | .evolves subj, .rules (.permanent (.evolved obj ctrl)) =>
        if !obj.phasedOut then
          let eObj := findTriggerEventObj post obj
          if post.evalTriggerPred src srcCtrl eObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some eObj,
              causeController := (post.controllerOf eObj).orElse (fun _ => some ctrl),
              groupPlayer? := (post.controllerOf eObj).orElse (fun _ => some ctrl),
              groupSourceId? := some eObj.id }
      | .trains subj, .rules (.permanent (.trained obj ctrl)) =>
        if !obj.phasedOut then
          let tObj := findTriggerEventObj post obj
          if post.evalTriggerPred src srcCtrl tObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some tObj,
              causeController := (post.controllerOf tObj).orElse (fun _ => some ctrl),
              groupPlayer? := (post.controllerOf tObj).orElse (fun _ => some ctrl),
              groupSourceId? := some tObj.id }
      | .mentors mentorPred mentoredPred, .rules (.permanent (.mentored mentorSnap mentoredSnap ctrl)) =>
        if !mentorSnap.phasedOut then
          let mentorObj := findTriggerEventObj post mentorSnap
          let mentoredObj := findTriggerEventObj post mentoredSnap
          if post.evalTriggerPred src srcCtrl mentorObj mentorPred (matchCtx? := matchCtx?) &&
              post.evalTriggerPred src srcCtrl mentoredObj mentoredPred (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some mentoredObj,
              causeController := (post.controllerOf mentorObj).orElse (fun _ => some ctrl),
              groupPlayer? := (post.controllerOf mentorObj).orElse (fun _ => some ctrl),
              groupSourceId? := some mentorObj.id }
      | .mutates subj, .rules (.permanent (.mutated obj ctrl)) =>
        if !obj.phasedOut then
          let mObj := findTriggerEventObj post obj
          if post.evalTriggerPred src srcCtrl mObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some mObj,
              causeController := (post.controllerOf mObj).orElse (fun _ => some ctrl),
              groupPlayer? := (post.controllerOf mObj).orElse (fun _ => some ctrl),
              groupSourceId? := some mObj.id }
      | .exploits exploiterPred sacPred, .rules (.permanent (.exploited expSnap sacSnap ctrl)) =>
        if !expSnap.phasedOut then
          let expObj := findTriggerEventObj pre expSnap
          let sacObj := findTriggerEventObj pre sacSnap
          if pre.evalTriggerPred src srcCtrl expObj exploiterPred (matchCtx? := matchCtx?) &&
              pre.evalTriggerPred src srcCtrl sacObj sacPred (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some sacObj,
              causeController := (pre.controllerOf expObj).orElse (fun _ => some ctrl),
              groupPlayer? := (pre.controllerOf expObj).orElse (fun _ => some ctrl),
              groupSourceId? := some expObj.id }
      | .phasesOut subj, .rules (.permanent (.phasedOut before _)) =>
        if !before.phasedOut then
          let bObj := findTriggerEventObj pre before
          if pre.evalTriggerPred src srcCtrl bObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some bObj,
              causeController := (pre.controllerOf bObj).orElse (fun _ => before.controller),
              groupSourceId? := some bObj.id }
      | .phasesIn subj, .rules (.permanent (.phasedIn after _)) =>
        let aObj := findTriggerEventObj post after
        if post.evalTriggerPred src srcCtrl aObj subj (matchCtx? := matchCtx?) then
          hits := hits.push {
            eventIdx := eIdx, cause := some aObj,
            causeController := (post.controllerOf aObj).orElse (fun _ => after.controller),
            groupSourceId? := some aObj.id }
      | .becomesAttached attPred hostPred hostMvLeAttMv, .rules (.permanent (.attached attSnap hostId _)) =>
        if !attSnap.phasedOut then
          let attObj := findTriggerEventObj post attSnap
          let hostObj? := (post.findObject? hostId).orElse fun _ =>
            (post.lastKnownBefore? hostId).map damageSourceObjectFromLki
          if let some hostObj := hostObj? then
            let mvOk := !hostMvLeAttMv || post.objectManaValue hostObj ≤ post.objectManaValue attObj
            if mvOk && post.evalTriggerPred src srcCtrl attObj attPred (matchCtx? := matchCtx?) &&
                post.evalTriggerPred src srcCtrl hostObj hostPred (matchCtx? := matchCtx?) then
              hits := hits.push {
                eventIdx := eIdx, cause := some hostObj,
                causeAttachmentId? := attSnap.id.orElse (fun _ => some attObj.id),
                causeController := post.controllerOf hostObj,
                groupSourceId? := some hostObj.id }
      | .becomesAttached attPred hostPred hostMvLeAttMv, .rules (.zone (.moved _ after fromZ .battlefield ..)) =>
        if fromZ != .battlefield && !after.phasedOut then
          if let some hostId := after.attachedTo then
            let attObj := findTriggerEventObj post after
            let hostObj? := (post.findObject? hostId).orElse fun _ =>
              (post.lastKnownBefore? hostId).map damageSourceObjectFromLki
            if let some hostObj := hostObj? then
              let mvOk := !hostMvLeAttMv || post.objectManaValue hostObj ≤ post.objectManaValue attObj
              if mvOk && post.evalTriggerPred src srcCtrl attObj attPred (matchCtx? := matchCtx?) &&
                  post.evalTriggerPred src srcCtrl hostObj hostPred (matchCtx? := matchCtx?) then
                hits := hits.push {
                  eventIdx := eIdx, cause := some hostObj,
                  causeAttachmentId? := after.id.orElse (fun _ => some attObj.id),
                  causeController := post.controllerOf hostObj,
                  groupSourceId? := some hostObj.id }
      | .becomesAttached attPred hostPred hostMvLeAttMv, .rules (.zone (.created obj _)) =>
        if obj.zone == .battlefield && !obj.phasedOut then
          if let some hostId := obj.attachedTo then
            let attObj := findTriggerEventObj post obj
            let hostObj? := (post.findObject? hostId).orElse fun _ =>
              (post.lastKnownBefore? hostId).map damageSourceObjectFromLki
            if let some hostObj := hostObj? then
              let mvOk := !hostMvLeAttMv || post.objectManaValue hostObj ≤ post.objectManaValue attObj
              if mvOk && post.evalTriggerPred src srcCtrl attObj attPred (matchCtx? := matchCtx?) &&
                  post.evalTriggerPred src srcCtrl hostObj hostPred (matchCtx? := matchCtx?) then
                hits := hits.push {
                  eventIdx := eIdx, cause := some hostObj,
                  causeAttachmentId? := obj.id.orElse (fun _ => some attObj.id),
                  causeController := post.controllerOf hostObj,
                  groupSourceId? := some hostObj.id }
      | .becomesPlotted subj, .rules (.permanent (.becamePlotted eo actor?)) =>
        let pObj := findTriggerEventObj post eo
        if post.evalTriggerPred src srcCtrl pObj subj (matchCtx? := matchCtx?) then
          hits := hits.push {
            eventIdx := eIdx, cause := some pObj,
            causeController := actor?.orElse (fun _ => eo.controller.orElse (fun _ => some eo.owner)),
            groupSourceId? := some pObj.id }
      | .becomesUnattached attPred hostPred, .rules (.permanent (.unattached attSnap fromHost)) =>
        let attObj := findTriggerEventObj pre attSnap
        let hostObj? := pre.findObject? fromHost
        let hostOk :=
          hostPred == .anyObject ||
            hostObj?.any (pre.evalTriggerPred src srcCtrl · hostPred (matchCtx? := matchCtx?))
        if hostOk && pre.evalTriggerPred src srcCtrl attObj attPred (matchCtx? := matchCtx?) then
          let causeObj :=
            if attPred == .sameAs .this then hostObj?.orElse (fun _ => some attObj)
            else some attObj
          hits := hits.push {
            eventIdx := eIdx, cause := causeObj,
            causeController := (pre.controllerOf attObj).orElse (fun _ => attSnap.controller),
            groupSourceId? := some attObj.id }
      | .becomesUnattached attPred hostPred, .rules (.permanent (.attached attSnap newHost (some fromHost))) =>
        if fromHost != newHost then
          let attObj := findTriggerEventObj pre attSnap
          let hostObj? := pre.findObject? fromHost
          let hostOk :=
            hostPred == .anyObject ||
              hostObj?.any (pre.evalTriggerPred src srcCtrl · hostPred (matchCtx? := matchCtx?))
          if hostOk && pre.evalTriggerPred src srcCtrl attObj attPred (matchCtx? := matchCtx?) then
            let causeObj :=
              if attPred == .sameAs .this then hostObj?.orElse (fun _ => some attObj)
              else some attObj
            hits := hits.push {
              eventIdx := eIdx, cause := causeObj,
              causeController := (pre.controllerOf attObj).orElse (fun _ => attSnap.controller),
              groupSourceId? := some attObj.id }
      | .becomesUnattached attPred hostPred, .rules (.zone (.moved attSnap _ .battlefield toZ ..)) =>
        -- CR 701.3d / Grafted Exoskeleton ruling 15446: an attached permanent leaving the
        -- battlefield becomes unattached from its host permanent.
        if toZ != .battlefield && !attSnap.phasedOut then
          if let some fromHost := attSnap.attachedTo then
            let attObj := findTriggerEventObj pre attSnap
            let dup := hits.any (fun h => h.groupSourceId? == some attObj.id &&
              (h.cause.map (·.id) == some fromHost || attPred != .sameAs .this))
            if !dup then
              let hostObj? := pre.findObject? fromHost
              let hostOk :=
                hostPred == .anyObject ||
                  hostObj?.any (pre.evalTriggerPred src srcCtrl · hostPred (matchCtx? := matchCtx?))
              if hostOk && pre.evalTriggerPred src srcCtrl attObj attPred (matchCtx? := matchCtx?) then
                let causeObj :=
                  if attPred == .sameAs .this then hostObj?.orElse (fun _ => some attObj)
                  else some attObj
                hits := hits.push {
                  eventIdx := eIdx, cause := causeObj,
                  causeController := (pre.controllerOf attObj).orElse (fun _ => attSnap.controller),
                  groupSourceId? := some attObj.id }
      | .becomesUnattached attPred hostPred, .rules (.zone (.ceasedToExist attSnap)) =>
        if attSnap.zone == .battlefield && !attSnap.phasedOut then
          if let some fromHost := attSnap.attachedTo then
            let attObj := findTriggerEventObj pre attSnap
            let dup := hits.any (fun h => h.groupSourceId? == some attObj.id &&
              (h.cause.map (·.id) == some fromHost || attPred != .sameAs .this))
            if !dup then
              let hostObj? := pre.findObject? fromHost
              let hostOk :=
                hostPred == .anyObject ||
                  hostObj?.any (pre.evalTriggerPred src srcCtrl · hostPred (matchCtx? := matchCtx?))
              if hostOk && pre.evalTriggerPred src srcCtrl attObj attPred (matchCtx? := matchCtx?) then
                let causeObj :=
                  if attPred == .sameAs .this then hostObj?.orElse (fun _ => some attObj)
                  else some attObj
                hits := hits.push {
                  eventIdx := eIdx, cause := causeObj,
                  causeController := (pre.controllerOf attObj).orElse (fun _ => attSnap.controller),
                  groupSourceId? := some attObj.id }
      | .becomesDesignation subj wantTag firstTimeEachTurn, .rules (.permanent (.designation eo d true)) =>
        if !eo.phasedOut && d.tag == wantTag then
          let dObj := findTriggerEventObj post eo
          let firstOk : Bool :=
            if !firstTimeEachTurn then true
            else
              let batchStart := post.events.size - batch.size
              let beforeIdx := min (batchStart + eIdx) post.events.size
              let (turnLo, _) := post.turnEventRange post.turnNumber
              let priorHit := Id.run do
                for h : j in [turnLo : beforeIdx] do
                  let pe := post.events[j]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))
                  if pe.turn == post.turnNumber then
                    if let .rules (.permanent (.designation eo' d' true)) := pe.change then
                      if eo'.id == some dObj.id && d'.tag == wantTag then
                        return true
                return false
              !priorHit && !hits.any (fun h => h.groupSourceId? == some dObj.id)
          if firstOk && post.evalTriggerPred src srcCtrl dObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some dObj,
              causeController := (post.controllerOf dObj).orElse (fun _ => eo.controller),
              groupPlayer? := (post.controllerOf dObj).orElse (fun _ => eo.controller),
              groupSourceId? := some dObj.id }
      | .lastCounterRemoved wantKind subj, .rules (.permanent (.counters (.object eo) k (.removed n) actor?)) =>
        if n > 0 && k == wantKind && !eo.phasedOut then
          let beforeCnt := eo.counters.count k
          if beforeCnt > 0 && n >= beforeCnt then
            let tObj := findTriggerEventObj post eo
            if post.evalTriggerPred src srcCtrl tObj subj (matchCtx? := matchCtx?) then
              hits := hits.push {
                eventIdx := eIdx, cause := some tObj,
                causeController := actor?.orElse (fun _ => eo.controller),
                groupSourceId? := some tObj.id }
      | _, _ => pure ()
  return hits

/-- Whether a triggered ability's intervening-if clause or effect (excluding nested triggered,
delayed, and activated abilities) reads `ValueExpr.eventAmount` (e.g. `"each player mills that
many cards"` on a batched attack trigger), gating whether batch attacker counts populate
`lastKnownPower` instead of overwriting a departed source's last-known power. -/
def triggerUsesEventAmount (ab : TriggeredAbility) : Bool :=
  let fold : AstFold Bool := {
    expr := {
      shortCircuit := id
      onValueExpr := fun v acc =>
        match v with
        | .eventAmount => true
        | _ => acc
    }
    skipActivated := fun _ => true
    skipTriggered := fun _ => true
    skipDelayed := fun _ => true
  }
  fold.foldOption fold.expr.foldCondition false ab.interveningIf? ||
    fold.foldEffect false ab.effect

/-- Whether a triggered ability directly operates on `.triggerSubject` as a
stack object (e.g. Frontline Heroism: `"copy that spell"` after casting a spell
that targets only a single creature you control), so `causeObj` stays the cast
spell instead of switching to the targeted creature (Loki, God of Lies). -/
def triggerTargetsSpellCause (ab : TriggeredAbility) : Bool :=
  let fold : AstFold Bool := {
    expr := { shortCircuit := id }
    onInstruction := fun instr acc =>
      match instr with
      | .stack (.copyStackObject .triggerSubject ..)
      | .stack (.counterStack .triggerSubject ..)
      | .stack (.chooseNewTargets .triggerSubject ..) => true
      | _ => acc
    skipActivated := fun _ => true
    skipTriggered := fun _ => true
    skipDelayed := fun _ => true
  }
  fold.foldEffect false ab.effect

/-- Pattern family 3: combat declaration triggers — attacks, blocks, becomes blocked
(CR 508.3 / 509.1 / 509.3c / 603.2c). -/
@[noinline] def matchCombatPattern (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (pat : TriggerPattern) (countIntoLk : Bool := false)
    (matchCtx? : Option TriggerMatchCtx := none) : Array TriggerMatchPayload := Id.run do
  let mut hits : Array TriggerMatchPayload := #[]
  let attackTargetMatches (tgt : AttackTarget) (tf : AttackTargetFilter) : Bool :=
    match tf, tgt with
    | .any, _ => true
    | .player pf, .player d => post.matchTriggerPlayerFilter src srcCtrl pf d (matchCtx? := matchCtx?)
    | .playerOrPlaneswalker pf, .player d => post.matchTriggerPlayerFilter src srcCtrl pf d (matchCtx? := matchCtx?)
    | .playerOrPlaneswalker pf, .planeswalker pwId =>
      (post.damageSourceById? pwId).any fun pw =>
        (post.controllerOf pw).any (post.matchTriggerPlayerFilter src srcCtrl pf · (matchCtx? := matchCtx?))
    | .battle, .battle _ => true
    | _, _ => false
  for eIdx in [0:batch.size] do
    let some e := batch[eIdx]? | continue
    match pat, e.change with
    | .attacks attPred tgtFilter alone minAtk minTotalPow? mustIncludeSelf exactAtk? firstTimeEachTurn otherAttPred?,
        .rules (.combat (.attackersDeclared _ decls)) =>
      let declaredCountThisTurn (oid : ObjectId) : Nat :=
        let (lo, hi) := post.turnEventRange post.turnNumber
        let hi' := min hi post.events.size
        Id.run do
          let mut cnt : Nat := 0
          for h : i in [lo:hi'] do
            let ev := post.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi post.events.size))
            if ev.turn == post.turnNumber then
              if let .rules (.combat (.attackersDeclared _ ds)) := ev.change then
                if ds.any (fun (eo', _) => eo'.id == some oid) then
                  cnt := cnt + 1
          return cnt
      let matched : Array (GameObject × AttackTarget) :=
        decls.filterMap fun (eo, tgt) =>
          let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
          if post.evalTriggerPred src srcCtrl aObj attPred (matchCtx? := matchCtx?) &&
              attackTargetMatches tgt tgtFilter &&
              (!firstTimeEachTurn || declaredCountThisTurn aObj.id == 1) then
            let aloneOk :=
              if !alone then true
              else
                match tgtFilter, tgt with
                | .player _, .player d =>
                  !decls.any (fun (eo', tgt') => eo'.id != eo.id && tgt' == .player d)
                | .any, _ => decls.size == 1
                | _, _ => false
            let otherAttOk :=
              match otherAttPred? with
              | none => true
              | some op =>
                decls.any fun (eo', _) =>
                  eo'.id != some aObj.id &&
                    let otherObj := (eo'.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo')
                    post.evalTriggerPred src srcCtrl otherObj op (matchCtx? := matchCtx?)
            if aloneOk && otherAttOk then some (aObj, tgt) else none
          else none
      let selfDeclared := decls.any (fun (eo, _) => eo.id == some src.id)
      let selfOk := !mustIncludeSelf || selfDeclared
      let effMatched :=
        if mustIncludeSelf && selfDeclared && !matched.any (·.1.id == src.id) then
          match decls.find? (fun (eo, _) => eo.id == some src.id) with
          | some (eo, tgt) =>
            let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
            matched.push (aObj, tgt)
          | none => matched
        else matched
      if !effMatched.isEmpty && selfOk then
        let matched := effMatched
        let totalPowOk :=
          match minTotalPow? with
          | none => true
          | some need =>
            let tot : Int := matched.foldl (fun (acc : Int) (p : GameObject × AttackTarget) =>
              acc + post.snapshotPower p.1) 0
            tot ≥ need
        if totalPowOk then
          let isPlayerDefFilter : Bool :=
            match tgtFilter with | .player _ => true | _ => false
          if grouping == .perPlayerInBatch || (minAtk ≥ 2 && isPlayerDefFilter) then
            let players := matched.foldl (fun (acc : Array PlayerId) (_, tgt) =>
              match tgt with
              | .player d => if acc.contains d then acc else acc.push d
              | _ => acc) #[]
            for d in players do
              let grp := matched.filter (fun (_, tgt) => tgt == .player d)
              let countOk := match exactAtk? with
                | some k => grp.size == k
                | none => grp.size ≥ minAtk
              if countOk then
                let grpIds := grp.map (·.1.id)
                hits := hits.push {
                  eventIdx := eIdx, cause := grp[0]?.map Prod.fst,
                  causeIds := grpIds, causeController := some d,
                  lastKnownPower := if countIntoLk then some (Int.ofNat grp.size) else none,
                  groupPlayer? := some d }
          else
            let countOk := match exactAtk? with
              | some k => matched.size == k && decls.size == k
              | none => matched.size ≥ minAtk
            if countOk then
              if grouping == .oncePerBatch then
                let grpIds := matched.map (·.1.id)
                hits := hits.push {
                  eventIdx := eIdx, cause := matched[0]?.map Prod.fst, causeIds := grpIds,
                  lastKnownPower := if countIntoLk then some (Int.ofNat matched.size) else none }
              else
                for (aObj, tgt) in matched do
                  let lkp := if aObj.id == src.id then some (post.snapshotPower aObj) else none
                  let lkt := if aObj.id == src.id then some (post.snapshotToughness aObj) else none
                  let defP? := match tgt with | .player d => some d | _ => none
                  hits := hits.push {
                    eventIdx := eIdx, cause := some aObj, causeController := defP?,
                    lastKnownPower := lkp, lastKnownToughness := lkt,
                    groupSourceId? := some aObj.id }
    | .attacksWithGreaterPower subj, .rules (.combat (.attackersDeclared _ decls)) =>
      let liveDecls : Array (GameObject × AttackTarget) :=
        decls.map fun (eo, tgt) =>
          let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
          (aObj, tgt)
      let mut seenSubjects : Array ObjectId := #[]
      for (aObj, tgt) in liveDecls do
        if !seenSubjects.contains aObj.id then
          seenSubjects := seenSubjects.push aObj.id
          if post.isCreature aObj && post.evalTriggerPred src srcCtrl aObj subj (matchCtx? := matchCtx?) then
            let aPow := post.snapshotPower aObj
            let hasStrongerOther :=
              liveDecls.any fun (otherObj, _) =>
                otherObj.id != aObj.id && post.isCreature otherObj && post.snapshotPower otherObj > aPow
            if hasStrongerOther then
              let defP? := match tgt with | .player d => some d | _ => none
              hits := hits.push {
                eventIdx := eIdx, cause := some aObj, causeController := defP?,
                lastKnownPower := if aObj.id == src.id then some aPow else none,
                lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
                groupSourceId? := some aObj.id }
    | .attackersUnblocked attPred tgtFilter, .rules (.combat (.remainedUnblocked eo)) =>
      let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
      let tgtOk :=
        match aObj.status.attackingTarget with
        | some tgt => attackTargetMatches tgt tgtFilter
        | none => tgtFilter == AttackTargetFilter.any
      if tgtOk && post.evalTriggerPred src srcCtrl aObj attPred (matchCtx? := matchCtx?) then
        let atkCtrl? := (post.controllerOf aObj).orElse (fun _ => eo.controller)
        let defPs : Array PlayerId :=
          match aObj.status.attackingTarget with
          | some (.player d) => #[d]
          | _ => #[]
        hits := hits.push {
          eventIdx := eIdx, cause := some aObj, causeIds := #[aObj.id],
          causeController := atkCtrl?, causePlayers := defPs,
          groupPlayer? := atkCtrl?, groupSourceId? := some aObj.id }
    | .blocks blockerPred, .rules (.combat (.blockersDeclared _ decls)) =>
      let mut seenBlockers : Array ObjectId := #[]
      for (blockerSnap, _) in decls do
        let b := findTriggerEventObj post blockerSnap
        if !seenBlockers.contains b.id then
          seenBlockers := seenBlockers.push b.id
          if post.evalTriggerPred src srcCtrl b blockerPred (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some b,
              causeController := (post.controllerOf b).orElse (fun _ => blockerSnap.controller),
              groupSourceId? := some b.id }
    | .blocksCreature blockerPred attackerPred, .rules (.combat (.blockersDeclared _ decls)) =>
      let mut seenPairs : Array (ObjectId × ObjectId) := #[]
      for (blockerSnap, atkId) in decls do
        let b := findTriggerEventObj post blockerSnap
        if !seenPairs.contains (b.id, atkId) then
          seenPairs := seenPairs.push (b.id, atkId)
          if post.evalTriggerPred src srcCtrl b blockerPred (matchCtx? := matchCtx?) then
            if let some a := post.findObject? atkId then
              if post.evalTriggerPred src srcCtrl a attackerPred (matchCtx? := matchCtx?) then
                hits := hits.push {
                  eventIdx := eIdx, cause := some a,
                  causeController := (post.controllerOf b).orElse (fun _ => blockerSnap.controller),
                  groupSourceId? := some a.id }
    | .becomesBlocked attPred minBlockers, .rules (.combat (.becameBlocked attackerSnap blockerIds _)) =>
      if blockerIds.size ≥ minBlockers then
        let a := findTriggerEventObj post attackerSnap
        if post.evalTriggerPred src srcCtrl a attPred (matchCtx? := matchCtx?) then
          hits := hits.push {
            eventIdx := eIdx, cause := some a,
            causeController := (post.controllerOf a).orElse (fun _ => attackerSnap.controller),
            groupSourceId? := some a.id }
    | .becomesBlocked attPred minBlockers,
        .rules (.combat (.addedBlockers attackerSnap _ prevCount totalCount _)) =>
      -- CR 509.3c vs 509.3e: adding blockers to an already-blocked attacker does NOT re-trigger
      -- plain "becomes blocked" (`minBlockers ≤ 1`), but DOES trigger "becomes blocked by N or
      -- more creatures" (`minBlockers ≥ 2`) when the total newly reaches N.
      if minBlockers ≥ 2 && prevCount < minBlockers && totalCount ≥ minBlockers then
        let a := findTriggerEventObj post attackerSnap
        if post.evalTriggerPred src srcCtrl a attPred (matchCtx? := matchCtx?) then
          hits := hits.push {
            eventIdx := eIdx, cause := some a,
            causeController := (post.controllerOf a).orElse (fun _ => attackerSnap.controller),
            groupSourceId? := some a.id }
    | .becomesBlockedBy attPred blkPred, .rules (.combat (.becameBlocked attackerSnap blockerIds _))
    | .becomesBlockedBy attPred blkPred, .rules (.combat (.addedBlockers attackerSnap blockerIds _ _ _)) =>
      let a := findTriggerEventObj post attackerSnap
      if post.evalTriggerPred src srcCtrl a attPred (matchCtx? := matchCtx?) then
        let mut seenBlockers : Array ObjectId := #[]
        for blkId in blockerIds do
          if !seenBlockers.contains blkId then
            seenBlockers := seenBlockers.push blkId
            if let some b := post.findObject? blkId then
              if post.evalTriggerPred src srcCtrl b blkPred (matchCtx? := matchCtx?) then
                hits := hits.push {
                  eventIdx := eIdx, cause := some b,
                  causeController := post.controllerOf b,
                  groupSourceId? := some b.id }
    | _, _ => pure ()
  return hits

/-- Pattern family 4: damage dealt and life gain/loss triggers (CR 119 / 120 / 510.2). -/
@[noinline] def matchDamageAndLifePattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (pat : TriggerPattern)
    (limit : TriggerLimit := .unlimited)
    (matchCtx? : Option TriggerMatchCtx := none) : Array TriggerMatchPayload := Id.run do
  match pat with
  | .damageDealt srcPred recFilter combatOnly noncombatOnly duringYourTurn exactAmount? minAmount? equalToToughness sourceOnlySingleTarget? firstTimeEachTurn =>
    if duringYourTurn && !post.isOnActiveTeam srcCtrl then return #[]
    let (preLo, preHi) := pre.turnEventRange post.turnNumber
    let sourceAlreadyDealtEarlierThisTurn (sid : ObjectId) : Bool := Id.run do
      let hi := min preHi pre.events.size
      for h : i in [preLo:hi] do
        let ev := pre.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right preHi pre.events.size))
        if ev.turn == post.turnNumber then
          if let .rules (.damage (.dealt prevPkts)) := ev.change then
            for pp in prevPkts do
              if pp.amount > 0 && pp.source.id == some sid &&
                  (!combatOnly || pp.combat) && (!noncombatOnly || !pp.combat) then
                let prevRecOk : Bool :=
                  match recFilter, pp.recipient with
                  | .any, _ => true
                  | .player pf, .player d =>
                    post.matchTriggerPlayerFilter src srcCtrl pf d (matchCtx? := matchCtx?)
                  | .object f, .permanent eo | .object f, .battle eo =>
                    let ro := findTriggerEventObj post eo
                    post.evalTriggerPred src srcCtrl ro f.pred (matchCtx? := matchCtx?)
                  | .playerOrObject pf _, .player d =>
                    post.matchTriggerPlayerFilter src srcCtrl pf d (matchCtx? := matchCtx?)
                  | .playerOrObject _ f, .permanent eo | .playerOrObject _ f, .battle eo =>
                    let ro := findTriggerEventObj post eo
                    post.evalTriggerPred src srcCtrl ro f.pred (matchCtx? := matchCtx?)
                  | .ownerOfSource, .player d => d == pp.source.owner
                  | _, _ => false
                if prevRecOk then return true
      return false
    let mut matched : Array (Nat × GameObject × Option GameObject × Option PlayerId × DamagePacket) := #[]
    for eIdx in [0:batch.size] do
      let some e := batch[eIdx]? | continue
      match e.change with
      | .rules (.damage (.dealt pkts)) =>
        for pkt in pkts do
          if pkt.amount > 0 && exactAmount?.all (· == pkt.amount) &&
              (!combatOnly || pkt.combat) && (!noncombatOnly || !pkt.combat) then
            let dmgSrc := resolveTriggerDamageSrc pre post pkt.source
            let srcIsAny : Bool := match srcPred with | .all ps => ps.isEmpty | .isKind .damageSource => true | _ => false
            let srcOk := srcIsAny || post.evalTriggerPred src srcCtrl dmgSrc srcPred (matchCtx? := matchCtx?)
            if srcOk then
              let (recOk, recObj?, recPl?) : Bool × Option GameObject × Option PlayerId :=
                match recFilter, pkt.recipient with
                | .any, .player d => (post.stillInGame d, none, some d)
                | .any, .permanent eo | .any, .battle eo =>
                  (true, some (findTriggerEventObj post eo), none)
                | .player pf, .player d =>
                  (post.stillInGame d && post.matchTriggerPlayerFilter src srcCtrl pf d (matchCtx? := matchCtx?), none, some d)
                | .object f, .permanent eo | .object f, .battle eo =>
                  let ro := findTriggerEventObj post eo
                  (post.evalTriggerPred src srcCtrl ro f.pred (matchCtx? := matchCtx?), some ro, none)
                | .playerOrObject pf _, .player d =>
                  (post.stillInGame d && post.matchTriggerPlayerFilter src srcCtrl pf d (matchCtx? := matchCtx?), none, some d)
                | .playerOrObject _ f, .permanent eo | .playerOrObject _ f, .battle eo =>
                  let ro := findTriggerEventObj post eo
                  (post.evalTriggerPred src srcCtrl ro f.pred (matchCtx? := matchCtx?), some ro, none)
                | .ownerOfSource, .player d =>
                  (post.stillInGame d && d == pkt.source.owner, none, some d)
                | _, _ => (false, none, none)
              let eqToughOk : Bool :=
                if !equalToToughness then true
                else
                  match recObj? with
                  | some ro =>
                    let roPre := (pre.findObject? ro.id).getD ro
                    Int.ofNat pkt.amount == pre.toughness roPre
                  | none => false
              let singleTargetOk : Bool :=
                match sourceOnlySingleTarget? with
                | none => true
                | some tgtPred =>
                  match pkt.source.id with
                  | none => false
                  | some srcId =>
                    let tgts? : Option (Array Target) :=
                      (post.stack.find? (·.objectId == srcId)).map (·.targets)
                        |>.orElse fun _ => GameEvent.lastKnownTargetsOf? post.events srcId
                    match tgts? with
                    | some tgts =>
                      if tgts.size != 1 then false
                      else
                        match (tgts[0]? : Option Target) with
                        | some (.permanent tid) =>
                          recObj?.any (·.id == tid) &&
                            let tObj? :=
                              (post.findObject? tid).orElse fun _ =>
                                (pre.findObject? tid).orElse fun _ =>
                                  recObj?.filter (·.id == tid)
                            tObj?.any fun tObj =>
                              post.evalTriggerPred src srcCtrl tObj tgtPred (matchCtx? := matchCtx?)
                        | _ => false
                    | none => false
              let firstTimeOk := !firstTimeEachTurn || !sourceAlreadyDealtEarlierThisTurn dmgSrc.id
              if recOk && eqToughOk && singleTargetOk && firstTimeOk then
                matched := matched.push (eIdx, dmgSrc, recObj?, recPl?, pkt)
      | _ => pure ()
    if matched.isEmpty then return #[]
    match grouping with
    | .oncePerBatch =>
      let isRecYou : Bool :=
        match recFilter with
        | .player { relation := .you, pred := .any } => true
        | _ => false
      let srcCtrlAtEvent (ds : GameObject) (pkt : DamagePacket) : Option PlayerId :=
        pkt.source.controller.orElse fun _ =>
          (post.findObject? ds.id).bind (fun so => if so.isOnBattlefield then post.controllerOf so else none)
          |>.orElse (fun _ => (pre.findObject? ds.id).bind pre.controllerOf)
          |>.orElse (fun _ => ds.controller)
      let rec hasOppCtrlPred : ObjectPred → Bool
        | .controlledBy { relation := .opponent, .. } => true
        | .all ps => ps.attach.any fun ⟨p, _⟩ => hasOppCtrlPred p
        | _ => false
      if isRecYou && hasOppCtrlPred srcPred then
        -- CR 603.2 / Norn's Decree: capture each damaging opponent from the combat-damage
        -- event itself (not live creature controllers at resolution) and fire once per
        -- damaging opponent per batch (also accurate in 2HG when two opponents hit you).
        let mut oppOrder : Array PlayerId := #[]
        let mut out : Array TriggerMatchPayload := #[]
        for (_, ds, _, _, pkt) in matched do
          if let some opp := srcCtrlAtEvent ds pkt then
            if !oppOrder.contains opp then
              oppOrder := oppOrder.push opp
              let grp := matched.filter fun (_, ds', _, _, pkt') => srcCtrlAtEvent ds' pkt' == some opp
              let tot := grp.foldl (fun a (_, _, _, _, p') => a + p'.amount) 0
              if minAmount?.all (· ≤ tot) then
                let grpObjs := grp.foldl (fun acc (_, dso, _, _, _) =>
                  if acc.any (·.id == dso.id) then acc else acc.push dso) #[]
                let grpDmgPlayers := grp.foldl (fun acc (_, _, _, p?, _) =>
                  match p? with
                  | some d => if acc.contains d then acc else acc.push d
                  | none => acc) #[]
                if let some (eIdx0, _, _, _, _) := grp[0]? then
                  out := out.push {
                    eventIdx := eIdx0
                    cause := grpObjs[0]?
                    causeIds := grpObjs.map (·.id)
                    causeController := some opp
                    causePlayers := grpDmgPlayers
                    lastKnownPower := some (Int.ofNat tot)
                    groupPlayer? := some opp
                    matchedDamagePackets := grp.map (·.2.2.2.2) }
        return out
      else
        let mut total : Nat := 0
        let mut srcObjs : Array GameObject := #[]
        let mut dmgPlayers : Array PlayerId := #[]
        for (_, ds, _, pl?, pkt) in matched do
          total := total + pkt.amount
          if !srcObjs.any (·.id == ds.id) then srcObjs := srcObjs.push ds
          if let some d := pl? then
            if !dmgPlayers.contains d then dmgPlayers := dmgPlayers.push d
        if !minAmount?.all (· ≤ total) then return #[]
        match matched[0]? with
        | none => return #[]
        | some (eIdx0, ds0, _, pl0?, pkt0) =>
          let ctrl? := if isRecYou then (srcCtrlAtEvent ds0 pkt0).orElse (fun _ => pl0?) else pl0?
          return #[{
            eventIdx := eIdx0
            cause := srcObjs[0]?
            causeIds := srcObjs.map (·.id)
            causeController := ctrl?
            causePlayers := dmgPlayers
            lastKnownPower := some (Int.ofNat total)
            matchedDamagePackets := matched.map (·.2.2.2.2) }]
    | .perPlayerInBatch =>
      let mut players : Array PlayerId := #[]
      let mut permRecs : Array ObjectId := #[]
      let mut out : Array TriggerMatchPayload := #[]
      for (_, _, ro?, pl?, _) in matched do
        match pl?, ro? with
        | some d, _ =>
          if !players.contains d then
            players := players.push d
            let grp := matched.filter (fun (_, _, _, p?, _) => p? == some d)
            let tot := grp.foldl (fun a (_, _, _, _, pkt) => a + pkt.amount) 0
            if minAmount?.all (· ≤ tot) then
              let grpIds := grp.foldl (fun acc (_, ds, _, _, _) =>
                if acc.contains ds.id then acc else acc.push ds.id) #[]
              if let some (eIdx0, ds0, _, _, _) := grp[0]? then
                out := out.push {
                  eventIdx := eIdx0, cause := some ds0, causeIds := grpIds,
                  causeController := some d,
                  lastKnownPower := some (Int.ofNat tot), groupPlayer? := some d,
                  matchedDamagePackets := grp.map (·.2.2.2.2) }
        | none, some ro =>
          if !permRecs.contains ro.id then
            permRecs := permRecs.push ro.id
            let grp := matched.filter (fun (_, _, r?, p?, _) => p?.isNone && r?.any (·.id == ro.id))
            let tot := grp.foldl (fun a (_, _, _, _, pkt) => a + pkt.amount) 0
            if minAmount?.all (· ≤ tot) then
              let grpIds := grp.foldl (fun acc (_, ds, _, _, _) =>
                if acc.contains ds.id then acc else acc.push ds.id) #[]
              if let some (eIdx0, ds0, _, _, _) := grp[0]? then
                out := out.push {
                  eventIdx := eIdx0, cause := some ds0, causeIds := grpIds,
                  causeController := ro.status.protector.orElse (fun _ => post.controllerOf ro),
                  lastKnownPower := some (Int.ofNat tot), groupSourceId? := some ro.id,
                  matchedDamagePackets := grp.map (·.2.2.2.2) }
        | none, none => pure ()
      return out
    | .perSourceInBatch =>
      -- When source is wildcard (`creatureYouControlDealtDamage`, She-Hulk), group by
      -- damaged permanent; otherwise group by damage source.
      let isRecYou : Bool :=
        match recFilter with
        | .player { relation := .you, pred := .any } => true
        | _ => false
      let srcCtrlAtEvent (ds : GameObject) (pkt : DamagePacket) : Option PlayerId :=
        pkt.source.controller.orElse fun _ =>
          (post.findObject? ds.id).bind (fun so => if so.isOnBattlefield then post.controllerOf so else none)
          |>.orElse (fun _ => (pre.findObject? ds.id).bind pre.controllerOf)
          |>.orElse (fun _ => ds.controller)
      let byRecipient := srcPred == .anyObject
      let mut seen : Array ObjectId := #[]
      let mut out : Array TriggerMatchPayload := #[]
      for (eIdx, ds, ro?, pl?, pkt) in matched do
        let keyObj := if byRecipient then ro?.getD ds else ds
        if !seen.contains keyObj.id then
          seen := seen.push keyObj.id
          let grpPkts := matched.filterMap fun (_, ds', ro'?, _, pkt') =>
            let k' := if byRecipient then (ro'?.getD ds').id else ds'.id
            if k' == keyObj.id then some pkt' else none
          let tot := grpPkts.foldl (fun a pkt' => a + pkt'.amount) 0
          if minAmount?.all (· ≤ tot) then
            let ctrl? := if isRecYou then (srcCtrlAtEvent ds pkt).orElse (fun _ => pl?) else pl?
            out := out.push {
              eventIdx := eIdx,
              cause := if byRecipient then none else some keyObj,
              causeController := ctrl?,
              causePlayers := if isRecYou then pl?.toArray else #[],
              lastKnownPower := some (Int.ofNat tot), groupSourceId? := some keyObj.id,
              matchedDamagePackets := grpPkts }
      return out
    | _ =>
      let isRecYou : Bool :=
        match recFilter with
        | .player { relation := .you, pred := .any } => true
        | _ => false
      let srcCtrlAtEvent (ds : GameObject) (pkt : DamagePacket) : Option PlayerId :=
        pkt.source.controller.orElse fun _ =>
          (post.findObject? ds.id).bind (fun so => if so.isOnBattlefield then post.controllerOf so else none)
          |>.orElse (fun _ => (pre.findObject? ds.id).bind pre.controllerOf)
          |>.orElse (fun _ => ds.controller)
      match minAmount? with
      | some minAmt =>
        -- CR 510.2 / 603.2c: simultaneous damage from one source in a single damage event
        -- (e.g. Spinneret and Spiderling splitting combat damage across multiple blockers)
        -- sums to determine whether "deals N or more damage" triggers.
        let mut seen : Array (Nat × ObjectId) := #[]
        let mut out : Array TriggerMatchPayload := #[]
        for (eIdx, ds, ro?, pl?, pkt) in matched do
          if !seen.contains (eIdx, ds.id) then
            seen := seen.push (eIdx, ds.id)
            let grpPkts := matched.filterMap fun (eIdx', ds', _, _, pkt') =>
              if eIdx' == eIdx && ds'.id == ds.id then some pkt' else none
            let tot := grpPkts.foldl (fun a pkt' => a + pkt'.amount) 0
            if tot ≥ minAmt then
              let useRec := (srcPred == .sameAs .this || srcPred == .sameAs .attachedHost ||
                (srcPred == .anyObject && match recFilter with | .object _ => true | _ => false)) && ro?.isSome
              let ctrl? := if isRecYou then (srcCtrlAtEvent ds pkt).orElse (fun _ => pl?) else pl?
              out := out.push {
                eventIdx := eIdx, cause := if useRec then ro? else some ds, causeController := ctrl?,
                causePlayers := if isRecYou then pl?.toArray else #[],
                lastKnownPower := some (Int.ofNat tot), groupSourceId? := some ds.id,
                matchedDamagePackets := grpPkts }
        return out
      | none =>
        let preferRec := srcPred == .sameAs .this || srcPred == .sameAs .attachedHost ||
          (srcPred == .anyObject && match recFilter with | .object _ => true | _ => false)
        return matched.map fun (eIdx, ds, ro?, pl?, pkt) =>
          let causeObj := if preferRec && ro?.isSome then ro? else some ds
          let ctrl? := if isRecYou then (srcCtrlAtEvent ds pkt).orElse (fun _ => pl?) else pl?
          { eventIdx := eIdx, cause := causeObj, causeController := ctrl?,
            causePlayers := if isRecYou then pl?.toArray else #[],
            lastKnownPower := some (Int.ofNat pkt.amount), groupSourceId? := some ds.id,
            matchedDamagePackets := #[pkt] }
  | .gainLife who causedBySpell? =>
    let mut hits : Array TriggerMatchPayload := #[]
    let batchStart := post.events.size - batch.size
    let (turnLo, _) := post.turnEventRange post.turnNumber
    for eIdx in [0:batch.size] do
      let some e := batch[eIdx]? | continue
      match e.change with
      | .rules (.life (.gained p amount)) =>
        if amount > 0 && post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
          let causeOk : Bool :=
            match causedBySpell? with
            | none => true
            | some spPred =>
              let spellId? : Option ObjectId :=
                match e.cause?.map EventCause.unreplaced with
                | some (.oneShotEffect _ (some sid) _) =>
                  if post.resolvingAbility.isSome then none else some sid
                | some (.costPayment _ _ (some sid)) => some sid
                | _ => none
              match spellId? with
              | none => false
              | some sid =>
                let obj? : Option GameObject :=
                  (post.findObject? sid).orElse (fun _ =>
                    (pre.findObject? sid).orElse (fun _ =>
                      (post.lastKnownBefore? sid).map lkiEventObjectAsGameObject))
                match obj? with
                | none => false
                | some spObj =>
                  spObj.abilityEffect.isNone && spObj.triggeredAbility.isNone &&
                    post.evalTriggerPred src srcCtrl spObj spPred (matchCtx? := matchCtx?)
          if !causeOk then continue
          let nthOk : Bool :=
            match limit with
            | .nthEachTurn n =>
              Id.run do
                let mut cnt : Nat := 0
                for j in [turnLo : batchStart] do
                  if let some pe := post.events[j]? then
                    if pe.turn == post.turnNumber then
                      match pe.change with
                      | .rules (.life (.gained q amt)) =>
                        if q == p && amt > 0 then cnt := cnt + 1
                      | _ => pure ()
                for j in [0 : eIdx] do
                  if let some pe := batch[j]? then
                    match pe.change with
                    | .rules (.life (.gained q amt)) =>
                      if q == p && amt > 0 then cnt := cnt + 1
                    | _ => pure ()
                return cnt + 1 == n
            | _ => true
          if nthOk then
            hits := hits.push {
              eventIdx := eIdx, causeController := some p,
              lastKnownPower := some (Int.ofNat amount), groupPlayer? := some p }
      | _ => pure ()
    return hits
  | .loseLife who exactAmount? fromSpellOrAbilityOf? duringTheirTurnOnly firstTimeEachTurn =>
    let mut hits : Array TriggerMatchPayload := #[]
    let mut seenLostInBatch : Array PlayerId := #[]
    let mut handledCombatLossFor : Array PlayerId := #[]
    let (preLo, preHi) := pre.turnEventRange post.turnNumber
    for eIdx in [0:batch.size] do
      let some e := batch[eIdx]? | continue
      match e.change with
      | .rules (.life (.lost p amount fromDamage fromCombat)) =>
        if amount > 0 then
          -- CR 510.2 / CR 120.3a (*Ob Nixilis, Captive Kingpin* MAT ruling 51):
          -- Combat damage dealt to a player by multiple attackers simultaneously in
          -- one combat damage step causes one combined life-loss event for that player.
          if fromDamage && fromCombat && handledCombatLossFor.contains p then
            continue
          if fromDamage && fromCombat then
            handledCombatLossFor := handledCombatLossFor.push p
          let effAmount : Nat :=
            if fromDamage && fromCombat then
              batch.foldl (fun acc ev =>
                match ev.change with
                | .rules (.life (.lost q amt true true)) => if q == p then acc + amt else acc
                | _ => acc) 0
            else amount
          let okTurn := !duringTheirTurnOnly || post.activePlayer == p
          let okFirst :=
            if !firstTimeEachTurn then true
            else if seenLostInBatch.contains p then false
            else
              -- Check whether `p` had already lost life earlier in the current turn before this batch
              !GameEvent.anyTurnRange pre.events post.turnNumber (fun prev =>
                match prev.change with
                | .rules (.life (.lost p' amt' _ _)) => p' == p && amt' > 0
                | _ => false) preLo preHi
          seenLostInBatch := seenLostInBatch.push p
          if exactAmount?.all (· == effAmount) && okTurn && okFirst &&
              post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) &&
              fromSpellOrAbilityOf?.all (fun pf =>
                !fromDamage && eventCausedBySpellOrAbilityOf post src srcCtrl e pf matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, causeController := some p,
              lastKnownPower := some (Int.ofNat effAmount), groupPlayer? := some p }
      | _ => pure ()
    return hits
  | _ => return #[]

/-- Extract `(actor, causeObj?, isAbility, activeTargets, permTargets)` from a
targeting event in `batch` (CR 601.2i / 602.2b / 603.3d / 707.10c). -/
def extractTargetingInfo (pre : GameSnapshot) (post : Game) (e : GameEvent) :
    Option (PlayerId × Option GameObject × Bool × Array Target × Array GameObject) :=
  match e.change with
  | .rules (.cast (.spellCast spellSnap caster _)) =>
    if spellSnap.name.isEmpty && !spellSnap.faceDown then none
    else
      let castObj := findTriggerEventObj post spellSnap
      let targets := ((post.stackEntry? castObj.id).map (·.targets)).getD #[]
      some (caster, some castObj, false, targets, uniquePermTargetsOn post targets)
  | .rules (.cast (.abilityActivated abilityId _ ctrl (.nonMana ..))) =>
    let targets := ((post.stackEntry? abilityId).map (·.targets)).getD #[]
    some (ctrl, post.findObject? abilityId, true, targets, uniquePermTargetsOn post targets)
  | .rules (.cast (.targeted objId rawTargets ..)) =>
    if post.proposedSpell.any (·.spellId == objId) || rawTargets.isEmpty then none
    else
      match post.findObject? objId, post.stackEntry? objId with
      | some obj, some se =>
        let ctrl := se.controller
        let prevEntry? := pre.stackEntry? objId
        let prevTargets := (prevEntry?.map (·.targets)).getD #[]
        let isAbility := obj.abilityEffect.isSome || obj.triggeredAbility.isSome
        if obj.isCopy then
          let newTgts := se.targets.filter (!prevTargets.contains ·)
          let prevPermIds := (uniquePermTargetsOn post prevTargets).map (·.id)
          let newlyTargeted := (uniquePermTargetsOn post se.targets).filter (fun o => !prevPermIds.contains o.id)
          some (ctrl, some obj, isAbility, newTgts, newlyTargeted)
        else if isAbility then
          let spec :=
            ((obj.abilityEffect.map (·.targets)).orElse (fun _ =>
              obj.triggeredAbility.map (·.targetSpec))).getD .none
          let totalSlots :=
            if spec.isMultiSlot then spec.totalPositions else 0
          let prevDone :=
            prevEntry?.any fun pe =>
              pe.targetsAnnounced && !pe.targets.isEmpty &&
                pe.targets.size + pe.skippedOptionalSlots.size ≥ totalSlots
          if !prevDone && se.targets.size + se.skippedOptionalSlots.size ≥ totalSlots then
            some (ctrl, some obj, true, se.targets, uniquePermTargetsOn post se.targets)
          else if prevDone then
            let newTgts := se.targets.filter (!prevTargets.contains ·)
            let prevPermIds := (uniquePermTargetsOn post prevTargets).map (·.id)
            let newlyTargeted := (uniquePermTargetsOn post se.targets).filter (fun o => !prevPermIds.contains o.id)
            some (ctrl, some obj, true, newTgts, newlyTargeted)
          else none
        else if post.wasCast objId || !prevTargets.isEmpty then
          let newTgts := se.targets.filter (!prevTargets.contains ·)
          let prevPermIds := (uniquePermTargetsOn post prevTargets).map (·.id)
          let newlyTargeted := (uniquePermTargetsOn post se.targets).filter (fun o => !prevPermIds.contains o.id)
          some (ctrl, some obj, false, newTgts, newlyTargeted)
        else none
      | _, _ => none
  | _ => none

/-- Pattern family 5: cast spell, activate ability, and becomes-target triggers
(CR 601.2i / 602 / 603.2 / 605.1b). -/
@[noinline] def matchCastAndTargetPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (pat : TriggerPattern) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx := none)
    (preferSpellCause : Bool := false)
    (isManaAbility : Bool := false) : Array TriggerMatchPayload := Id.run do
  let mut hits : Array TriggerMatchPayload := #[]
  for eIdx in [0:batch.size] do
    let some e := batch[eIdx]? | continue
    match pat with
    | .castSpell caster spellPred fromZ? manaSpent? mustBePrepared nthFilter? targets? manaSymbolColor?
        duringTurnOf? hasXInManaCost notFromZ? onlySingleTarget requireTargets notOwnedByCaster otherThanFirst =>
      match e.change with
      | .rules (.cast (.spellCast spellSnap casterP evFrom)) =>
        let turnOk := duringTurnOf?.all fun pf =>
          post.matchTriggerPlayerFilter src srcCtrl pf post.activePlayer (matchCtx? := matchCtx?)
        if turnOk && !(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
            post.matchTriggerPlayerFilter src srcCtrl caster casterP (matchCtx? := matchCtx?) then
          let castObj := findTriggerEventObj post spellSnap
          let ownerOk := !notOwnedByCaster || castObj.owner != casterP
          let hasXOk := !hasXInManaCost || (post.baseCard castObj).manaCost.containsX
          let predOk :=
            post.evalTriggerPred src srcCtrl castObj spellPred (matchCtx? := matchCtx?) ||
              match spellPred with
              | .sameAs ref =>
                let preIds := post.evalTriggerRefIds src srcCtrl ref (matchCtx? := matchCtx?)
                if preIds.isEmpty then false
                else
                  let preId? : Option ObjectId :=
                    post.events.findSomeRev? fun ev =>
                      match ev.change with
                      | .rules (.zone (.moved before after _ .stack .cast _ _ _ _)) =>
                        if after.id == some castObj.id then before.id else none
                      | _ => none
                  preId?.any (preIds.contains ·)
              | .isKind .exiledWithSource =>
                if evFrom == .exile then
                  let preId? : Option ObjectId :=
                    post.events.findSomeRev? fun ev =>
                      match ev.change with
                      | .rules (.zone (.moved before after .exile .stack .cast _ _ _ _)) =>
                        if after.id == some castObj.id then before.id else none
                      | _ => none
                  preId?.any (post.allLinkedExilesOf src.id).contains
                else false
              | _ => false
          if ownerOk && hasXOk && !GameEvent.isUncastStackCopy post.events castObj.id && predOk then
            let fromOk :=
              fromZ?.all fun zk =>
                evFrom.kind == zk || (zk == .hand && post.castFromHand castObj.id)
            let notFromOk :=
              notFromZ?.all fun zk =>
                if zk == .hand then evFrom != .hand casterP
                else evFrom.kind != zk
            let manaOk :=
              manaSpent?.all fun mp =>
                match mp with
                | .fromTreasure =>
                  let sid := GameEvent.stackSpellIdOf post.events castObj.id
                  !GameEvent.isUncastStackCopy post.events sid && GameEvent.treasureManaSpentOn post.events sid
                | .byAnotherPlayer =>
                  let sid := GameEvent.stackSpellIdOf post.events castObj.id
                  !GameEvent.isUncastStackCopy post.events sid &&
                    (EvalExpr.manaSpentByAnotherPlayer? post.events sid (some casterP)).isSome
                | _ =>
                  post.evalStaticCastPred src (.manaSpentMatches mp .triggerSubject) (some castObj)
            let prepOk := !mustBePrepared || post.isPreparedSpell castObj.id
            let otherThanFirstOk := !otherThanFirst || post.loggedSpellsCast casterP ≥ 2
            let effNth? :=
              nthFilter?.orElse fun _ =>
                match limit with | .nthEachTurn n => some n | _ => none
            let nthOk :=
              match effNth? with
              | none => true
              | some n =>
                if spellPred == .anyObject then post.loggedSpellsCast casterP == n
                else if spellPred == .not (.hasType .creature) then
                  post.loggedNoncreatureSpells casterP == n
                else
                  let cnt := post.currentGameEvents.foldl (fun acc ev =>
                    if ev.turn != post.turnNumber then acc
                    else match ev.change with
                      | .rules (.cast (.spellCast eo q _)) =>
                        if q == casterP &&
                            post.evalTriggerPred src srcCtrl (lkiEventObjectAsGameObject eo) spellPred (matchCtx? := matchCtx?) then
                          acc + 1
                        else acc
                      | _ => acc) 0
                  cnt == n
            let spellTgts : Array Target :=
              ((post.stackEntry? castObj.id).map (·.targets)).orElse
                (fun _ => GameEvent.lastKnownTargetsOf? post.events castObj.id) |>.getD #[]
            let uniqueTgts : Array Target := spellTgts.foldl (fun acc t => if acc.contains t then acc else acc.push t) #[]
            let tgtOk :=
              if onlySingleTarget then
                (if targets?.isNone then spellTgts.size == 1 else uniqueTgts.size == 1) &&
                  targets?.all fun rf => uniqueTgts.all (targetMatchesRecipient post src srcCtrl · rf matchCtx?)
              else
                (!requireTargets || !spellTgts.isEmpty) &&
                  targets?.all fun rf =>
                    spellTgts.any (targetMatchesRecipient post src srcCtrl · rf matchCtx?)
            let symCount? : Option Nat :=
              manaSymbolColor?.map fun c =>
                (EvalExpr.viewManaCost post (.live castObj)).symbolsIncludingColor c
            let symOk := symCount?.all (· > 0)
            if fromOk && notFromOk && manaOk && prepOk && otherThanFirstOk && nthOk && tgtOk && symOk then
              let matchingTgtCount? : Option Nat :=
                if onlySingleTarget then none
                else targets?.map fun rf =>
                  (uniqueTgts.filter (targetMatchesRecipient post src srcCtrl · rf matchCtx?)).size
              let lkp : Option Int :=
                match symCount?, matchingTgtCount? with
                | some n, _ => some (Int.ofNat n)
                | none, some cnt => some (Int.ofNat cnt)
                | none, none => if post.isCreature castObj then some (Int.ofNat spellSnap.manaValue) else none
              let targetsSelfOnly :=
                match targets? with
                | some (.object f) => f.pred == .sameAs .this
                | _ => false
              let causeObj :=
                if onlySingleTarget && targets?.isSome && !targetsSelfOnly && !preferSpellCause then
                  match uniqueTgts[0]? with
                  | some (Target.permanent tid) => (post.findObject? tid).getD castObj
                  | _ => castObj
                else castObj
              hits := hits.push {
                eventIdx := eIdx, cause := some causeObj, causeController := some casterP,
                lastKnownPower := lkp, groupPlayer? := some casterP,
                groupSourceId? := some castObj.id }
      | _ => pure ()
    | .copySpell copier spellPred =>
      match e.change with
      | .rules (.stackObject (.copied _ copySnap ctrl)) =>
        if !(copySnap.types.isEmpty && !copySnap.faceDown) &&
            post.matchTriggerPlayerFilter src srcCtrl copier ctrl (matchCtx? := matchCtx?) then
          let copyObj := findTriggerEventObj post copySnap
          if post.evalTriggerPred src srcCtrl copyObj spellPred (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some copyObj, causeController := some ctrl,
              groupPlayer? := some ctrl, groupSourceId? := some copyObj.id }
      | _ => pure ()
    | .activateAbility activator sourcePred kind hasXInManaCost permanentOnly fromZone? targets? onlySingleTarget sacrificedPermanent =>
      match e.change with
      | .rules (.cast (.abilityActivated abilityId sourceSnap ctrl actKind)) =>
        let fromZoneOk := match fromZone? with
          | none => !permanentOnly || sourceSnap.zone == .battlefield
          | some z => sourceSnap.zone.kind == z
        if fromZoneOk &&
            post.matchTriggerPlayerFilter src srcCtrl activator ctrl (matchCtx? := matchCtx?) then
          let actSrc :=
            match sourceSnap.id.bind post.findLiveSourceObject? with
            | some o =>
              if fromZone?.any (fun z => o.zone.kind != z) then damageSourceObjectFromLki sourceSnap
              else o
            | none => damageSourceObjectFromLki sourceSnap
          let (kindOk, lkp) : Bool × Option Int :=
            match kind, actKind with
            | .any, _ => (true, none)
            | .manaAbility, .mana .. =>
              let produced : Nat := batch.foldl (fun acc ev =>
                match ev.change with
                | .rules (.player (.manaAdded mp units)) =>
                  if mp == ctrl then
                    acc + (units.filter (fun u => u.source == sourceSnap.id)).size
                  else acc
                | _ => acc) 0
              (true, some (Int.ofNat produced))
            | .tappedForMana mType? chosenColor requireTap, .mana _ _ _ tappedForCost =>
              if isManaAbility then (false, none)
              else
                let wasTapped := tappedForCost || batch.any fun ev =>
                  match ev.change with
                  | .rules (.permanent (.tapped toObj _ _)) => toObj.id == sourceSnap.id
                  | _ => false
                let effType? : Option ManaType :=
                  if chosenColor then src.status.chosenColor.map ManaType.colored
                  else mType?
                let producedOk :=
                  if chosenColor && effType?.isNone then false
                  else
                    match effType? with
                    | none =>
                      batch.any fun ev =>
                        match ev.change with
                        | .rules (.player (.manaAdded mp units)) =>
                          mp == ctrl && units.any (fun u => u.source == sourceSnap.id)
                        | _ => false
                    | some mt =>
                      batch.any fun ev =>
                        match ev.change with
                        | .rules (.player (.manaAdded mp units)) =>
                          mp == ctrl && units.any (fun u => u.mana == mt && u.source == sourceSnap.id)
                        | _ => false
                ((!requireTap || wasTapped) && producedOk, none)
            | .nonMana, .nonMana .. => (true, none)
            | .loyalty minRem, .nonMana (some k) .. =>
              let removed := if k < 0 then (-k).toNat else 0
              (removed ≥ minRem, if minRem > 0 then some (Int.ofNat removed) else none)
            | .powerUp, .nonMana _ _ true .. | .powerUp, .mana _ true _ _ => (true, none)
            | .exhaust, .nonMana _ _ _ _ _ true _ | .exhaust, .mana _ _ true _ => (true, none)
            | .exhaustNonMana, .nonMana _ _ _ _ _ true _ => (true, none)
            | _, _ => (false, none)
          let hasXOk :=
            !hasXInManaCost ||
              match actKind with
              | .nonMana _ _ _ _ _ _ hx => hx
              | .mana .. => false
          let sacOk :=
            !sacrificedPermanent ||
              post.events.any fun ev =>
                match ev.cause?.map EventCause.unreplaced, ev.change with
                | some (.costPayment .sacrifice _ (some forObj)),
                  .rules (.zone (.moved _ _ .battlefield _ .sacrifice ..)) =>
                  forObj == abilityId
                | _, _ => false
          let abTgts : Array Target :=
            if targets?.isSome || onlySingleTarget then
              ((post.stackEntry? abilityId).map (·.targets)).orElse
                (fun _ => GameEvent.lastKnownTargetsOf? post.events abilityId) |>.getD #[]
            else #[]
          let tgtOk :=
            (!onlySingleTarget || abTgts.size == 1) &&
              targets?.all fun rf =>
                abTgts.any (targetMatchesRecipient post src srcCtrl · rf matchCtx?)
          if kindOk && hasXOk && sacOk && tgtOk && post.evalTriggerPred src srcCtrl actSrc sourcePred (matchCtx? := matchCtx?) then
            let causeObj :=
              if hasXInManaCost || kind == .exhaustNonMana || preferSpellCause || targets?.isSome || sacrificedPermanent then
                (post.findObject? abilityId).getD actSrc
              else actSrc
            hits := hits.push {
              eventIdx := eIdx, cause := some causeObj, causeController := some ctrl,
              lastKnownPower := lkp, groupPlayer? := some ctrl,
              groupSourceId? := some causeObj.id }
      | .rules (.player (.manaAdded mp units)) =>
        match kind with
        | .tappedForMana mType? chosenColor false =>
          let batchHasManaAct := batch.any fun ev =>
            match ev.change with
            | .rules (.cast (.abilityActivated _ _ _ (.mana ..))) => true
            | _ => false
          let effType? : Option ManaType :=
            if chosenColor then src.status.chosenColor.map ManaType.colored
            else mType?
          if !batchHasManaAct && !(chosenColor && effType?.isNone) &&
              post.matchTriggerPlayerFilter src srcCtrl activator mp (matchCtx? := matchCtx?) then
            let mut seenSrcs : Array ObjectId := #[]
            for u in units do
              let typeOk := effType?.all (· == u.mana)
              if typeOk then
                if let some sid := u.source then
                  if !seenSrcs.contains sid then
                    let srcObj? : Option GameObject :=
                      (post.findLiveSourceObject? sid).orElse fun _ =>
                        (post.lastKnownBefore? sid).map damageSourceObjectFromLki
                    if let some srcObj := srcObj? then
                      let fromZoneOk := match fromZone? with
                        | none => !permanentOnly || srcObj.isOnBattlefield || srcObj.isLkiSnapshot
                        | some z => srcObj.zone.kind == z
                      if fromZoneOk && post.evalTriggerPred src srcCtrl srcObj sourcePred (matchCtx? := matchCtx?) then
                        seenSrcs := seenSrcs.push sid
                        hits := hits.push {
                          eventIdx := eIdx, cause := some srcObj, causeController := some mp,
                          groupPlayer? := some mp, groupSourceId? := some sid }
        | _ => pure ()
      | _ => pure ()
    | .becomesTarget subjFilter byCtrl srcKind firstTimeEachTurn onlyTarget =>
      let alreadyTargeted (targetId : ObjectId) (beforeIdx : Nat) : Bool := Id.run do
        let (lo, _) := post.turnEventRange post.turnNumber
        let hi := min beforeIdx post.events.size
        let kindMatches (isAb isAct isBak : Bool) : Bool :=
          match srcKind with
          | .spellOrAbility => true
          | .spell => !isAb
          | .ability => isAb
          | .activatedAbility => isAct
          | .backupAbility => isBak
        let mut stagedTargets : Array (ObjectId × Array Target) := #[]
        let mut liveMeta : Array (ObjectId × PlayerId × Bool × Bool × Bool) := #[]
        for h : i in [lo:hi] do
          let ev := post.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right beforeIdx post.events.size))
          if ev.turn == post.turnNumber then
            match ev.change with
            | .rules (.cast (.targeted oid rawTargets _ _)) =>
              match liveMeta.find? (·.1 == oid) with
              | some (_, actor, isAb, isAct, isBak) =>
                if kindMatches isAb isAct isBak && rawTargets.contains (.permanent targetId) &&
                    post.matchTriggerPlayerFilter src srcCtrl byCtrl actor (matchCtx? := matchCtx?) then
                  return true
              | none =>
                stagedTargets := stagedTargets.push (oid, rawTargets)
            | .rules (.cast (.spellCast spellSnap caster _)) =>
              if !(spellSnap.name.isEmpty && !spellSnap.faceDown) then
                if let some sid := spellSnap.id then
                  liveMeta := liveMeta.filter (·.1 != sid)
                  liveMeta := liveMeta.push (sid, caster, false, false, false)
                  if stagedTargets.any (fun (k, ts) => k == sid && ts.contains (.permanent targetId)) then
                    if kindMatches false false false &&
                        post.matchTriggerPlayerFilter src srcCtrl byCtrl caster (matchCtx? := matchCtx?) then
                      return true
            | .rules (.cast (.abilityActivated abilityId _ ctrl (.nonMana ..))) =>
              liveMeta := liveMeta.filter (·.1 != abilityId)
              liveMeta := liveMeta.push (abilityId, ctrl, true, true, false)
              if stagedTargets.any (fun (k, ts) => k == abilityId && ts.contains (.permanent targetId)) then
                if kindMatches true true false &&
                    post.matchTriggerPlayerFilter src srcCtrl byCtrl ctrl (matchCtx? := matchCtx?) then
                  return true
            | .rules (.triggerQueue (.putOnStack stackObj _ ctrl _)) =>
              let isBak := (post.findObject? stackObj).any (fun o => o.triggeredAbility.any (·.isBackup))
              liveMeta := liveMeta.filter (·.1 != stackObj)
              liveMeta := liveMeta.push (stackObj, ctrl, true, false, isBak)
            | .rules (.stackObject (.copied origId copySnap ctrl)) =>
              if let some cid := copySnap.id then
                let isAb := copySnap.types.isEmpty && !copySnap.faceDown
                let isBak := (post.findObject? cid).any (fun o => o.triggeredAbility.any (·.isBackup)) ||
                  (liveMeta.find? (·.1 == origId)).any (fun (_, _, _, _, b) => b)
                liveMeta := liveMeta.filter (·.1 != cid)
                liveMeta := liveMeta.push (cid, ctrl, isAb, false, isBak)
            | _ => pure ()
        return false
      match extractTargetingInfo pre post e with
      | some (actor, causeObj?, isAbility, activeTgts, permTgts) =>
        let kindOk :=
          match srcKind with
          | .spellOrAbility => true
          | .spell => !isAbility
          | .ability => isAbility
          | .activatedAbility =>
            isAbility &&
              match e.change with
              | .rules (.cast (.abilityActivated ..)) => true
              | _ => causeObj?.any (fun o => o.abilityEffect.isSome && o.triggeredAbility.isNone && !o.isReflexive)
          | .backupAbility =>
            isAbility && causeObj?.any (fun o => o.triggeredAbility.any (·.isBackup))
        if kindOk && post.matchTriggerPlayerFilter src srcCtrl byCtrl actor (matchCtx? := matchCtx?) then
          match subjFilter with
          | .playerOrPermanent =>
            let isPlayerOrPerm (t : Target) : Bool :=
              match t with
              | .player pid => post.stillInGame pid
              | .permanent oid => (post.findObject? oid).any (·.isOnBattlefield)
              | _ => false
            if activeTgts.any isPlayerOrPerm then
              hits := hits.push {
                eventIdx := eIdx, cause := causeObj?, causeController := some actor,
                groupPlayer? := some actor }
          | .object pred =>
            let batchStart := post.events.size - batch.size
            let fullTgts : Array Target :=
              match causeObj?.bind (fun co => post.stackEntry? co.id) with
              | some se => se.targets
              | none => activeTgts
            for o in permTgts do
              let onlyOk := !onlyTarget || (!fullTgts.isEmpty && fullTgts.all (· == .permanent o.id))
              if onlyOk && post.evalTriggerPred src srcCtrl o pred (matchCtx? := matchCtx?) then
                let firstOk :=
                  !firstTimeEachTurn ||
                    (!hits.any (fun h => h.groupSourceId? == some o.id) &&
                      !alreadyTargeted o.id (batchStart + eIdx))
                if firstOk then
                  hits := hits.push {
                    eventIdx := eIdx, cause := if preferSpellCause && causeObj?.isSome then causeObj? else some o,
                    causeController := some actor,
                    groupSourceId? := some o.id }
      | none => pure ()
    | _ => pure ()
  return hits

/-- Pattern family 6: player actions, step beginnings, stack-object resolutions,
and ability-triggers-ability (CR 500 / 603.1 / 603.3b / 603.10f). -/
@[noinline] def matchStepAndMiscPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (pat : TriggerPattern) (matchCtx? : Option TriggerMatchCtx := none) :
    Array TriggerMatchPayload := Id.run do
  let mut hits : Array TriggerMatchPayload := #[]
  for eIdx in [0:batch.size] do
    let some e := batch[eIdx]? | continue
    match pat, e.change with
    | .playerAction who act duringYourTurn firstTimeEachTurn, ch =>
      let matchesAct (eCh : GameChange) (p : PlayerId) : Bool :=
        match act, eCh with
        | .scry, .rules (.player (.scried q _ _ _ asked)) => q == p && asked > 0
        | .scryToBottom, .rules (.player (.scried q _ bottom _ _)) => q == p && !bottom.isEmpty
        | .surveil, .rules (.player (.surveilled q _ _ _ asked)) => q == p && asked > 0
        | .investigate, .rules (.player (.investigated q)) => q == p
        | .winClash, .rules (.player (.wonClash q)) => q == p
        | .discover, .rules (.player (.discovered q _)) => q == p
        | .proliferate, .rules (.player (.proliferated q _ _)) => q == p
        | .timeTravel, .rules (.player (.timeTraveled q _ _)) => q == p
        | .ringTempts, .rules (.player (.ringTempted q _ _)) => q == p
        | .chooseRingBearer, .rules (.player (.ringTempted q (some _) _)) => q == p
        | .manaAdded, .rules (.player (.manaAdded q units)) => q == p && !units.isEmpty
        | .faceDilemma, .rules (.player (.facedDilemma q)) => q == p
        | .randomAction, .rules (.player (.randomAction q)) => q == p
        | .searchOwnLibrary, .rules (.player (.searched q libOwner _)) => q == p && q == libOwner
        | .commitCrime, .rules (.player (.committedCrime q)) => q == p
        | .losesGame, .rules (.player (.lost q _)) => q == p
        | .becomesMonarch, .rules (.player (.becameMonarch q _)) => q == p
        | .winCoinFlip, .rules (.player (.coinFlipped q _ (some true))) => q == p
        | .manifestDread, .rules (.player (.manifestedDread q _ _)) => q == p
        | .expend n, .rules (.player (.expended q prev new)) => q == p && prev < n && n <= new
        | .forage, .rules (.player (.foraged q)) => q == p
        | .collectEvidence, .rules (.player (.collectedEvidence q)) => q == p
        | .giveGift, .rules (.player (.gaveGift q _)) => q == p
        | .finishVoting, .rules (.player (.finishedVoting votes)) =>
          votes.any (fun (v, _) => v == p)
        | _, _ => false
      let firstTimeOk (p : PlayerId) : Bool :=
        if !firstTimeEachTurn then true
        else
          let (lo, hi) := pre.turnEventRange pre.turnNumber
          let hadPre := GameEvent.anyTurnRange pre.events pre.turnNumber (fun ev => matchesAct ev.change p) lo hi
          let hadEarlierInBatch := (batch.extract 0 eIdx).any fun ev => matchesAct ev.change p
          !hadPre && !hadEarlierInBatch
      if !duringYourTurn || post.isOnActiveTeam srcCtrl then
        match act, ch with
        | .scry, .rules (.player (.scried p _ _ lookedAt _)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push {
              eventIdx := eIdx, causeController := some p,
              lastKnownPower := some (Int.ofNat lookedAt), groupPlayer? := some p }
        | .scryToBottom, .rules (.player (.scried p _ bottom _ _)) =>
          if !bottom.isEmpty && post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push {
              eventIdx := eIdx, causeController := some p,
              lastKnownPower := some (Int.ofNat bottom.size), groupPlayer? := some p }
        | .surveil, .rules (.player (.surveilled p _ _ _ _)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .investigate, .rules (.player (.investigated p)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .winClash, .rules (.player (.wonClash p)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .discover, .rules (.player (.discovered p val)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push {
              eventIdx := eIdx, causeController := some p,
              lastKnownPower := some (Int.ofNat val), groupPlayer? := some p }
        | .proliferate, .rules (.player (.proliferated p _ _)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .timeTravel, .rules (.player (.timeTraveled p _ _)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .ringTempts, .rules (.player (.ringTempted p bearer? _)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            let bObj? := bearer?.bind post.findObject?
            hits := hits.push {
              eventIdx := eIdx, cause := bObj?, causeController := some p, groupPlayer? := some p }
        | .chooseRingBearer, .rules (.player (.ringTempted p (some bid) _)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            let bObj? := post.findObject? bid
            hits := hits.push {
              eventIdx := eIdx, cause := bObj?, causeController := some p, groupPlayer? := some p }
        | .manaAdded, .rules (.player (.manaAdded p units)) =>
          if !units.isEmpty && post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .faceDilemma, .rules (.player (.facedDilemma p)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .randomAction, .rules (.player (.randomAction p)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .searchOwnLibrary, .rules (.player (.searched p libOwner _)) =>
          if p == libOwner && post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .commitCrime, .rules (.player (.committedCrime p)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .losesGame, .rules (.player (.lost p _)) =>
          -- CR 603.10f: look-back on `pre` where the losing player is still in the game.
          if pre.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .becomesMonarch, .rules (.player (.becameMonarch p _)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .winCoinFlip, .rules (.player (.coinFlipped p _ (some true))) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .manifestDread, .rules (.player (.manifestedDread p _ gyId?)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            let gyObj? := gyId?.bind post.findObject?
            let gyIds := match gyId? with | some gid => #[gid] | none => #[]
            hits := hits.push { eventIdx := eIdx, cause := gyObj?, causeIds := gyIds, causeController := some p, groupPlayer? := some p }
        | .expend n, .rules (.player (.expended p prev new)) =>
          if prev < n && n <= new && post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .forage, .rules (.player (.foraged p)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .collectEvidence, .rules (.player (.collectedEvidence p)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .giveGift, .rules (.player (.gaveGift p _)) =>
          if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) && firstTimeOk p then
            hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
        | .finishVoting, .rules (.player (.finishedVoting votes)) =>
          if !votes.isEmpty &&
              votes.any (fun (v, _) => post.matchTriggerPlayerFilter src srcCtrl who v (matchCtx? := matchCtx?)) then
            let voters : Array PlayerId := votes.foldl (fun acc (v, _) => if acc.contains v then acc else acc.push v) #[]
            hits := hits.push {
              eventIdx := eIdx
              causeController := voters[0]?
              causePlayers := voters
              causeVotes := votes }
        | _, _ => pure ()
    | .bend who kinds, .rules (.player (.bent p k)) =>
      if kinds.contains k && post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
        hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
    | .rollDie who minRes, .rules (.player (.dieRolled p _ result)) =>
      if result ≥ minRes && post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
        hits := hits.push {
          eventIdx := eIdx, causeController := some p,
          lastKnownPower := some (Int.ofNat result), groupPlayer? := some p }
    | .stepBegins step whoseTurn firstOnly firstOfGame, .rules (.turn (.stepBegan evStep ap)) =>
      if evStep == step then
        let seatOk : Bool :=
          match step with
          | .upkeep | .draw | .precombatMain => post.isSharedTurnFirstSeat
          | .beginningOfCombat =>
            let isExtraCombat :=
              (post.events.reverse.findSome? fun ev =>
                match ev.change with
                | .rules (.turn (.phaseEnded .combat)) => some true
                | .rules (.turn (.turnBegan _ _)) => some false
                | _ => none).getD false
            post.isSharedTurnFirstSeat || isExtraCombat
          | .postcombatMain =>
            let (lo, hi) := post.turnEventRange post.turnNumber
            let postMainCount :=
              GameEvent.foldTurnRange post.events post.turnNumber 0 (fun n ev =>
                match ev.change with
                | .rules (.turn (.stepBegan .postcombatMain _)) => n + 1
                | _ => n) lo hi
            post.isSharedTurnFirstSeat && postMainCount == 1
          | .end => post.isSharedTurnFinalSeat
          | _ => true
        let firstOk : Bool :=
          (!firstOnly ||
            let (lo, hi) := post.turnEventRange post.turnNumber
            let stepCount :=
              GameEvent.foldTurnRange post.events post.turnNumber 0 (fun n ev =>
                match ev.change with
                | .rules (.turn (.stepBegan s _)) => if s == step then n + 1 else n
                | _ => n) lo hi
            stepCount == 1) &&
          (!firstOfGame ||
            let gameStepCount := post.currentGameEvents.foldl (fun n ev =>
              match ev.change with
              | .rules (.turn (.stepBegan s _)) => if s == step then n + 1 else n
              | _ => n) 0
            gameStepCount == 1)
        if seatOk && firstOk then
          let ownerOk : Bool :=
            match whoseTurn with
            | .player pf =>
              (post.teamMembers ap).any fun m =>
                post.stillInGame m && post.matchTriggerPlayerFilter src srcCtrl pf m (matchCtx? := matchCtx?)
            | .controllerOf oe =>
              let objs := post.evalStaticObjsFull src srcCtrl oe (matchCtx? := matchCtx?)
              objs.any fun host =>
                (post.teamMembers ap).any fun m => post.stillInGame m && post.controlledBy host m
            | .enchantedPlayer =>
              src.attachedToPlayer.any fun ep =>
                (post.teamMembers ap).any fun m => post.stillInGame m && m == ep
          if ownerOk then
            hits := hits.push { eventIdx := eIdx, causeController := some ap, groupPlayer? := some ap }
    | .stackObjectResolves pred, .rules (.stackObject (.resolved obj nth _ _)) =>
      if nth == 0 && obj.types.isEmpty && obj.hasSubtype .saga &&
          post.evalTriggerPred src srcCtrl (lkiEventObjectAsGameObject obj) pred (matchCtx? := matchCtx?) then
        hits := hits.push {
          eventIdx := eIdx, cause := some (lkiEventObjectAsGameObject obj),
          causeController := obj.controller, groupSourceId? := obj.id }
    | .abilityTriggers sourcePred true, .rules (.triggerQueue (.putOnStack stackObjId srcSnap _ spec)) =>
      if spec.causedByAttack then
        let tSrc := findTriggerEventObj post srcSnap
        if post.evalTriggerPred src srcCtrl tSrc sourcePred (matchCtx? := matchCtx?) then
          let causeObj := (post.findObject? stackObjId).getD tSrc
          hits := hits.push {
            eventIdx := eIdx, cause := some causeObj, causeController := srcSnap.controller,
            groupSourceId? := some stackObjId }
    | .abilityTriggers sourcePred false, .rules (.triggerQueue (.triggered srcSnap _ _ _ _)) =>
      let tSrc := findTriggerEventObj post srcSnap
      if post.evalTriggerPred src srcCtrl tSrc sourcePred (matchCtx? := matchCtx?) then
        hits := hits.push {
          eventIdx := eIdx, cause := some tSrc, causeController := srcSnap.controller,
          groupSourceId? := some tSrc.id }
    | _, _ => pure ()
  return hits

/-- Dispatch one atomic (non-`.or`, non-`.whenCond`) `TriggerPattern` over `batch`,
applying `ab.grouping` for families that do not self-aggregate. -/
@[noinline] def matchAtomicPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (pat : TriggerPattern)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) : Array TriggerMatchPayload :=
  match pat with
  | .zoneChange .. | .createTokens .. | .sacrifice ..
  | .drawCard .. | .discard .. | .spellCountered .. | .playLand .. | .championed .. | .hauntedCreatureDies | .entersViaEscapeReplacement =>
    applyBatchGrouping ab.grouping
      (matchZoneAndResourcePattern pre post batch board src srcCtrl ab.grouping pat ab.limit matchCtx?)
      (countHitsIntoLk := triggerUsesEventAmount ab)
  | .becomesTapped .. | .saddlesOrCrews .. | .becomesUntapped .. | .transformsInto .. | .exerts .. | .connives .. | .explores .. | .evolves .. | .trains .. | .mentors .. | .mutates .. | .exploits .. | .phasesOut .. | .phasesIn ..
  | .becomesAttached .. | .becomesUnattached .. | .becomesPlotted .. | .becomesDesignation .. | .controlLost .. | .putCounters .. | .getPlayerCounters .. | .lastCounterRemoved .. =>
    let rawHits :=
      matchPermanentStatePattern pre post batch board src srcCtrl ab pat controlLostList
        (countIntoLk := triggerUsesEventAmount ab) (matchCtx? := matchCtx?)
    match pat with
    | .putCounters _ _ _ true =>
      -- All Will Be One: `"Whenever you put one or more counters on a permanent or player"` —
      -- group simultaneously placed counters per recipient permanent and per recipient player
      -- (combining simultaneous Toxic/Infect placements on the same player into one trigger).
      if ab.grouping == .oncePerBatch then
        let permHits := rawHits.filter (·.groupSourceId?.isSome)
        let playerHits := rawHits.filter (·.groupSourceId?.isNone)
        applyBatchGrouping .perSourceInBatch permHits ++
          applyBatchGrouping .perPlayerInBatch playerHits
      else applyBatchGrouping ab.grouping rawHits
    | _ => applyBatchGrouping ab.grouping rawHits (countHitsIntoLk := triggerUsesEventAmount ab)
  | .attacks .. | .attacksWithGreaterPower .. | .attackersUnblocked .. | .blocks .. | .blocksCreature .. | .becomesBlocked .. | .becomesBlockedBy .. =>
    -- `.attacks` already implements `.perPlayerInBatch` / `.oncePerBatch` / `.perOccurrence`.
    match pat with
    | .attacks .. =>
      matchCombatPattern post batch src srcCtrl ab.grouping pat
        (countIntoLk := triggerUsesEventAmount ab) (matchCtx? := matchCtx?)
    | .attackersUnblocked .. =>
      -- Coveted Jewel (2HG ruling): triggers once per distinct attacking player with unblocked attackers.
      let effGrouping := if ab.grouping == .oncePerBatch then .perPlayerInBatch else ab.grouping
      applyBatchGrouping effGrouping (matchCombatPattern post batch src srcCtrl effGrouping pat (matchCtx? := matchCtx?))
    | _ => applyBatchGrouping ab.grouping (matchCombatPattern post batch src srcCtrl ab.grouping pat (matchCtx? := matchCtx?))
  | .damageDealt .. | .gainLife .. | .loseLife .. =>
    -- `.damageDealt` already implements `.oncePerBatch` / `.perPlayerInBatch` / `.perSourceInBatch` with summed amounts.
    match pat with
    | .damageDealt .. => matchDamageAndLifePattern pre post batch src srcCtrl ab.grouping pat ab.limit matchCtx?
    | _ => applyBatchGrouping ab.grouping (matchDamageAndLifePattern pre post batch src srcCtrl ab.grouping pat ab.limit matchCtx?)
  | .excessDamageDealt srcPred recFilter noncombatOnly =>
    let rawHits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.damage (.dealt pkts)) := e.change then
          for pkt in pkts do
            if pkt.excess > 0 && (!noncombatOnly || !pkt.combat) then
              let srcOk := srcPred == .anyObject ||
                post.evalTriggerPred src srcCtrl (Game.lkiEventObjectAsGameObject pkt.source) srcPred (matchCtx? := matchCtx?)
              if srcOk then
                match pkt.recipient, recFilter with
                | .permanent eo, .any =>
                  let rObj := findTriggerEventObj post eo
                  out := out.push {
                    eventIdx := ei, cause := some rObj,
                    causeController := (post.controllerOf rObj).orElse (fun _ => eo.controller),
                    lastKnownPower := some (Int.ofNat pkt.excess),
                    groupSourceId? := some rObj.id }
                | .permanent eo, .object of | .permanent eo, .playerOrObject _ of =>
                  let rObj := findTriggerEventObj post eo
                  if post.evalTriggerPred src srcCtrl rObj of.pred (matchCtx? := matchCtx?) then
                    out := out.push {
                      eventIdx := ei, cause := some rObj,
                      causeController := (post.controllerOf rObj).orElse (fun _ => eo.controller),
                      lastKnownPower := some (Int.ofNat pkt.excess),
                      groupSourceId? := some rObj.id }
                | _, _ => pure ()
      return out
    applyBatchGrouping ab.grouping rawHits (countHitsIntoLk := triggerUsesEventAmount ab)
  | .exiledWhileActivating subj fromZ costKind =>
    let rawHits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.permanent (.exiledWhileActivating before fromZone ck actP)) := e.change then
          let zoneOk :=
            match fromZ with
            | .any => true
            | .inZones zs => zs.zones.contains fromZone.kind
            | .notIn zk => fromZone.kind != zk
          if ck == costKind && actP == srcCtrl && zoneOk && !before.phasedOut then
            let beforeObj := findTriggerEventObj pre before
            let subjOk :=
              if subj == .sameAs .this then before.id == some src.id
              else pre.evalTriggerPred src srcCtrl beforeObj subj (matchCtx? := matchCtx?)
            if subjOk then
              out := out.push {
                eventIdx := ei, cause := some beforeObj,
                causeController := (pre.controllerOf beforeObj).orElse (fun _ => before.controller),
                groupSourceId? := some beforeObj.id }
      return out
    applyBatchGrouping ab.grouping rawHits
  | .castSpell .. | .copySpell .. | .activateAbility .. | .becomesTarget .. =>
    applyBatchGrouping ab.grouping
      (matchCastAndTargetPattern pre post batch src srcCtrl pat ab.limit matchCtx?
        (preferSpellCause := triggerTargetsSpellCause ab) (isManaAbility := ab.isManaAbility))
  | .playerAction .. | .bend .. | .rollDie .. | .stepBegins .. | .stackObjectResolves .. | .abilityTriggers .. =>
    applyBatchGrouping ab.grouping
      (matchStepAndMiscPattern pre post batch src srcCtrl pat matchCtx?)
  | .counterRemoved remover? kind? subj =>
    let rawHits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.permanent (.counters (.object eo) kind (.removed n) actor?)) := e.change then
          if n > 0 && kind?.all (· == kind) then
            let effActor? := actor?.orElse (fun _ => e.cause?.bind EventCause.actor?) |>.orElse (fun _ => eo.controller.orElse (fun _ => some eo.owner))
            let removerOk := remover?.all fun pf =>
              effActor?.any (post.matchTriggerPlayerFilter src srcCtrl pf · (matchCtx? := matchCtx?))
            if removerOk then
              let obj := findTriggerEventObj post eo
              let subjOk :=
                if subj == .sameAs .this then eo.id == some src.id
                else post.evalTriggerPred src srcCtrl obj subj (matchCtx? := matchCtx?)
              if subjOk then
                let hitCount := if ab.grouping == .perOccurrence then n else 1
                let perHitAmt := if ab.grouping == .perOccurrence then 1 else n
                for _ in [0:hitCount] do
                  out := out.push {
                    eventIdx := ei
                    cause := some obj
                    causeController := effActor?
                    lastKnownPower := some (Int.ofNat perHitAmt)
                    groupSourceId? := eo.id
                  }
      return out
    applyBatchGrouping ab.grouping rawHits
  | .damagePrevented recFilter =>
    let rawHits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.damage (.prevented _ rec amt)) := e.change then
          if amt > 0 then
            let recOk : Bool :=
              match recFilter, rec with
              | .any, _ => true
              | .player pf, .player pid =>
                post.matchTriggerPlayerFilter src srcCtrl pf pid (matchCtx? := matchCtx?)
              | .object f, .permanent eo | .object f, .battle eo =>
                post.evalTriggerPred src srcCtrl (findTriggerEventObj post eo) f.pred (matchCtx? := matchCtx?)
              | .playerOrObject pf _, .player pid =>
                post.matchTriggerPlayerFilter src srcCtrl pf pid (matchCtx? := matchCtx?)
              | .playerOrObject _ f, .permanent eo | .playerOrObject _ f, .battle eo =>
                post.evalTriggerPred src srcCtrl (findTriggerEventObj post eo) f.pred (matchCtx? := matchCtx?)
              | _, _ => false
            if recOk then
              let causeObj? := match rec with
                | .permanent eo | .battle eo => some (findTriggerEventObj post eo)
                | .player _ => none
              let causeCtrl? := match rec with
                | .player pid => some pid
                | .permanent eo | .battle eo => eo.controller
              out := out.push {
                eventIdx := ei
                cause := causeObj?
                causeController := causeCtrl?
                lastKnownPower := some (Int.ofNat amt)
                groupPlayer? := match rec with | .player pid => some pid | _ => none
              }
      return out
    applyBatchGrouping ab.grouping rawHits
  | .turnedFaceUp subjPred actor? =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.permanent (.turnedFaceUp eo chosenX)) := e.change then
          let obj := findTriggerEventObj post eo
          let matchesSubj :=
            if subjPred == .sameAs .this then eo.id == some src.id
            else post.evalTriggerPred src srcCtrl obj subjPred (matchCtx? := matchCtx?)
          let effActor? := (e.cause?.bind EventCause.actor?).orElse (fun _ => eo.controller.orElse (fun _ => post.controllerOf obj))
          let actorOk :=
            match actor? with
            | none => true
            | some pf =>
              effActor?.any (post.matchTriggerPlayerFilter src srcCtrl pf · (matchCtx? := matchCtx?))
          if matchesSubj && actorOk then
            out := out.push {
              eventIdx := ei
              cause := some obj
              causeController := effActor?
              lastKnownPower := if chosenX > 0 then some (Int.ofNat chosenX) else none
              groupSourceId? := eo.id
            }
      return out
    applyBatchGrouping ab.grouping hits
  | .unlockThisDoor =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.permanent (.doorChanged eo rightDoor true _ evActor?)) := e.change then
          if eo.id == some src.id then
            let full := post.copiableValues src
            let doorHasAb : Bool :=
              if full.isRoomCard then
                match full.roomDoorCardDef? rightDoor with
                | some doorCard =>
                  let tcs := post.evalLayer3 src
                  let doorTrigs :=
                    if tcs.isEmpty then doorCard.triggeredAbilities
                    else doorCard.triggeredAbilities.map (TextChange.applyTriggeredAbility tcs)
                  doorTrigs.contains ab
                | none => false
              else true
            if doorHasAb then
              let obj := findTriggerEventObj post eo
              out := out.push {
                eventIdx := ei
                cause := some obj
                causeController := evActor?.orElse (fun _ => eo.controller.orElse (fun _ => post.controllerOf obj))
                groupSourceId? := eo.id
              }
      return out
    applyBatchGrouping ab.grouping hits
  | .fullyUnlockRoom who =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.permanent (.doorChanged eo _ true true evActor?)) := e.change then
          let obj := findTriggerEventObj post eo
          let effActor? := evActor?.orElse (fun _ => eo.controller.orElse (fun _ => post.controllerOf obj))
          if effActor?.any (post.matchTriggerPlayerFilter src srcCtrl who · (matchCtx? := matchCtx?)) then
            out := out.push {
              eventIdx := ei
              cause := some obj
              causeController := effActor?
              groupSourceId? := eo.id
            }
      return out
    applyBatchGrouping ab.grouping hits
  | .attacksInBand ctrlFilter minCreatures =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.combat (.attackersDeclared atkP decls)) := e.change then
          if post.matchTriggerPlayerFilter src srcCtrl ctrlFilter atkP (matchCtx? := matchCtx?) then
            let mut groups : Array (Nat × Array ObjectId) := #[]
            for (eo, _) in decls do
              if let some oid := eo.id then
                if let some obj := post.findObject? oid then
                  if let some bg := obj.status.bandingGroup then
                    match groups.findIdx? (·.1 == bg) with
                    | some idx =>
                      if hidx : idx < groups.size then
                        let (k, ids) := groups[idx]
                        groups := groups.set idx (k, ids.push oid) hidx
                    | none => groups := groups.push (bg, #[oid])
            for (_, ids) in groups do
              if ids.size ≥ minCreatures then
                out := out.push {
                  eventIdx := ei
                  cause := ids[0]?.bind post.findObject?
                  causeIds := ids
                  causeController := some atkP
                  lastKnownPower := some (Int.ofNat ids.size)
                  groupPlayer? := some atkP
                }
      return out
    applyBatchGrouping ab.grouping hits
  | .paysTax payerFilter srcCtrlFilter =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.player (.manaSpent payer units forObj?)) := e.change then
          if !units.isEmpty && post.matchTriggerPlayerFilter src srcCtrl payerFilter payer (matchCtx? := matchCtx?) then
            let taxSourceObj? := forObj?.bind post.findObject?
            let taxSourceOk :=
              match taxSourceObj? with
              | some obj =>
                match post.controllerOf obj with
                | some c => c != payer && post.matchTriggerPlayerFilter src srcCtrl srcCtrlFilter c (matchCtx? := matchCtx?)
                | none => false
              | none => false
            if taxSourceOk then
              out := out.push {
                eventIdx := ei
                cause := taxSourceObj?
                causeController := some payer
                lastKnownPower := some (Int.ofNat units.size)
                groupPlayer? := some payer
              }
      return out
    applyBatchGrouping ab.grouping hits
  | .playLandOrCastSpell whoFilter cardPred =>
    let landHits := matchZoneAndResourcePattern pre post batch board src srcCtrl ab.grouping
      (.playLand whoFilter cardPred) ab.limit matchCtx?
    let castHits := matchCastAndTargetPattern pre post batch src srcCtrl
      (.castSpell whoFilter cardPred) ab.limit matchCtx? (preferSpellCause := triggerTargetsSpellCause ab)
    applyBatchGrouping ab.grouping (landHits ++ castHits)
  | .setSchemeInMotion thisScheme nonOngoingOnly =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.player (.schemeSetInMotion actor sid isOngoing)) := e.change then
          if actor == srcCtrl then
            let schemeOk :=
              if thisScheme then sid == src.id
              else if nonOngoingOnly then !isOngoing
              else true
            if schemeOk then
              out := out.push {
                eventIdx := ei
                cause := post.findObject? sid
                causeController := some actor
                groupSourceId? := some sid
              }
      return out
    applyBatchGrouping ab.grouping hits
  | .planeswalkToThis =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.player (.planeswalked actor toPlane? _ extraTo)) := e.change then
          if toPlane? == some src.id || extraTo.contains src.id then
            out := out.push {
              eventIdx := ei
              cause := post.findObject? src.id
              causeController := some actor
              groupSourceId? := some src.id
            }
      return out
    applyBatchGrouping ab.grouping hits
  | .planeswalkAwayFromThis =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.player (.planeswalked actor _ fromIds _)) := e.change then
          if fromIds.contains src.id then
            out := out.push {
              eventIdx := ei
              cause := pre.findObject? src.id
              causeController := some actor
              groupSourceId? := some src.id
            }
      return out
    applyBatchGrouping ab.grouping hits
  | .planeswalk =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.player (.planeswalked actor toPlane? _ _)) := e.change then
          out := out.push {
            eventIdx := ei
            cause := toPlane?.bind post.findObject?
            causeController := some actor
            groupPlayer? := some actor
          }
      return out
    applyBatchGrouping ab.grouping hits
  | .chaosEnsues =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.player (.chaosEnsued actor onlyPlaneId?)) := e.change then
          if onlyPlaneId?.all (· == src.id) then
            out := out.push {
              eventIdx := ei
              cause := some src
              causeController := some actor
              groupPlayer? := some actor
            }
      return out
    applyBatchGrouping ab.grouping hits
  | .encounterThis =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.player (.encounteredPhenomenon actor phenId)) := e.change then
          if phenId == src.id then
            out := out.push {
              eventIdx := ei
              cause := post.findObject? phenId
              causeController := some actor
              groupSourceId? := some phenId
            }
      return out
    applyBatchGrouping ab.grouping hits
  | .rollPlanarDie who blankOnly =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.player (.rolledPlanarDie actor outcome)) := e.change then
          if (!blankOnly || outcome == 0) &&
              post.matchTriggerPlayerFilter src srcCtrl who actor (matchCtx? := matchCtx?) then
            out := out.push {
              eventIdx := ei
              causeController := some actor
              groupPlayer? := some actor
            }
      return out
    applyBatchGrouping ab.grouping hits
  | .gainCardAdvantage whoFilter =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.stackObject (.resolved spellSnap)) := e.change then
          if let some ctrl := spellSnap.controller then
            if post.matchTriggerPlayerFilter src srcCtrl whoFilter ctrl (matchCtx? := matchCtx?) then
              let drawnOrAdded := batch.foldl (fun (acc : Nat) (ev : GameEvent) =>
                match ev.change with
                | .rules (.zone (.moved _ _ _ (.hand p) ..)) => if p == ctrl then acc + 1 else acc
                | _ => acc) 0
              if drawnOrAdded ≥ 2 then
                out := out.push {
                  eventIdx := ei
                  cause := some (findTriggerEventObj post spellSnap)
                  causeController := some ctrl
                  lastKnownPower := some (Int.ofNat drawnOrAdded)
                  groupPlayer? := some ctrl
                }
      return out
    applyBatchGrouping ab.grouping hits
  | .enchantedZoneCardMove =>
    let hits : Array TriggerMatchPayload := Id.run do
      let mut out : Array TriggerMatchPayload := #[]
      for h : ei in [0:batch.size] do
        let e := batch[ei]
        if let .rules (.zone (.moved _ after fromZ toZ ..)) := e.change then
          if fromZ != toZ then
            let matchesZone :=
              match src.attachedToPlayer with
              | some p => fromZ.owner? == some p || toZ.owner? == some p
              | none => true
            if matchesZone then
              out := out.push {
                eventIdx := ei
                cause := some (findTriggerEventObj post after)
                groupSourceId? := after.id
              }
      return out
    applyBatchGrouping ab.grouping hits
  | .whenCond .. | .or .. | .stateCondition _ => #[]

end Game
end Mtg.Engine
