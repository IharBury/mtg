import Mtg.Engine.Game.Casting
import Mtg.Engine.Game.Entering
import Mtg.Engine.Game.Library

/-!
# Resolution choices

Choices made while resolving: sacrifice choices, lifetime modal choices
(Alliance, Gollum), and card-specific helpers such as beholding a
quality, Riddles in the Dark, The Black Gate, and Gríma's exile.
-/

namespace Mtg.Engine
namespace Game

/-- Whether `sac` is a legal “another creature or artifact” sacrifice for `sourceId`. -/
def canSacrificeAsCreatureOrArtifact (g : Game) (p : PlayerId) (sourceId : ObjectId)
    (sac : GameObject) : Bool :=
  (g.sacrificeCreatureOrArtifactChoices p sourceId).any (·.id == sac.id)

/-- Modes in `all` that have not yet been chosen. -/
def unusedModes (chosen : Array Nat) (all : Array Nat := #[0, 1, 2]) : Array Nat :=
  all.filter (fun m => !chosen.contains m)

/-- Behold a quality: choose a matching permanent you control or reveal a
matching card from your hand. Later zone changes do not un-behold (117). -/
def beholdQuality (g : Game) (p : PlayerId) (quality : CardSubtype)
    (cause : Option EventCause := none) : Game :=
  if !g.stillInGame p then g
  else
    let hasPerm := (g.permanentsOf p).any (fun o => g.hasSubtype o quality)
    let handMatch? :=
      (g.findPlayer? p).bind fun pl =>
        pl.hand.find? (fun id =>
          match g.findObject? id with
          | some o => isDiscardableCard o && g.hasSubtype o quality
          | none => false)
    if hasPerm || handMatch?.isSome then
      let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
      let g := g.withBatch (some effCause) fun g =>
        let g :=
          if !hasPerm then
            match handMatch? with
            | some hid => g.record (GameEvent.revealed g.turnNumber p #[hid] (cause := some effCause))
            | none => g
          else g
        g.record (GameEvent.beheld g.turnNumber p quality (cause := effCause))
      g.logMsg s!"{g.playerName p} beholds a {quality}"
    else
      g.logMsg s!"{g.playerName p} does not behold a {quality}"

/-- The creature type `p` chooses for “choose a creature type”: the type most
common among creatures they control. -/
def chooseCreatureTypeFor (g : Game) (p : PlayerId) : CardSubtype :=
  let counts : Array (CardSubtype × Nat) :=
    (g.creaturesControlledBy p).foldl (fun acc o =>
      (g.subtypes o).foldl (fun acc t =>
        if !t.isCreatureType then acc
        else
          match acc.findIdx? (·.1 == t) with
          | some i => acc.modify i (fun (s, n) => (s, n + 1))
          | none => acc.push (t, 1)) acc) #[]
  (counts.foldl (fun best c =>
    match best with
    | none => some c
    | some b => if c.2 > b.2 then some c else best) none).map (·.1) |>.getD .human

/-- Distinct creature types currently on the battlefield. -/
def battlefieldCreatureTypes (g : Game) : Array CardSubtype :=
  g.battlefield.foldl (fun acc o =>
    if !g.isCreature o then acc
    else
      (g.subtypes o).foldl (fun acc t =>
        if t.isCreatureType && !acc.contains t then acc.push t else acc) acc) #[]

/-- Pause-safe loop discarding `ids` from `p`'s hand inside an open batch. -/
def discardHandIdsLoop (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (logEach : Bool := false) (cause : Option EventCause := none) : Game :=
  g.runMoveBatch #[] (.discard (ids.map (p, ·)) logEach) cause

/-- Pause-safe loop discarding `(p, id)` pairs across multiple players inside a
single shared open batch (CR 101.4 / 603.2c / 701.9b). -/
def discardMultiHandIdsLoop (g : Game) (remaining : Array (PlayerId × ObjectId))
    (logEach : Bool := false) (cause : Option EventCause := none) : Game :=
  g.runMoveBatch #[] (.discard remaining logEach) cause

/-- Move or put each card in `remainingIds` onto the battlefield sequentially,
pausing on `Pending.chooseReplacement` (`WorkStep.enterBattlefieldBatch`)
and running `afterPermanentEnters` (plus optional haste, entry log, or
Food-artifact log) only after all cards have finished entering. -/
def putToBattlefieldLoop (g : Game) (controller : PlayerId)
    (remainingIds : Array ObjectId)
    (enteredFromIds : Array ObjectId := #[])
    (useCardOwner : Bool := false)
    (haste : Bool := false)
    (tapped : Bool := false)
    (isLandEnters : Bool := false)
    (onlyFoodArtifact : Bool := false)
    (entryLog : PutBattlefieldEntryLog := .none)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none) : Game :=
  let _ := isLandEnters
  g.enterBattlefieldBatch controller remainingIds (enteredFromIds.map (·, ""))
    (useCardOwner := useCardOwner) (haste := haste) (tapped := tapped)
    (onlyFoodArtifact := onlyFoodArtifact) (entryLog := entryLog)
    (cause := cause) (preBattlefield := preBattlefield)

/-- Pause-safe loop exiling cards from the top of `victim`'s library face up
until an instant or sorcery card is exiled (or the library is empty), following
each moved card via `followMovedToZone?` across `Pending.chooseReplacement`
pausing and then offering to cast the exiled card or bottoming the exiled cards. -/
partial def exileUntilInstantOrSorceryLoop (g : Game) (victim controller : PlayerId)
    (cause : Option EventCause := none)
    (others : Array ObjectId := #[])
    (pendingFromId : Option ObjectId := none) : Game := Id.run do
  if g.sbaPaused then
    return g.chainWork
      (.finishPostStep (.exileUntilInstantOrSorceryLoop victim controller cause others pendingFromId))
  let mut g := g
  let mut others := others
  let mut found : Option ObjectId := none
  let mut stuck := false
  if let some fid := pendingFromId then
    if let some moved := g.followMovedToZone? fid (· == .exile) then
      g := g.logMsg s!"{g.playerName victim} exiles {g.name moved} face up"
      if g.isInstantOrSorcery moved then
        found := some moved.id
      else
        others := others.push moved.id
    else if (g.findPlayer? victim).bind (·.library.back?) == some fid then
      stuck := true
  while found.isNone && !stuck && g.stillInGame victim do
    let some top := (g.findPlayer? victim).bind (·.library.back?) | break
    let name := ((g.findObject? top).map g.name).getD ""
    let (g', _) := g.move top .exile none (cause := cause)
    g := g'
    if g.sbaPaused then
      return g.chainWork
        (.finishPostStep (.exileUntilInstantOrSorceryLoop victim controller cause others (some top)))
    if let some moved := g.followMovedToZone? top (· == .exile) then
      g := g.logMsg s!"{g.playerName victim} exiles {name} face up"
      if g.isInstantOrSorcery moved then
        found := some moved.id
      else
        others := others.push moved.id
    else if (g.findPlayer? victim).bind (·.library.back?) == some top then
      stuck := true
  match found with
  | none =>
    if !g.stillInGame victim then return g
    else
      return g.requestOrderInto others (.library victim)
        s!"{g.playerName victim} randomizes the exiled cards; they become that player's library"
        (cause := cause)
  | some instId =>
    if !g.stillInGame controller then return g
    else
      let instName := ((g.findObject? instId).map g.name).getD ""
      return g.beginResolutionChoice controller
        (.castDuringResolution {
          eligible := #[instId]
          withoutPaying := true
          acceptSingle := true
          cleanup := .bottomExiledRandom victim others
          prompt := "may cast the exiled instant or sorcery without paying its mana cost (accept), or decline" })
        s!"{g.playerName controller} may cast {instName} without paying its mana cost"

/-- Pause-safe loop moving the chosen Riddles pile to `p`'s hand before moving
the other pile to the graveyard (CR 616.1 / 704.3). -/
def applyRiddlesToHandLoop (g : Game) (p : PlayerId)
    (remainingHand toGy : Array ObjectId) : Game :=
  if remainingHand.isEmpty then
    if toGy.isEmpty then g
    else if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
      g.chainWork (.finishPostStep (.applyRiddlesToHandLoop p #[] toGy))
    else
      g.withBatch none fun g =>
        g.moveCardsToGraveyardLoop toGy
  else if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
    g.chainWork
      (.finishPostStep (.applyRiddlesToHandLoop p remainingHand toGy))
  else
    let runHand (g : Game) : Game × Bool := Id.run do
      let mut g := g
      for h : i in [0:remainingHand.size] do
        let id := remainingHand[i]'h.upper
        g := (g.move id (.hand p) none).1
        if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
          let rem := remainingHand.extract (i + 1) remainingHand.size
          if !rem.isEmpty then
            return (g.chainWork
              (.finishPostStep (.applyRiddlesToHandLoop p rem #[])), true)
          return (g, true)
      return (g, false)
    let (g1, paused) := g.withBatchReturn none fun g => runHand g
    if toGy.isEmpty then g1
    else if paused then
      g1.chainWork (.finishPostStep (.applyRiddlesToHandLoop p #[] toGy))
    else
      g1.withBatch none fun g =>
        g.moveCardsToGraveyardLoop toGy

/-- Move each card in `ids` sequentially into `.exile`, pausing via
`WorkStep.moveBatch` on `Pending.chooseReplacement` / `sbaPaused`
(CR 616.1 / 704.3). -/
def exileCardsLoop (g : Game) (ids : Array ObjectId)
    (cause : Option EventCause := none) : Game :=
  if ids.isEmpty then g
  else if ids.size > 1 && g.currentBatch.isNone && !g.sbaPaused then
    g.withBatch cause fun g => g.runMoveBatch ids .exile cause
  else
    g.runMoveBatch ids .exile cause

/-- Put one Riddles pile into `p`'s hand and the other into the graveyard.
The face-down pile is not revealed when it is the one that goes to hand. -/
def applyRiddlesPiles (g : Game) (p : PlayerId) (faceUp faceDown : Array ObjectId)
    (chooseFaceDown : Bool) (alreadyRevealed : Bool := false) : Game :=
  let g := g.logMsg
    s!"{g.playerName p} separates {faceUp.size} face-up and {faceDown.size} face-down"
  let g :=
    if !alreadyRevealed && !faceUp.isEmpty then
      let g := g.record (GameEvent.revealed g.turnNumber p faceUp
        (cause := some (g.resolvingOrRuleCause p)))
      faceUp.foldl (fun acc id =>
        match acc.findObject? id with
        | some o => acc.logMsg s!"{acc.playerName p} reveals {acc.name o}"
        | none => acc) g
    else g
  let toHand := if chooseFaceDown then faceDown else faceUp
  let toGy := if chooseFaceDown then faceUp else faceDown
  let g :=
    if chooseFaceDown then
      g.logMsg "The face-down pile is put into hand without being revealed"
    else
      g.logMsg "The face-up pile is put into hand"
  (g.withFreshTaskScope fun g => (g.applyRiddlesToHandLoop p toHand toGy, ())).1

/-- Must-attack-if-able may be declined when every legal attack would cost. -/
def mustAttackCanDeclineIfOnlyAttackCosts (onlyAttacksRequireCost : Bool) : Bool :=
  onlyAttacksRequireCost

/-- Ares and similar “attacks each combat if able” / “attacks or blocks this turn if able”
statics and continuous rules (MSH 130 / Hustle / CR 508.1d). -/
def hasAttacksIfAble (g : Game) (o : GameObject) : Bool :=
  let notYetInCombat := !(g.declaredAsAttackerThisTurn o.id || g.declaredAsBlockerThisTurn o.id)
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .gameRule (.mustAttackOrBlockIfAble oid) d =>
      oid == o.id && g.durationActive d && notYetInCombat
    | _ => false) ||
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .combat (.attacksEachCombatIfAble rs none unlessCond? _ none false) =>
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      g.ruleScopeMatches src srcCtrl o outerScope? rs &&
        !(unlessCond?.any (EvalExpr.evalCondition g env))
    | .combat (.mustAttackOrBlockIfAble rs) =>
      notYetInCombat && g.ruleScopeMatches src srcCtrl o outerScope? rs
    | _ => false

/-- Targeted must-attack requirements on `o` (CR 508.1d, e.g. Galactus, Devourer of Worlds
and Silver Surfer, Galactus's Herald). Each inner array lists the player(s) satisfying one
requirement (e.g. opponents tied for most life). -/
def requiredAttackPlayers (g : Game) (o : GameObject) : Array (Array PlayerId) := Id.run do
  let mut reqs : Array (Array PlayerId) := #[]
  for (_, eff) in g.activeEffects do
    match eff with
    | .gameRule (.mustAttackPlayer oid tgtP) d =>
      if oid == o.id && g.durationActive d then
        reqs := reqs.push #[tgtP]
    | .gameRule (.mustAttackPlayerScope ctrl scope tgtP) d =>
      if g.durationActive d && g.stillInGame tgtP && g.evalStaticPredFull o ctrl o scope.pred then
        reqs := reqs.push #[tgtP]
    | _ => pure ()
  let checkRule (src : GameObject) (srcCtrl : PlayerId) (env : EvalEnv)
      (cond? : Option Condition) (outerScope? : Option ObjectFilter)
      (r : RuleModification) : Array PlayerId :=
    match r with
    | .combat (.attacksEachCombatIfAble rs (some tgtExpr) unlessCond? _ _ _) =>
      if cond?.all (EvalExpr.evalCondition g env) &&
          g.ruleScopeMatches src srcCtrl o outerScope? rs &&
          !(unlessCond?.any (EvalExpr.evalCondition g env)) then
        (EvalExpr.evalPlayer g env tgtExpr).filter g.stillInGame
      else #[]
    | .combat (.attacksEachCombatIfAble rs none unlessCond? _ none true) =>
      if cond?.all (EvalExpr.evalCondition g env) &&
          g.ruleScopeMatches src srcCtrl o outerScope? rs &&
          !(unlessCond?.any (EvalExpr.evalCondition g env)) then
        let oCtrl := (g.controllerOf o).getD o.owner
        (g.livingOpponents oCtrl).map (·.id)
      else #[]
    | _ => #[]
  for src in g.battlefieldAndEmblems do
    let srcCtrl := (g.controllerOf src).getD src.owner
    let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? rule =>
        for r in rule.flatten do
          let ps := checkRule src srcCtrl env cond? none r
          if !ps.isEmpty then reqs := reqs.push ps
      | .continuous cond? sc mod =>
        for m in mod.flatten do
          match m with
          | .applyRule rule =>
            for r in rule.flatten do
              let ps := checkRule src srcCtrl env cond? (some sc) r
              if !ps.isEmpty then reqs := reqs.push ps
          | _ => pure ()
      | _ => pure ()
  return reqs

/-- Specific planeswalker/battle objects that `o` must attack if able (CR 508.1d,
e.g. Gideon Jura +2). -/
def requiredAttackObjects (g : Game) (o : GameObject) : Array ObjectId := Id.run do
  let mut reqs : Array ObjectId := #[]
  for (_, eff) in g.activeEffects do
    match eff with
    | .gameRule (.mustAttackObject ctrl scope tgtId) d =>
      if g.durationActive d && g.evalStaticPredFull o ctrl o scope.pred then
        reqs := reqs.push tgtId
    | _ => pure ()
  return reqs

/-- True when `o` controlled by `p` can legally attack player `targetP` without paying an attack tax. -/
def canAttackPlayerCostFree (g : Game) (o : GameObject) (p targetP : PlayerId) : Bool :=
  g.isLivingOpponentOf p targetP &&
    g.attackTaxForCreature o targetP false == 0 &&
    !g.playerCantAttackTarget p targetP &&
    !g.creatureCantAttackDest o targetP false &&
    !(g.hasFlying o && g.leftoverFlyingRestriction targetP)

/-- Every legal attack target (player or planeswalker) charges a cost to be attacked. -/
def everyAttackCosts (g : Game) (o : GameObject) : Bool :=
  match g.controllerOf o with
  | none => false
  | some p =>
    let opps := g.livingOpponents p
    !opps.isEmpty && opps.all (fun pl =>
      g.attackTaxForCreature o pl.id false > 0 &&
        !(g.permanentsOf pl.id).any (fun pw =>
          g.isPlaneswalker pw && !(g.cantAttackJace p pw) &&
            g.attackTaxForCreature o pl.id true (some pw) == 0))

/-- Whether `o` has at least one legal attack target (an opponent player or
opponent-controlled planeswalker) that does not charge an attack cost
(CR 508.1b,c,d / 506.4c). -/
def hasCostFreeLegalAttackTarget (g : Game) (o : GameObject) : Bool :=
  match g.controllerOf o with
  | none => false
  | some p =>
    let opps := g.livingOpponents p
    let flyer := g.hasFlying o
    opps.any fun pl =>
      (g.attackTaxForCreature o pl.id false == 0 &&
          !(flyer && g.leftoverFlyingRestriction pl.id) &&
          !g.playerCantAttackTarget p pl.id &&
          !g.creatureCantAttackDest o pl.id false) ||
        (g.permanentsOf pl.id).any (fun pw =>
          g.isPlaneswalker pw && !(g.cantAttackJace p pw) &&
            g.attackTaxForCreature o pl.id true (some pw) == 0 &&
            !g.playerCantAttackTarget p pl.id true &&
            !g.creatureCantAttackDest o pl.id true (some pw))

/-- True when `o` must attack this combat. Summoning sickness, being tapped,
having no legal attack target, or an unpaid attack cost means it does not have
to attack (CR 508.1d / MSH 130). -/
def mustAttackIfAble (g : Game) (o : GameObject) (attackRequiresCost := false) : Bool :=
  (g.hasAttacksIfAble o || !(g.effectiveGoadersOf o).isEmpty ||
      !(g.mustAttackOtherThanExclusionsOf o).isEmpty) && g.canAttack o &&
    g.hasCostFreeLegalAttackTarget o &&
    !mustAttackCanDeclineIfOnlyAttackCosts (attackRequiresCost || g.everyAttackCosts o)

@[noinline] private def sourceStillPayableNoSource (g : Game) (prop : ProposedSpell) : Bool :=
  (prop.sneakAttacker.all fun aid =>
    g.sneakPaid prop.spellId ||
      (g.canCastForSneak prop.caster &&
        (g.findObject? aid).any (fun a =>
          a.isOnBattlefield && g.isCreature a && g.controlledBy a prop.caster &&
            a.status.attacking && !a.status.blocked))) &&
  (prop.beamMeUpCreature.all fun cid =>
    GameEvent.beamMeUpPaid g.events prop.spellId ||
      (g.findObject? cid).any (fun c =>
        c.isOnBattlefield && g.isCreature c && g.controlledBy c prop.caster &&
          !g.cantBeBeamedUp c))

@[noinline] private def sourceStillPayableCounters (g : Game) (prop : ProposedSpell)
    (sid : ObjectId) (src : GameObject) (forObj : Option ObjectId) (sinceIdx : Nat) : Bool :=
  let chosenX := ((g.findObject? prop.spellId).bind (·.chosenX)).getD 0
  let loyaltyPayable :=
    match prop.activation.bind (·.cost.netLoyaltyDelta chosenX) with
    | none => true
    | some k =>
      prop.loyaltyPaid ||
        g.sourceCounterCostPaidFor sid forObj .loyalty (some .loyalty) sinceIdx ||
        (src.isOnBattlefield && g.controlledBy src prop.caster &&
          !g.loyaltyActivationLimitReached prop.caster src &&
          (k ≤ 0 || !g.cantPutCountersOn src .loyalty k.natAbs) &&
          (k ≥ 0 || (src.status.loyaltyCounters : Int) ≥ -k))
  let removePlusOneXPayable :=
    !prop.removePlusOneX ||
      g.sourceCounterCostPaidFor sid forObj .removeCounters (some .plusOnePlusOne) sinceIdx ||
      (src.isOnBattlefield && g.controlledBy src prop.caster &&
       !g.cantRemoveCounterFrom src .plusOnePlusOne &&
       let minNeed := if prop.activation.any (·.cost.removeOneOrMorePlusOne) then max 1 chosenX else chosenX
       src.status.plusOnePlusOne ≥ minNeed)
  let removeStoryPayable :=
    !prop.activation.any (·.cost.removeStoryCounter) ||
      g.sourceCounterCostPaidFor sid forObj .removeCounters (some .story) sinceIdx ||
      (src.isOnBattlefield && g.controlledBy src prop.caster && src.status.story > 0)
  let removeIndestructiblePayable :=
    !prop.activation.any (·.cost.removeIndestructibleCounter) ||
      g.sourceCounterCostPaidFor sid forObj .removeCounters (some .indestructible) sinceIdx ||
      (src.isOnBattlefield && g.controlledBy src prop.caster &&
       src.status.indestructibleCounters > 0)
  let removeChargePayable :=
    !prop.activation.any (·.cost.removesCounterFromSelf .charge) ||
      g.sourceCounterCostPaidFor sid forObj .removeCounters (some .charge) sinceIdx ||
      (src.isOnBattlefield && g.controlledBy src prop.caster && src.status.charge > 0)
  let removeOtherPayable :=
    prop.activation.all fun a =>
      a.cost.otherSelfCounterRemovals.all fun (k, n) =>
        g.sourceCounterCostPaidFor sid forObj .removeCounters (some k) sinceIdx ||
          (src.isOnBattlefield && g.controlledBy src prop.caster && src.status.counterCount k ≥ n)
  let putSelfCounterPayable :=
    prop.activation.all fun a =>
      match a.cost.putSelfCounterOnSource? with
      | none => true
      | some k =>
        g.sourceCounterCostPaidFor sid forObj .putCounters (some k) sinceIdx ||
          (src.isOnBattlefield && g.controlledBy src prop.caster && !g.cantPutCountersOn src k 1)
  loyaltyPayable && removePlusOneXPayable && removeStoryPayable &&
    removeIndestructiblePayable && removeChargePayable && removeOtherPayable && putSelfCounterPayable

@[noinline] private def sourceStillPayableZone (g : Game) (prop : ProposedSpell)
    (sid : ObjectId) (src : GameObject) (forObj : Option ObjectId) (sinceIdx : Nat)
    (fromGyAb fromHandAb fromExileAb fromCmdAb needsBfSource alreadySacrificedForCost : Bool) : Bool :=
  let anyPlayerAb := prop.activation.any (·.anyPlayerCanActivate)
  let oppOnlyAb := prop.activation.any (·.opponentsOnlyCanActivate)
  let ctrlOk :=
    if oppOnlyAb then (g.controllerOf src).any fun ctrl => ctrl != prop.caster && !g.areTeammates ctrl prop.caster
    else g.controlledBy src prop.caster || alreadySacrificedForCost || anyPlayerAb
  let tapNeeded := prop.tapSource && !g.sourceTappedForCost sid forObj sinceIdx
  let untapNeeded := prop.untapSource && !prop.untapSourcePaid
  let tapUntapOk :=
    if tapNeeded && untapNeeded then g.canPayBothTapAndUntapSelf src
    else if tapNeeded then !src.status.tapped
    else if untapNeeded then g.canUntapSelfForCost src
    else true
  ((src.isOnBattlefield && ctrlOk) &&
    !fromGyAb && !fromHandAb && !fromExileAb && !fromCmdAb && tapUntapOk) ||
  (fromGyAb && !fromHandAb && !fromExileAb && !fromCmdAb && !needsBfSource &&
    isDiscardableCard src &&
    src.zone == .graveyard src.owner && src.owner == prop.caster) ||
  (fromHandAb && !fromGyAb && !fromExileAb && !needsBfSource &&
    isDiscardableCard src &&
    src.zone == .hand src.owner && src.owner == prop.caster) ||
  (fromCmdAb && !fromGyAb && !fromExileAb && !needsBfSource &&
    isDiscardableCard src && (!fromHandAb || !(g.baseCard src).types.isEmpty) &&
    src.zone == .command && src.owner == prop.caster) ||
  (fromExileAb && !fromGyAb && !fromHandAb && !fromCmdAb && !needsBfSource &&
    isDiscardableCard src &&
    src.zone == .exile && src.owner == prop.caster)

/-- Whether the source of a proposed activated ability or face-up action can
still pay its source-bound costs (CR 602.2b / 606.3–606.4 / 702.37e / 734.1). -/
def sourceStillPayable (g : Game) (prop : ProposedSpell) : Bool :=
  match prop.sourceId with
  | none => sourceStillPayableNoSource g prop
  | some sid =>
    let exileSource := prop.activation.any (·.cost.exileSourceFromBattlefield)
    let sacrificeOrExileSource :=
      prop.sacrificeSource || exileSource || prop.activation.any (·.cost.sacrificeSource)
    let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD 0
    let fromGyAb := prop.activation.any (·.isFromGraveyard)
    let fromHandAb := prop.discardSource || prop.activation.any (·.isFromHand)
    let fromExileAb := prop.activation.any (·.isFromExile)
    let fromCmdAb := prop.activation.any (·.activeZones.contains .command)
    let needsBfSource :=
      prop.tapSource || prop.untapSource || sacrificeOrExileSource || prop.removePlusOneX ||
        prop.activation.any (·.needsBattlefieldSource)
    if (fromGyAb && fromHandAb) || (fromGyAb && fromExileAb) || (fromHandAb && fromExileAb) ||
        (fromCmdAb && (fromGyAb || fromExileAb)) ||
        ((fromGyAb || fromHandAb || fromExileAb || fromCmdAb) && needsBfSource) then
      false
    else
    let forObj := some prop.spellId
    let hasUnpaidBfSourceCost := g.proposedNeedsBattlefieldSource prop sinceIdx
    let alreadySacrificedForCost :=
      prop.kind == .activatedAbility &&
        !sacrificeOrExileSource && !prop.discardSource &&
        !fromGyAb && !fromHandAb && !fromExileAb && !fromCmdAb &&
        (g.sourceSacrificedForCost sid forObj sinceIdx ||
          (!hasUnpaidBfSourceCost && g.sourceRemovedByCostSince prop.caster sid sinceIdx))
    let alreadyDiscardedFromHandForCost :=
      prop.kind == .activatedAbility &&
        !sacrificeOrExileSource && !prop.discardSource &&
        !fromGyAb && !fromExileAb && !needsBfSource &&
        prop.activation.any (·.isFromHand) &&
        !prop.activation.any (·.cost.exileSourceFromHand) &&
        g.sourceDiscardedFromHandForCost sid forObj sinceIdx
    match g.findObject? sid with
    | none => alreadySacrificedForCost || alreadyDiscardedFromHandForCost
    | some src =>
      if prop.kind == .turnFaceUp then
        let unmasked := g.unmaskedCopiableValues src
        let strippedAll := (g.evalLayer6Fast src).strippedAllAbilities
        src.isOnBattlefield && g.controlledBy src prop.caster && src.status.faceDown &&
          ((!strippedAll && unmasked.morphCost?.isSome) ||
            (src.status.manifested && !src.printed.isToken && src.printed.types.contains .creature &&
              !src.printed.manaCost.symbols.isEmpty))
      else if let .unlockDoor rightDoor := prop.kind then
        src.isOnBattlefield && g.controlledBy src prop.caster && !src.status.faceDown &&
          (g.copiableValues src).isRoomCard &&
          !(if rightDoor then src.status.rightDoorUnlocked else src.status.leftDoorUnlocked)
      else if (!src.isOnBattlefield && alreadySacrificedForCost) ||
          (src.zone != .hand src.owner && alreadyDiscardedFromHandForCost) then
        true
      else
        sourceStillPayableCounters g prop sid src forObj sinceIdx &&
        sourceStillPayableZone g prop sid src forObj sinceIdx
          fromGyAb fromHandAb fromExileAb fromCmdAb needsBfSource alreadySacrificedForCost

/-- Offer `p` the optional explore choice to put the revealed top card `cardId`
of their library into their graveyard (CR 701.44a / 701.44c). -/
def offerExploreMayGraveyard (g : Game) (p : PlayerId) (cardId : ObjectId)
    (cause : Option EventCause := none) : Game :=
  if !g.stillInGame p then g
  else if (g.findPlayer? p).bind (·.library.back?) != some cardId then g
  else
    let cName := (g.findObject? cardId).map g.name |>.getD "the revealed card"
    g.beginResolutionChoice p
      (.chooseBool s!"may put {cName} into your graveyard (accept), or decline"
        (defaultAns := .decline) (kind := .exploreGraveyard cardId cause))
      s!"{g.playerName p} may put {cName} into their graveyard"

end Game
end Mtg.Engine
