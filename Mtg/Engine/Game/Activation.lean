import Mtg.Engine.Game.Trampoline

/-!
# Activating abilities (CR 602)

Activation legality — timing, zones, once-each-turn limits, boast — and
`activateAbility`.
-/

namespace Mtg.Engine
namespace Game

/-- Jace's Machinations and static `.play (.activateLoyaltyAsInstant ..)` abilities
(e.g. Teferi, Temporal Archmage's emblem) let `p` activate loyalty abilities of matching
planeswalkers any time they could cast an instant (CR 606.3). -/
def mayActivateLoyaltyAtInstantSpeed (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  (g.jaceLoyaltyAtInstantSpeed p && g.isPlaneswalker o && g.hasSubtype o .jace) ||
  g.battlefieldAndEmblems.any fun src =>
    let srcCtrl := g.you src
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (g.evalStaticCondFull src srcCtrl) &&
          match r with
          | .play (.activateLoyaltyAsInstant who pred) =>
            g.matchStaticPlayerFilterFull src srcCtrl who p &&
              g.evalStaticPredFull src srcCtrl o pred
          | _ => false

/-- Whether `p` can pay the non-mana zone/crew/boast/pick part of `o`'s activation cost. -/
def canPayActivationNonManaCost (g : Game) (p : PlayerId) (o : GameObject) (ab : ActivatedAbility)
    (grantorId? : Option ObjectId := none) : Bool :=
  let sacOrExileSrc := ab.cost.sacrificeSource || ab.cost.exileSourceFromBattlefield
  let discOrExileHandSrc := ab.cost.discardSource || ab.cost.exileSourceFromHand
  let exileGySrc := ab.cost.exileSourceFromGraveyard
  let allPicks := costPicksWithSacrificeOther (costPicksOf ab) ab.cost.sacrificeAnotherCreatureOrArtifact
  let handOk :=
    (!ab.cost.exileSourceFromHand || (o.zone == .hand o.owner && isDiscardableCard o)) &&
      (!ab.cost.discardSource || (o.zone == .hand o.owner && isDiscardableCard o)) &&
      (!ab.cost.items.contains .revealSelf || o.zone == .hand o.owner)
  let gyOk :=
    !exileGySrc || (o.zone == .graveyard o.owner && o.owner == p && isDiscardableCard o)
  let bfOk := (!ab.cost.exileSourceFromBattlefield || o.isOnBattlefield) &&
    (!ab.cost.exertsSelf || o.isOnBattlefield) &&
    (!ab.cost.sacrificeSource || !g.cantSacrificeObject p o) &&
    (!ab.cost.exileGrantor || grantorId?.any (fun gid => (g.findObject? gid).any (·.isOnBattlefield))) &&
    (!ab.cost.tapGrantor || grantorId?.any (fun gid =>
      (!ab.cost.tap || gid != o.id) &&
        (g.findObject? gid).any (fun go => go.isOnBattlefield && g.controlledBy go p && !go.status.tapped)))
  let zemoOk :=
    ab.cost.exileManaSymbols?.isNone ||
      (o.isOnBattlefield &&
        let col := TextChange.applyColor (g.evalLayer3 o) .black
        g.canPayZemoBoast p ((((g.findPlayer? p).map (·.graveyard)).getD #[]).filter (fun id =>
          (g.findObject? id).any (fun card => isDiscardableCard card && (g.colors card).contains col))) col)
  let crewOrPicksOk :=
    match ab.cost.crewPower? with
    | some n =>
      o.isOnBattlefield &&
        (g.firstPayableCrewSelection? p o.id n allPicks
          (tapSource := ab.cost.tap)
          (sacrificeOrExileSource := sacOrExileSrc)
          (discardOrExileHandSource := discOrExileHandSrc)
          (excludeSelf := crewExcludesSelf ab.cost)
          (untapSource := ab.cost.untap)).isSome
    | none =>
      allPicks.isEmpty ||
        g.costPicksPayable p (some o.id) allPicks
          (tapSource := ab.cost.tap)
          (sacrificeOrExileSource := sacOrExileSrc)
          (discardOrExileHandSource := discOrExileHandSrc)
          (exileGraveyardSource := exileGySrc)
          (untapSource := ab.cost.untap)
  let secretOk :=
    (!ab.cost.items.contains .revealSecretChoice ||
      (o.status.secretChooser == some p && o.status.chosenCreatureType.isSome)) &&
    (!ab.cost.items.contains .revealSecretPlayer ||
      (o.status.secretChooser == some p && o.status.chosenPlayer.isSome))
  handOk && gyOk && bfOk && zemoOk && crewOrPicksOk && secretOk

/-- CR 118.3: A card in hand cannot be discarded twice, both discarded and exiled from hand,
or both discarded and returned/put on a library to pay a single activation cost (for example,
`Reinforce 1—Discard this card.`, `Transmute—Discard this card.`, or
`Transmute—Exile this card from your hand.`). -/
private def validateActivationHandCostConflicts (g : Game) (o : GameObject)
    (ab : ActivatedAbility) : Except String Unit := do
  let discardSelfCount : Nat := ab.cost.items.foldl (fun acc item =>
    match item with
    | .discard (.exact 1) .self => acc + 1
    | _ => acc) 0
  if discardSelfCount > 1 then
    throw s!"{g.name o} can't be discarded more than once to pay a single cost (CR 118.3)"
  if ab.cost.discardSource && ab.cost.exileSourceFromHand then
    throw s!"{g.name o} can't be both discarded and exiled from hand to pay a single cost (CR 118.3)"
  if ab.cost.discardSource && ab.cost.items.any (fun
      | .returnToHand _ .self | .putOnLibrary _ _ .self _ => true
      | _ => false) then
    throw s!"{g.name o} can't be both discarded and moved to another zone to pay a single cost (CR 118.3)"
  if ab.cost.items.contains .revealSelf && o.zone != .hand o.owner then
    throw s!"{g.name o} must be in your hand to reveal it (CR 702.57a)"

/-- CR 118.3: A permanent on the battlefield cannot be sacrificed more than once or both
sacrificed and exiled/returned/put on a library to pay a single activation cost (for example,
`Transfigure—Sacrifice this permanent.` or `Transfigure—Exile this permanent.`). -/
private def validateActivationBattlefieldCostConflicts (g : Game) (o : GameObject)
    (ab : ActivatedAbility) : Except String Unit := do
  let sacSelfCount : Nat := ab.cost.items.foldl (fun acc item =>
    match item with
    | .sacrifice _ .self => acc + 1
    | _ => acc) 0
  if sacSelfCount > 1 then
    throw s!"{g.name o} can't be sacrificed more than once to pay a single cost (CR 118.3)"
  if ab.cost.sacrificeSource && ab.cost.exileSourceFromBattlefield then
    throw s!"{g.name o} can't be both sacrificed and exiled to pay a single cost (CR 118.3)"
  if ab.cost.sacrificeSource && ab.cost.items.any (fun
      | .returnToHand _ .self | .putOnLibrary _ _ .self _ => true
      | _ => false) then
    throw s!"{g.name o} can't be both sacrificed and moved to another zone to pay a single cost (CR 118.3)"

/-- CR 118.3: A card in a graveyard cannot be exiled more than once or both exiled and
returned/put on a library to pay a single activation cost (for example,
`Scavenge—Exile this card from your graveyard.` or `Scavenge—Return this card from your graveyard to your hand.`). -/
private def validateActivationGraveyardCostConflicts (g : Game) (o : GameObject)
    (ab : ActivatedAbility) : Except String Unit := do
  let exileSelfGyCount : Nat := ab.cost.items.foldl (fun acc item =>
    match item with
    | .exile _ zones .self _ => if zones.zones.contains .graveyard then acc + 1 else acc
    | _ => acc) 0
  if exileSelfGyCount > 1 then
    throw s!"{g.name o} can't be exiled from your graveyard more than once to pay a single cost (CR 118.3)"
  if ab.cost.exileSourceFromGraveyard && ab.cost.items.any (fun
      | .returnToHand _ .self | .putOnLibrary _ _ .self _ => true
      | _ => false) then
    throw s!"{g.name o} can't be both exiled from your graveyard and moved to another zone to pay a single cost (CR 118.3)"

/-- Validate `{T}` and `{Q}` activation costs, including CR 118.3 duplicate-cost
checks, CR 107.6 / 701.26b tapped/untapped checks, CR 122.1d stun-counter and
counter-removal lock checks, CR 601.2h combined `{T}`+`{Q}` ordering, and
CR 302.6 / 602.5a / 702.10c summoning sickness. -/
def validateActivationTapUntapCosts (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) : Except String Unit :=
  let tapSelfCount : Nat := ab.cost.items.foldl (fun acc item => if item == .tapSelf then acc + 1 else acc) 0
  let untapSelfCount : Nat := ab.cost.items.foldl (fun acc item => if item == .untapSelf then acc + 1 else acc) 0
  if tapSelfCount > 1 then
    throw s!"{g.name o} can't be tapped more than once to pay a single cost (CR 118.3)"
  else if untapSelfCount > 1 then
    throw s!"{g.name o} can't be untapped more than once to pay a single cost (CR 118.3)"
  else if ab.cost.tap && !ab.cost.untap && o.status.tapped then
    throw s!"{g.name o} is already tapped"
  else if ab.cost.untap && !ab.cost.tap && !o.status.tapped then
    throw s!"{g.name o} is already untapped (CR 107.6)"
  else if ab.cost.untap && g.hostCantBecomeUntapped o then
    throw s!"{g.name o} can't become untapped"
  else if ab.cost.untap && o.status.stun > 0 && g.cantRemoveCounterFrom o .stun then
    throw s!"{g.name o}'s stun counter can't be removed to pay \{Q}"
  else if ab.cost.untap && ab.cost.tap && o.status.tapped && o.status.stun > 0 then
    throw s!"{g.name o} can't both untap and tap while it has a stun counter (CR 122.1d)"
  else if (ab.cost.tap || ab.cost.untap) && g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p) then
    throw s!"{g.name o} has summoning sickness (CR 302.6)"
  else
    pure ()

/-- Shared activation legality (CR 602.5a / 602.5d). `canActivate` is this check as a
`Bool`; `activateAbility` reports the first failing reason. -/
def validateActivation (g : Game) (p : PlayerId) (o : GameObject) (ab : ActivatedAbility)
    (idx? : Option Nat := none) :
    Except String Unit := do
  if !g.hasPriority p then
    throw "You don't have priority"
  let resolvedIdx? := idx?.orElse (fun _ => (g.activatedAbilitiesOf o).findIdx? (· == ab))
  if (g.manaAbilityDefs o).any (fun d =>
      d.activatedIdx.isSome && d.activatedIdx == resolvedIdx?) then
    throw s!"{g.name o}'s ability is a mana ability (CR 605)"
  if g.splitSecondOnStack && !isManaActivation ab then
    throw "A spell with split second is on the stack (CR 702.61a)"
  g.validateActivationZone p o ab (isMana := false)
  g.validateActivationRules p o ab resolvedIdx? (isMana := false)
  -- CR 118.9 / *Forge Anew* / *Kíli the Resourceful*: when `p` may pay `{0}` rather than the
  -- entire equip cost of their first equip activation this turn, unpayable printed nonmana
  -- equip costs (e.g. energy or sacrifice) do not prevent beginning activation.
  let freeEquipAlt := g.hasFirstEquipFree p ab (some o)
  let grantorId? := resolvedIdx?.bind (g.activatedAbilityGrantor? o)
  if !freeEquipAlt && !g.canPayActivationNonManaCost p o ab (grantorId? := grantorId?) then
    throw s!"{g.name o}'s ability has a cost that can't be paid"
  if g.combatLocksNonManaAbilities && !isManaActivation ab then
    throw "During combat, players can't activate abilities that aren't mana abilities (Yuriko)"
  if ab.isLoyaltyAbility then
    if g.loyaltyAbilitiesForbidden p then
      throw "Players can't activate planeswalkers' loyalty abilities"
    -- CR 606.3 / 606.5 / 606.6: once per turn per permanent, and only as a sorcery
    -- unless an effect such as Jace's Machinations allows otherwise.
    if g.loyaltyActivationLimitReached p o then
      throw s!"A loyalty ability of {g.name o} has already been activated this turn (CR 606.3)"
    if !g.asSorcery? p && !g.mayActivateLoyaltyAtInstantSpeed p o then
      throw s!"{g.name o}'s loyalty abilities can be activated only as a sorcery (CR 606.3)"
    let hasLoyaltyX := ab.cost.loyaltySymbols.any fun
      | .minusX | .plusX => true
      | _ => false
    if !hasLoyaltyX then
      if let some k := ab.cost.netLoyaltyDelta 0 then
        if k > 0 && g.cantPutCountersOn o .loyalty k.natAbs then
          throw s!"loyalty counters can't be put on {g.name o} (CR 118.3 / 606.4)"
        if k < 0 && (o.status.loyaltyCounters : Int) < -k then
          throw s!"{g.name o} doesn't have {-k} loyalty counters to remove (CR 606.4)"
        if k < 0 && g.cantRemoveCounterFrom o .loyalty then
          throw s!"loyalty counters can't be removed from {g.name o}"
  g.validateActivationTapUntapCosts p o ab
  if !freeEquipAlt then
    g.validateActivationHandCostConflicts o ab
    g.validateActivationBattlefieldCostConflicts o ab
    g.validateActivationGraveyardCostConflicts o ab
    if ab.cost.sacrificeAnotherCreatureOrArtifact &&
        (g.sacrificeCreatureOrArtifactChoices p o.id).isEmpty then
      throw s!"{g.name o}'s ability requires sacrificing another creature or artifact"
    if ab.cost.removeStoryCounter && (o.status.story == 0 || g.cantRemoveCounterFrom o .story) then
      throw s!"{g.name o} doesn't have a removable story counter"
    if ab.cost.removeIndestructibleCounter && (o.status.indestructibleCounters == 0 || g.cantRemoveCounterFrom o .indestructible) then
      throw s!"{g.name o} doesn't have a removable indestructible counter"
    if ab.cost.removesCounterFromSelf .charge && (o.status.charge == 0 || g.cantRemoveCounterFrom o .charge) then
      throw s!"{g.name o} doesn't have a removable charge counter"
    for (k, n) in ab.cost.otherSelfCounterRemovals do
      if o.status.counterCount k < n then
        throw s!"{g.name o} doesn't have {k.countersPhrase n} to remove"
      if n > 0 && g.cantRemoveCounterFrom o k then
        throw s!"{k.oracleName} counters can't be removed from {g.name o}"
    if let some k := ab.cost.putSelfCounterOnSource? then
      if g.cantPutCountersOn o k 1 then
        throw s!"{k.oracleName} counters can't be put on {g.name o} (CR 118.3 / 122.4)"
    let fixedPlusOnes : Nat := ab.cost.items.foldl (fun acc item =>
      match item with
      | .removeCounters (.count (.const n)) (some .plusOnePlusOne) .self _ _ => acc + n.toNat
      | _ => acc) 0
    if fixedPlusOnes > 0 && (o.status.plusOnePlusOne < fixedPlusOnes || g.cantRemoveCounterFrom o .plusOnePlusOne) then
      throw s!"{g.name o} doesn't have {fixedPlusOnes} removable +1/+1 counters"
    if ab.cost.removeAnyNumberPlusOne && ab.cost.tap && !ab.cost.untap && o.status.tapped then
      throw s!"{g.name o} is already tapped"
    if ab.cost.removeOneOrMorePlusOne && (o.status.plusOnePlusOne == 0 || g.cantRemoveCounterFrom o .plusOnePlusOne) then
      throw s!"{g.name o} doesn't have any removable +1/+1 counters"
    if let some pred := ab.cost.removeOneOrMoreFilterPlusOne? then
      let env : EvalEnv := { controller := p, sourceId := some o.id }
      let totalRemovable := (g.permanentsOf p).foldl (fun acc perm =>
        if EvalExpr.evalObjectPred g env (.live perm) pred && !g.cantRemoveCounterFrom perm .plusOnePlusOne then
          acc + perm.status.plusOnePlusOne
        else acc) 0
      if totalRemovable == 0 then
        throw s!"{g.playerName p} doesn't control a permanent with a removable +1/+1 counter"
    if !g.canPayLife p ab.cost.payLife then
      throw s!"{g.playerName p} cannot pay {ab.cost.payLife} life"
    for (k, n) in ab.cost.fixedPlayerCounterCosts do
      if !g.canPayPlayerCounters p k n then
        throw s!"{g.playerName p} cannot pay {k.countersPhrase n}"
    let millReq : Nat := ab.cost.items.foldl (fun acc item =>
      match item with
      | .mill (.const n) => acc + n.toNat
      | _ => acc) 0
    if millReq > 0 && ((g.findPlayer? p).map (·.library.size)).getD 0 < millReq then
      throw s!"{g.playerName p} doesn't have {millReq} card(s) in library to mill (CR 701.17b)"
    if ab.effect.targets.slots[0]?.any (fun sl =>
        sl.division? == some (.damage, .objectStat .manaValue .costPaidObjects)) then
      if let some pred := ab.cost.items.findSome? (fun | .unattach _ pred .self => some pred | _ => none) then
        let minT := (ab.effect.targets.slots[0]?.map (·.minCount)).getD 1
        let env : EvalEnv := { controller := p, sourceId := some o.id }
        let validEqs := (g.permanentsOf p).filter fun eq =>
          eq.attachedTo == some o.id && EvalExpr.evalObjectPred g env (.live eq) pred &&
            g.objectManaValue eq ≥ minT
        if validEqs.isEmpty then
          throw s!"{g.name o}'s ability requires an attached Equipment with mana value at least {minT} (CR 601.2b / 601.2d)"
    if ab.cost.items.contains .revealSecretChoice then
      if o.status.secretChooser != some p || o.status.chosenCreatureType.isNone then
        throw s!"{g.playerName p} did not secretly choose a creature type for {g.name o}"
    if ab.cost.items.contains .revealSecretPlayer then
      if o.status.secretChooser != some p || o.status.chosenPlayer.isNone then
        throw s!"{g.playerName p} did not secretly choose an opponent for {g.name o}"
  if !g.abilityCanChooseTarget p ab (sourceId := some o.id) then
    throw s!"{g.name o}'s ability requires a target"

/-- Whether `p` may begin activating `ab` of `o` (CR 602.5). Having
enough mana in the pool is not required; mana abilities are activated at
CR 601.2g. Cycling and other hand abilities use `activeZones := #[.hand]` (CR 702.29).
Turning a face-down Morph permanent face up is a CR 116.2b / 702.37e special
action rather than an activated ability (so Split Second does not forbid it,
CR 702.61b). -/
def canActivate (g : Game) (p : PlayerId) (o : GameObject) (ab : ActivatedAbility)
    (idx? : Option Nat := none) : Bool :=
  if o.status.faceDown && ab.isTurnFaceUp then
    let unmasked := g.unmaskedCopiableValues o
    let strippedAll := (g.evalLayer6Fast o).strippedAllAbilities
    g.hasPriority p && o.isOnBattlefield && g.controlledBy o p && !g.cantBeTurnedFaceUp o &&
      ((!strippedAll && unmasked.morphCost?.isSome) ||
        (o.status.manifested && !o.printed.isToken && o.printed.types.contains .creature &&
          !o.printed.manaCost.symbols.isEmpty))
  else
    (g.validateActivation p o ab (idx? := idx?)).isOk

/-- Record the hand-card reveal (and, for CR 702.57b Forecast abilities, the
persistent `.cardRevealedInHand` continuous effect lasting until the card
leaves its owner's hand or a non-upkeep step or phase begins) inside the
activation's proposal scope so CR 602.2 / 734.1 reversal rolls both back. -/
private def recordHandActivationReveal (g : Game) (p : PlayerId) (pName : String)
    (o : GameObject) (ab : ActivatedAbility) : Game :=
  let g :=
    if o.zone == .hand p && (ab.isForecast || (!ab.cost.discardSource && !ab.cost.exileSourceFromHand)) then
      (g.record (GameEvent.revealed g.turnNumber p #[o.id]
        (cause := some (.gameRule .abilityActivated)))).logMsg
        s!"{pName} reveals {g.name o} from their hand"
    else g
  if ab.isForecast && o.zone == .hand o.owner && !g.hasActiveForecastReveal o.id then
    g.createEffect (.gameRule (.cardRevealedInHand o.id) (.untilLeaveHandOrNonUpkeep o.id))
      (cause := some (.gameRule .abilityActivated))
  else g

def activateAbility (g : Game) (p : PlayerId) (id : ObjectId) (abilityIdx : Nat) :
    Except String Game := do
  let some o := g.findObject? id | throw "no such object"
  let abs := g.activatedAbilitiesOf o
  if abs.isEmpty then
    if o.status.faceDown then
      throw s!"{g.name o} is face down"
    throw s!"{g.name o} has no activated ability"
  let some ab := abs[abilityIdx]?
    | throw s!"{g.name o} has no such activated ability"
  if o.status.faceDown && ab.isTurnFaceUp then
    if !g.hasPriority p then
      throw "You don't have priority"
    if !o.isOnBattlefield then
      throw s!"{g.name o} is not on the battlefield"
    if !g.controlledBy o p then
      throw "You don't control that permanent"
    if g.cantBeTurnedFaceUp o then
      throw s!"{g.name o} can't be turned face up"
    let unmasked := g.unmaskedCopiableValues o
    let strippedAll := (g.evalLayer6Fast o).strippedAllAbilities
    let morphOrDisguiseMana? := unmasked.morph.orElse fun _ => unmasked.disguise
    let isManifestTurnUp :=
      o.status.manifested && !o.printed.isToken && o.printed.types.contains .creature &&
        !o.printed.manaCost.symbols.isEmpty && ab.cost == CostSpec.ofMana o.printed.manaCost &&
        (abilityIdx > 0 || strippedAll || morphOrDisguiseMana?.isNone)
    let isMegamorphTurnUp := !isManifestTurnUp && unmasked.megamorph.isSome
    let turnUpCost? : Option ManaCost :=
      if isManifestTurnUp then some o.printed.manaCost
      else if !strippedAll then morphOrDisguiseMana?
      else none
    match turnUpCost? with
    | some rawCost =>
      let cost :=
        if !isManifestTurnUp && unmasked.disguise.isSome then
          let env : EvalEnv := { controller := p, sourceId := some o.id }
          unmasked.staticAbilities.foldl (fun c ab =>
            match ab with
            | .costModifier cond? .thisDisguise (.reduceGeneric amt) =>
              if cond?.all (EvalExpr.evalCondition g env) then
                c.reduceGeneric (EvalExpr.evalValue g env amt).toNat
              else c
            | _ => c) rawCost
        else rawCost
      let g := (g.pushProposalScope p .turnFaceUp).change (.consecutivePasses 0)
      if cost.containsX then
        let prop : ProposedSpell := {
          caster := p
          cost
          spellId := o.id
          sourceId := some o.id
          original := o
          originalSnapshot := g.snapshot o
          kind := .turnFaceUp
          isMegamorphTurnUp
        }
        let g := g.changes #[.pending (.chooseX p), .proposedSpell (some prop)]
        return g.logMsg s!"{g.playerName p} chooses X for turning {g.name o} face up (CR 702.168 / 601.2b)"
      else if cost.includesManaPayment then
        let prop : ProposedSpell := {
          caster := p
          cost
          spellId := o.id
          sourceId := some o.id
          original := o
          originalSnapshot := g.snapshot o
          kind := .turnFaceUp
          isMegamorphTurnUp
        }
        if g.costHasLifePayableSymbol p cost then
          return g.advanceProposalWindow .afterTargets (prop? := some prop)
            (beginCastingLog? := some s!"{g.playerName p} begins turning {g.name o} face up (CR 702.37e)")
        else
          let g := g.changes #[.pending (.activateManaAbilities p), .proposedSpell (some prop)]
          return g.logMsg s!"{g.playerName p} may activate mana abilities to turn {g.name o} face up (CR 601.2g / 702.37e)"
      else
        let prop : ProposedSpell := {
          caster := p
          cost := ManaCost.zero
          spellId := o.id
          sourceId := some o.id
          original := o
          originalSnapshot := g.snapshot o
          kind := .turnFaceUp
          isMegamorphTurnUp
        }
        return (g.change (.proposedSpell (some prop))).completeTurnFaceUp p o.id
    | none => throw s!"{g.name o} is face down"
  let defs := g.manaAbilityDefs o
  if let some i := defs.findIdx? (fun d => d.activatedIdx == some abilityIdx) then
    if let some d := defs[i]? then
      -- A mana ability doesn't use the stack (CR 605.3b).
      if d.picks.isEmpty && !d.hasExtraInteractiveCost && d.modeChoices.isEmpty then
        if let .fixed m := d.output then
          return (← g.activateManaAbility p id i m)
      throw s!"{g.name o}'s ability is a mana ability: choose the mana it adds and what pays its cost (CR 605.3)"
  if !g.hasPriority p then
    throw "You don't have priority"
  g.validateActivation p o ab (idx? := some abilityIdx)
  let loyaltyX := ab.cost.loyaltySymbols.any fun
    | .minusX | .plusX => true
    | _ => false
  let origSnap := g.snapshot o
  let pName := g.playerName p
  let effect := g.expandEachOpponentEffect p ab.effect (sourceId := some id)
  let grantorId? := g.activatedAbilityGrantor? o abilityIdx
  let g := g.pushProposalScope p .activatedAbility
  let (g, abilityObj) := g.putStackAbility o p
    (abilityEffect := if ab.isModal then none else some effect)
    (grantorId? := grantorId?)
  let newId := abilityObj.id
  let g := g.changes (if ab.cantBeCopied then #[.object newId (.abilityCantBeCopied true)] else #[])
  let g := g.logMsg s!"{pName} begins activating {g.name o}"
  let g := g.recordHandActivationReveal p pName o ab
  let manaCost := g.activationManaCost p ab (some o)
  let costHasX := ab.cost.items.any fun
    | .tapObjects (.count .chosenX) _ | .tapObjects (.countDistinctNames .chosenX) _
    | .untapObjects (.count .chosenX) _ | .untapObjects (.countDistinctNames .chosenX) _
    | .sacrifice (.count .chosenX) _ | .sacrifice (.countDistinctNames .chosenX) _
    | .exile (.count .chosenX) _ _ _ | .exile (.countDistinctNames .chosenX) _ _ _
    | .discard (.count .chosenX) _ | .discard (.countDistinctNames .chosenX) _
    | .putIntoGraveyard (.count .chosenX) _ _ | .putIntoGraveyard (.countDistinctNames .chosenX) _ _
    | .removeCounters (.count .chosenX) _ _ _ _ | .removeCounters (.countDistinctNames .chosenX) _ _ _ _ => true
    | .exile (.totalManaValueExact v _) _ _ _ => v.usesChosenX
    | _ => false
  let hasOwnX := loyaltyX || ab.cost.removeAnyNumberPlusOne || ab.cost.removeOneOrMorePlusOne ||
    ab.cost.removeOneOrMoreFilterPlusOne?.isSome || manaCost.containsX || costHasX
  let g :=
    if !hasOwnX then
      match o.status.monstrosityX with
      | some mx => g.change (.object newId (.chosenX (some mx)))
      | none => g
    else g
  let preUnattachId? : Option ObjectId :=
    match ab.effect.targets.slots[0]? with
    | some sl =>
      if sl.division? == some (.damage, .objectStat .manaValue .costPaidObjects) then
        match ab.cost.items.findSome? (fun | .unattach _ pred .self => some pred | _ => none) with
        | some pred =>
          let minT := sl.minCount
          let env : EvalEnv := { controller := p, sourceId := some id }
          let cands := (g.permanentsOf p).filter fun eq =>
            eq.attachedTo == some id && EvalExpr.evalObjectPred g env (.live eq) pred &&
              g.objectManaValue eq ≥ minT
          match cands with
          | #[onlyEq] => some onlyEq.id
          | _ => none
        | none => none
      else none
    | none => none
  let wbExpr? := ab.cost.waterbendExpr?
  let wbActive := wbExpr?.isSome
  let wbInitCap : Nat :=
    let rawCap : Nat :=
      match wbExpr? with
      | some (.const n) => n.toNat
      | some .chosenX => 0
      | some e => (EvalExpr.evalValue g { controller := p, sourceId := some id } e).toNat
      | none => 0
    min rawCap manaCost.genericCount
  let prop : ProposedSpell := {
    caster := p
    cost := manaCost
    spellId := newId
    original := o
    originalSnapshot := origSnap
    kind := .activatedAbility
    sourceId := some id
    tapSource := ab.cost.tap
    untapSource := ab.cost.untap
    sacrificeSource := ab.cost.sacrificeSource
    needsSacrificeOther := ab.cost.sacrificeAnotherCreatureOrArtifact
    payLife := ab.cost.payLife
    discardSource := ab.cost.discardSource
    announcedUnattachId := preUnattachId?
    abilityModes := ab.allModes
    targetSpecOverride :=
      if effect.targetSpec != ab.effect.targetSpec then some effect.targetSpec else none
    activation := some ab
    abilityIdx := some abilityIdx
    loyaltyX
    removePlusOneX := ab.cost.removeAnyNumberPlusOne || ab.cost.removeOneOrMorePlusOne
    waterbendActive := wbActive
    waterbendGenericCap := wbInitCap
    grantorId?
  }
  return g.advanceProposalWindow .entry (prop? := some prop)

/-- Exile a card with Suspend from `p`'s hand as a special action (CR 702.62a / 116.2f).
Does not use the stack; `p` must have priority and be legally able to begin casting the card. -/
def suspendCard (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  if !g.hasPriority p then
    throw "You don't have priority"
  if g.cantCastSpellsThisTurn p then
    throw "You can't cast spells this turn (CR 702.62a)"
  if g.splitSecondOnStack then
    throw "A spell with split second is on the stack (CR 702.61a)"
  if g.combatLocksNonManaAbilities then
    throw "During combat, players can't cast spells"
  if g.opponentsCantCastOnActiveTurn p then
    throw "Opponents can't cast spells during that player's turn"
  let some o := g.findObject? id | throw "no such object"
  if o.zone != .hand p || !isDiscardableCard o then
    throw "You can only suspend a card from your hand (CR 702.62a)"
  if g.cantCastCardFromZone p o then
    throw "You can't cast spells from that zone (CR 702.62a)"
  let bc := g.baseCard o
  let some (n, costSpec) := (g.currentKeywords o).findSome? (fun | .suspend n cs => some (n, cs) | _ => none)
    | throw s!"{bc.name} doesn't have suspend"
  if g.spellNameForbidden bc.name then
    throw s!"Spells named {bc.name} can't be cast (CR 702.62a)"
  if !g.timingAllowsCast p bc (card? := some o) then
    throw s!"{bc.name} can't be suspended now (CR 702.62a)"
  let some pl := g.findPlayer? p | throw "no such player"
  let manaCost := costSpec.manaCost
  let spend := g.withSpendAsAnyColor p {}
  let mut g := g
  if manaCost.includesManaPayment then
    if !g.costHasLifePayableSymbol p manaCost then
      let some (_, spentUnits) := pl.manaPool.payUnits? manaCost spend
        | throw s!"{pl.name} cannot pay {manaCost} to suspend {bc.name}; add mana first"
      g := g.record (GameEvent.manaSpent g.turnNumber p spentUnits
        (forObject := some id)
        (cause := some (.specialAction .suspend p)))
    else
      let maxLife :=
        if !g.canPayLife p 1 then 0
        else pl.life.toNat
      let mut best? : Option (Nat × Array ManaUnit) := none
      for (lifePaid, mc) in g.manaCostLifeVariants p manaCost maxLife do
        if lifePaid == 0 || g.canPayLife p lifePaid then
          let units? : Option (Array ManaUnit) :=
            if mc.includesManaPayment then (pl.manaPool.payUnits? mc spend).map Prod.snd
            else some #[]
          if let some spentUnits := units? then
            match best? with
            | none => best? := some (lifePaid, spentUnits)
            | some (bestLife, _) => if lifePaid < bestLife then best? := some (lifePaid, spentUnits)
      let some (lifePaid, spentUnits) := best?
        | throw s!"{pl.name} cannot pay {manaCost} to suspend {bc.name}; add mana first"
      if !spentUnits.isEmpty then
        g := g.record (GameEvent.manaSpent g.turnNumber p spentUnits
          (forObject := some id)
          (cause := some (.specialAction .suspend p)))
      if lifePaid > 0 then
        g ← g.payLifeCost p lifePaid
          (forObject := some id)
          (cause := some (.specialAction .suspend p))
  let cause := some (EventCause.specialAction .suspend p)
  let (g', _) := g.move id .exile none
    (extraEntersWith := if n > 0 then #[(.time, n)] else #[])
    (verb := some .exile) (actor := some p) (cause := cause)
  return (g'.change (.consecutivePasses 0)).logMsg
    s!"{pl.name} suspends {bc.name} with {n} time counter(s) (CR 702.62a)"

/-- Pay `{2}` and exile a card with Foretell from `p`'s hand face down as a special action
(CR 702.143a / 116.2h). Does not use the stack; may be taken any time `p` has priority during
their turn (even with spells or Split Second on the stack). -/
def foretellCard (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  if !g.hasPriority p then
    throw "You don't have priority"
  if !g.isOnActiveTeam p then
    throw "You can only foretell a card during your turn (CR 702.143a)"
  let some o := g.findObject? id | throw "no such object"
  if o.zone != .hand p || !isDiscardableCard o then
    throw "You can only foretell a card from your hand (CR 702.143a)"
  let bc := g.baseCard o
  let printedForetell := (g.currentKeywords o).any (fun | .foretell _ => true | _ => false)
  let grantedForetell? := if printedForetell then none else g.grantedForetellCost? p o
  if !printedForetell && grantedForetell?.isNone then
    throw s!"{bc.name} doesn't have foretell"
  let some pl := g.findPlayer? p | throw "no such player"
  let cost := ManaCost.ofGeneric 2
  let spend := g.withSpendAsAnyColor p {}
  let some (_, spentUnits) := pl.manaPool.payUnits? cost spend
    | throw s!"{pl.name} cannot pay \{2} to foretell {bc.name}; add mana first"
  let cause := EventCause.specialAction .foretell p
  let g := g.record (GameEvent.manaSpent g.turnNumber p spentUnits
    (forObject := some id) (cause := some cause))
  let (g', newId) := g.move id .exile none
    (verb := some .exile) (actor := some p) (faceDown? := some true) (cause := some cause)
  let g'' := (g'.changeObject newId (.foretoldTurn (some g.turnNumber))).changeObject newId (.foretoldBy (some p))
  let g'' :=
    match grantedForetell? with
    | some ftCost =>
      g''.createEffect
        (.permission p (.playFromExile newId {
          player := p
          whileExiled := true
          faceDown := true
          landsAllowed := false
          afterTurn := some g.turnNumber
          foretellCost? := some ftCost
        }) (.whileInZone newId .exile))
        (cause := some cause)
    | none => g''
  return (g''.change (.consecutivePasses 0)).logMsg
    s!"{pl.name} foretells a card face down (CR 702.143a)"

/-- Pay a card's plot cost and exile it face up as a plotted card at sorcery speed as a
special action (CR 702.170a / 116.2k). Does not use the stack. Supports plotting from hand
(with `CostTargetSpec.plotFromHand` discounts such as Doc Aurlock) and from the top of the
library when permitted (e.g. Fblthp, Lost on the Range). When `useLibraryPlotCost? = none`
and multiple distinct plot costs are payable (Fblthp ruling 10618), prompts via
`OptionChoiceKind.plotCost`; when exactly one cost is payable, pays it directly. -/
def plotCard (g : Game) (p : PlayerId) (id : ObjectId)
    (useLibraryPlotCost? : Option Bool := none) : Except String Game := do
  if !g.asSorcery? p then
    throw "You can only plot a card any time you could cast a sorcery (CR 702.170a)"
  let some o := g.findObject? id | throw "no such object"
  let bc := g.baseCard o
  let some pl := g.findPlayer? p | throw "no such player"
  match useLibraryPlotCost? with
  | some useLib =>
    let some (manaCost, lifeCost) := g.plotActionCost? p o useLib
      | throw s!"{bc.name} cannot be plotted from its current zone (CR 702.170a)"
    g.completePlotCard p id manaCost lifeCost
  | none =>
    let allCosts := g.plotActionCosts p o
    if h0 : allCosts.isEmpty then
      throw s!"{bc.name} cannot be plotted from its current zone (CR 702.170a)"
    else if h1 : allCosts.size == 1 then
      let c := allCosts[0]'(by simp only [beq_iff_eq] at h1; omega)
      g.completePlotCard p id c.1 c.2
    else
      let spend := g.withSpendAsAnyColor p {}
      let payable := allCosts.filter fun (mc, lc) =>
        (lc == 0 || g.canPayLife p lc) &&
          (!mc.includesManaPayment || (pl.manaPool.payUnits? mc spend).isSome)
      if payable.isEmpty then
        let first := allCosts[0]'(by
          have hne : allCosts.size ≠ 0 := by intro hs; exact h0 (Array.isEmpty_iff_size_eq_zero.mpr hs)
          omega)
        throw s!"{pl.name} cannot pay {first.1} to plot {bc.name}; add mana first"
      else if hp1 : payable.size == 1 then
        let c := payable[0]'(by simp only [beq_iff_eq] at hp1; omega)
        g.completePlotCard p id c.1 c.2
      else
        return (g.change (.pending (.resolutionChoice p (.chooseOption (.plotCost id payable))))).logMsg
          s!"{pl.name} must choose a plot cost for {bc.name} (CR 702.170a)"

/-- Pay `{3}` at sorcery speed to put `p`'s revealed companion from outside the game into `p`'s
hand as a special action (CR 702.139a / 116.2g). Does not use the stack; once per game. -/
def putCompanionIntoHand (g : Game) (p : PlayerId) : Except String Game := do
  if !g.asSorcery? p then
    throw "You can put your companion into your hand only any time you could cast a sorcery (CR 702.139a)"
  let some pl := g.findPlayer? p | throw "no such player"
  let some comp := pl.companion?
    | throw "You don't have a companion outside the game (CR 702.139a)"
  if pl.companionUsed then
    throw "You have already put your companion into your hand this game (CR 702.139a)"
  let cost := ManaCost.ofGeneric 3
  let spend := g.withSpendAsAnyColor p {}
  let some (_, spentUnits) := pl.manaPool.payUnits? cost spend
    | throw s!"{pl.name} cannot pay \{3} to put companion {comp.name} into hand; add mana first"
  let cause := EventCause.specialAction .companionToHand p
  let g := g.record (GameEvent.manaSpent g.turnNumber p spentUnits
    (forObject := none) (cause := some cause))
  let g := g.changePlayer p (.companionUsed true)
  let (g, compObj) := g.allocObject comp p (.outside p)
  let (g', _) := g.move compObj.id (.hand p) none
    (actor := some p) (cause := some cause)
  return (g'.change (.consecutivePasses 0)).logMsg
    s!"{pl.name} pays \{3} and puts companion {comp.name} into their hand (CR 702.139a)"

/-- Whether `p` may currently perform the CR 116.2m special action to unlock the
left (`rightDoor = false`) or right (`rightDoor = true`) locked door of Room `o`. -/
def canUnlockDoor (g : Game) (p : PlayerId) (o : GameObject) (rightDoor : Bool) : Bool :=
  g.hasPriority p && g.activePlayer == p &&
    (g.step == .precombatMain || g.step == .postcombatMain) &&
    g.stack.isEmpty && o.isOnBattlefield && !o.status.faceDown &&
    g.controlledBy o p && (g.unlockDoorManaCost? p o rightDoor).isSome

/-- Begin the CR 116.2m / 709.5 special action to pay the unlock cost and unlock
a locked door of a Room permanent you control during your main phase with an
empty stack. Doesn't use the stack and can't be responded to. -/
def unlockDoor (g : Game) (p : PlayerId) (id : ObjectId) (rightDoor : Bool) :
    Except String Game := do
  if !g.hasPriority p then
    throw "You don't have priority"
  if g.activePlayer != p || (g.step != .precombatMain && g.step != .postcombatMain) || !g.stack.isEmpty then
    throw "You can unlock a door only during your main phase while the stack is empty (CR 116.2m)"
  let some o := g.findObject? id | throw "no such object"
  if !o.isOnBattlefield then
    throw s!"{g.name o} is not on the battlefield"
  if o.status.faceDown then
    throw s!"{g.name o} is face down"
  if !g.controlledBy o p then
    throw "You don't control that permanent"
  let full := g.copiableValues o
  if !full.isRoomCard then
    throw s!"{g.name o} is not a Room"
  let alreadyUnlocked := if rightDoor then o.status.rightDoorUnlocked else o.status.leftDoorUnlocked
  if alreadyUnlocked then
    throw "That door is already unlocked (CR 709.5)"
  let some cost := g.unlockDoorManaCost? p o rightDoor
    | throw "That door has no payable unlock cost"
  let doorName := (full.roomDoorCardDef? rightDoor).map (·.name) |>.getD "door"
  let g := (g.pushProposalScope p (.unlockDoor rightDoor)).change (.consecutivePasses 0)
  if cost.includesManaPayment then
    let prop : ProposedSpell := {
      caster := p
      cost
      spellId := o.id
      sourceId := some o.id
      original := o
      originalSnapshot := g.snapshot o
      kind := .unlockDoor rightDoor
    }
    if g.costHasLifePayableSymbol p cost then
      return g.advanceProposalWindow .afterTargets (prop? := some prop)
        (beginCastingLog? := some s!"{g.playerName p} begins unlocking {doorName} (CR 116.2m)")
    else
      let g := g.changes #[.pending (.activateManaAbilities p), .proposedSpell (some prop)]
      return g.logMsg s!"{g.playerName p} may activate mana abilities to unlock {doorName} (CR 116.2m / 601.2g)"
  else
    return g.completeUnlockDoor p o.id rightDoor

end Game
end Mtg.Engine
