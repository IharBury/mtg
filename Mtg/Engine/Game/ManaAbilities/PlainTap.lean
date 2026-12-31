import Mtg.Engine.Card.ExprPrint
import Mtg.Engine.Game.ActivationCosts.Reservations
import Mtg.Engine.Game.Timing

/-!
# Mana Ability Definitions, Validation & Plain-`{T}` Queries (`Game.ManaAbilities.PlainTap`)

Pure `ManaAbilityDef` data model, symbolic mana evaluation, activation
zone/rule validation, and plain-`{T}` mana queries (`manaAbilitiesOf`,
`activatesAsThoughHaste`, `canTapForPlainMana`), kept below
`ActivationCosts.Search` so tap-pick candidate ordering imports
`canTapForPlainMana` directly with zero `@[extern]` forward hooks.
-/

namespace Mtg.Engine
namespace Game

/-- Extra lifetime power-up activations granted by Wonder Man (MSH). -/
def grantsExtraPowerUp (g : Game) (o : GameObject) : Bool :=
  let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
  (g.staticAbilities o).any fun ab =>
    ab.anyRule fun cond? r =>
      match r with
      | .player (.extraAbilityActivation .powerUp _ n _) =>
        n > 0 && cond?.all (EvalExpr.evalCondition g env)
      | _ => false

/-- Extra lifetime power-up activations granted by static rule modifiers on battlefield
permanents or command-zone emblems matching `source?` (e.g. Wonder Man, CR 114.4). -/
def powerUpActivationLimit (g : Game) (p : PlayerId) (source? : Option GameObject := none) : Nat :=
  let extra :=
    g.battlefieldAndEmblems.foldl (fun acc o =>
      let srcCtrl := g.you o
      let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
      (g.staticAbilities o).foldl (fun acc ab =>
        match ab with
        | .ruleModifying cond? rule =>
          if !cond?.all (EvalExpr.evalCondition g env) then acc
          else
            rule.flatten.foldl (fun acc rm =>
              match rm with
              | .player (.extraAbilityActivation .powerUp sc n _) =>
                let matchesTarget : Bool :=
                  match source? with
                  | some target =>
                    sc.zones.zones.contains target.zone.kind &&
                      EvalExpr.evalObjectPred g env (.live target) sc.pred
                  | none => srcCtrl == p
                if matchesTarget then acc + n else acc
              | _ => acc) acc
        | _ => acc) acc) 0
  1 + extra

/-- Generic mana subtracted from other creatures' power-up costs by Hulk
(MSH ruling 127: only generic mana). -/
def hulkPowerUpGenericReduction (g : Game) (p : PlayerId) (sourceId : ObjectId) : Nat :=
  let srcObj? := g.findObject? sourceId
  (g.boardStaticsCandidates staticHasAbilityCostMod).foldl (fun acc o =>
    let srcCtrl := (g.controllerOf o).getD o.owner
    let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
    (g.staticAbilities o).foldl (fun acc ab =>
      match ab with
      | .costModifier cond? (.abilities act (some .powerUp) sc none none _ _) (.reduceGeneric amt) =>
        if EvalExpr.matchesPlayerFilter g env act p &&
            cond?.all (EvalExpr.evalCondition g env) &&
            srcObj?.any (fun s => EvalExpr.evalObjectPred g env (.live s) sc.pred) then
          acc + (EvalExpr.evalValue g env amt).toNat
        else acc
      | _ => acc) acc) 0

/-- Number of power-up abilities `p` has activated this turn (Advancing the Spirit). -/
def powerUpActivationsThisTurn (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  Id.run do
    let mut n := 0
    for i in [lo : hi] do
      if let some ev := g.events[i]? then
        match ev.change with
        | .rules (.cast (.abilityActivated _ _ act (.nonMana _ _ true ..)))
        | .rules (.cast (.abilityActivated _ _ act (.mana _ true _ _))) =>
          if act == p then n := n + 1
        | _ => pure ()
    return n

/-- True when a static or active `cantActivateAbilitiesOf` rule prevents activating
abilities of `o` (CR 101.2 / 602.5, e.g. Secure Detention, Petrified Hamlet, Grand Abolisher). -/
def cantActivateAbilitiesOfObject (g : Game) (o : GameObject) (isMana : Bool := false)
    (activator? : Option PlayerId := none) : Bool :=
  g.activeEffects.any (fun (_, e) =>
    match e with
    | .gameRule (.cantActivateAbilitiesOf oid unlessMana) d =>
      oid == o.id && !(unlessMana && isMana) && g.durationActive d
    | .gameRule (.detained oid) d =>
      oid == o.id && g.durationActive d
    | _ => false) ||
  (g.boardStaticsCandidates staticHasCantActivateAbilities).any (fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        match r with
        | .game (.cantActivateAbilitiesOf subj unlessMana who) =>
          !(unlessMana && isMana) &&
            (match activator? with
              | some actP => EvalExpr.matchesPlayerFilter g env who actP
              | none => who == .any) &&
            cond?.all (EvalExpr.evalCondition g env) &&
            match subj with
            | .self => src.id == o.id
            | .matching sc =>
              sc.zones.zones.contains o.zone.kind &&
                EvalExpr.evalObjectPred g env (.live o) sc.pred
        | _ => false)

/-- Whether `p` currently has an active optional `{0}` alternative-cost permission for the
first equip ability they activate this turn (e.g. *Forge Anew*, *Kíli the Resourceful*). -/
def hasFirstEquipFree (g : Game) (p : PlayerId) (ab : ActivatedAbility)
    (source : Option GameObject := none) : Bool :=
  ab.isEquip && !ab.isReconfigure && g.loggedEquipActivations p == 0 &&
    (g.boardStaticsCandidates staticHasAbilityCostMod).any (fun o =>
      let srcCtrl := (g.controllerOf o).getD o.owner
      let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
      (g.staticAbilities o).any fun sab =>
        match sab with
        | .costModifier cond? (.abilities act (some (.equip _)) sc none (some 1) yourTurnOnly _) .alternativeFree =>
          EvalExpr.matchesPlayerFilter g env act p &&
            (!yourTurnOnly || g.isOnActiveTeam srcCtrl) &&
            cond?.all (EvalExpr.evalCondition g env) &&
            source.all (fun s => EvalExpr.evalObjectPred g env (.live s) sc.pred)
        | _ => false)

def activationManaCost (g : Game) (p : PlayerId) (ab : ActivatedAbility)
    (source : Option GameObject := none) (chosenX : Option Nat := none)
    (targets : Array Target := #[]) (extraIncrease : Nat := 0)
    (useFirstEquipFree : Bool := true) : ManaCost :=
  let withX (cost : ManaCost) : ManaCost :=
    match chosenX with
    | some x =>
      match ab.spendOnlyColorOnX? with
      | some col =>
        let syms := cost.symbols.foldl (fun acc sym =>
          match sym with
          | .x => acc ++ Array.replicate x (.colored col)
          | other => acc.push other) #[]
        { symbols := syms }
      | none => cost.substituteX x
    | none => cost
  let firstEquipFree := useFirstEquipFree && g.hasFirstEquipFree p ab source
  let costModCands := g.boardStaticsCandidates staticHasAbilityCostMod
  let firstPowerUpFree :=
    ab.isPowerUp && g.powerUpActivationsThisTurn p == 0 &&
      costModCands.any (fun o =>
        let srcCtrl := (g.controllerOf o).getD o.owner
        let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
        (g.staticAbilities o).any fun sab =>
          match sab with
          | .costModifier cond? (.abilities act (some .powerUp) sc none (some 1) yourTurnOnly _) .alternativeFree =>
            EvalExpr.matchesPlayerFilter g env act p &&
              (!yourTurnOnly || g.isOnActiveTeam srcCtrl) &&
              cond?.all (EvalExpr.evalCondition g env) &&
              source.all (fun s => EvalExpr.evalObjectPred g env (.live s) sc.pred)
          | _ => false)
  let (generalAbInc, generalAbRed, generalAbRedMins) : Nat × Nat × Array (Nat × Nat) :=
    if ab.isPowerUp || costModCands.isEmpty then (0, 0, #[])
    else
      costModCands.foldl (fun (incAcc, redAcc, minAcc) o =>
        let srcCtrl := (g.controllerOf o).getD o.owner
        let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
        (g.staticAbilities o).foldl (fun (incAcc, redAcc, minAcc) sab =>
          let matchesAbility (cond? : Option Condition) (act : PlayerFilter)
              (tag? : Option ActivationMechanicTag) (sc : ObjectFilter) (yourTurnOnly : Bool)
              (excludeMana : Bool) : Bool :=
            let tagOk := match tag? with
              | none => true
              | some t => ab.tag? == some t ||
                  (match t with
                    | .equip _ => ab.isEquip && !ab.isReconfigure
                    | .reinforce _ => ab.isReinforce
                    | .exhaust => ab.isExhaust
                    | _ => false)
            (!excludeMana || !ab.isManaAbility) &&
              tagOk && EvalExpr.matchesPlayerFilter g env act p &&
              (!yourTurnOnly || g.isOnActiveTeam srcCtrl) &&
              cond?.all (EvalExpr.evalCondition g env) &&
              source.any (fun s =>
                sc.zones.zones.contains s.zone.kind &&
                  EvalExpr.evalObjectPred g env (.live s) sc.pred)
          match sab with
          | .costModifier cond? (.abilities act tag? sc none none yourTurnOnly exMana) (.increaseGeneric amt) =>
            if matchesAbility cond? act tag? sc yourTurnOnly exMana then
              (incAcc + (EvalExpr.evalValue g env amt).toNat, redAcc, minAcc)
            else (incAcc, redAcc, minAcc)
          | .costModifier cond? (.abilities act tag? sc none nth? yourTurnOnly exMana) (.reduceGeneric amt) =>
            let nthOk : Bool :=
              match nth? with
              | none => true
              | some 1 =>
                let (lo, hi) := g.turnEventRange g.turnNumber
                let alreadyActivated :=
                  GameEvent.activatedAbilityOfMatchingSourceThisTurn g.events g.turnNumber p
                    (fun snap =>
                      sc.zones.zones.contains snap.zone.kind &&
                        EvalExpr.evalObjectPred g env (.lki snap) sc.pred) lo hi
                let otherProposalInProgress :=
                  g.pending == .activateManaAbilities p &&
                    g.proposedSpell.any fun pr =>
                      pr.caster == p && pr.activation.isSome &&
                        sc.zones.zones.contains pr.original.zone.kind &&
                        EvalExpr.evalObjectPred g env (.live pr.original) sc.pred
                !alreadyActivated && !otherProposalInProgress
              | some _ => false
            if nthOk && matchesAbility cond? act tag? sc yourTurnOnly exMana then
              (incAcc, redAcc + (EvalExpr.evalValue g env amt).toNat, minAcc)
            else (incAcc, redAcc, minAcc)
          | .costModifier cond? (.abilities act tag? sc none none yourTurnOnly exMana) (.reduceGenericMin amt floor) =>
            if matchesAbility cond? act tag? sc yourTurnOnly exMana then
              (incAcc, redAcc, minAcc.push ((EvalExpr.evalValue g env amt).toNat, floor))
            else (incAcc, redAcc, minAcc)
          | _ => (incAcc, redAcc, minAcc)) (incAcc, redAcc, minAcc)) (0, 0, #[])
  let declRed : Nat :=
    if ab.costReductions.isEmpty then 0
    else EvalExpr.evalActivationCostReductions g p (source.map (·.id)) ab.costReductions targets
  let manaReds : Array ManaCost :=
    if ab.costReductions.isEmpty then #[]
    else EvalExpr.evalActivationManaReductions g p (source.map (·.id)) ab.costReductions targets
  let applyManaReds (c : ManaCost) : ManaCost :=
    manaReds.foldl (fun acc r => acc.reduceByCost r) c
  let applyMinReds (c : ManaCost) : ManaCost :=
    generalAbRedMins.foldl (fun cur (amt, floor) =>
      -- CR 601.2f / Training Grounds rulings 4954, 4957: only applies when the total cost
      -- includes a mana payment, and cannot reduce total mana below `floor`.
      if !cur.includesManaPayment || amt == 0 then cur
      else
        let mv := cur.manaValue
        if mv ≤ floor then cur
        else
          let effRed := min amt (min cur.genericCount (mv - floor))
          if effRed == 0 then cur else cur.reduceGeneric effRed) c
  let totalInc := generalAbInc + extraIncrease
  let baseWithInc := (withX ab.cost.mana).addGeneric totalInc
  let cost :=
    if firstEquipFree || firstPowerUpFree then
      if totalInc == 0 then ManaCost.empty
      else
        let freeBase := ManaCost.ofGeneric totalInc
        let afterPlain :=
          if declRed + generalAbRed > 0 || !manaReds.isEmpty then
            (applyManaReds freeBase).reduceGeneric (declRed + generalAbRed)
          else freeBase
        applyMinReds afterPlain
    else if ab.isPowerUp then
      match source with
      | some o =>
        let afterEnter :=
          if g.loggedEntered o.id then
            ab.cost.mana.reduceByCost (g.copiableValues o).manaCost
          else ab.cost.mana
        (applyManaReds ((withX afterEnter).addGeneric extraIncrease)).reduceGeneric (g.hulkPowerUpGenericReduction p o.id + declRed)
      | none => (applyManaReds ((withX ab.cost.mana).addGeneric extraIncrease)).reduceGeneric declRed
    else
      let afterPlain :=
        if declRed + generalAbRed > 0 || !manaReds.isEmpty then
          (applyManaReds baseWithInc).reduceGeneric (declRed + generalAbRed)
        else baseWithInc
      applyMinReds afterPlain
  ManaCost.afterReduction (ab.cost.mana.addGeneric totalInc) cost

/-- True when `ab` has a mana cost that `p` would not pay to activate it. -/
def activatesWithoutPayingManaCost (g : Game) (p : PlayerId) (ab : ActivatedAbility)
    (source : Option GameObject := none) : Bool :=
  ab.cost.mana.includesManaPayment && !(g.activationManaCost p ab source).includesManaPayment

/-- One mode of a modal CR 605.1a mana ability (CR 605.1a / 700.2a). -/
structure ManaAbilityMode where
  effect : Effect
  output? : Option ManaOutput := none
  restriction : Option ManaSpendRestriction := none
  riders : Array SpellRiderSpec := #[]
  damageYou : Nat := 0
  keepUntilEndOfTurn : Bool := false
deriving Inhabited

/-- A mana ability of an object (CR 605.1a), wrapping its evaluated Layer-6
`ActivatedAbility` directly instead of duplicating its cost/limit fields. -/
structure ManaAbilityDef where
  ability : ActivatedAbility
  /-- Index among `activatedAbilitiesOf` (CR 613.1f). -/
  activatedIdx : Option Nat := none
  output : ManaOutput
  /-- Costs paid with objects the player chooses (Bolg's Company). -/
  picks : Array CostPick := #[]
  restriction : Option ManaSpendRestriction := none
  /-- Spell riders carried by mana produced by this ability (CR 106.6 / 106.12). -/
  riders : Array SpellRiderSpec := #[]
  /-- Damage this ability deals to its controller as it resolves (CR 605.3b). -/
  damageYou : Nat := 0
  /-- Whether produced mana stays in the pool until end of turn (CR 106.4). -/
  keepUntilEndOfTurn : Bool := false
  /-- Per-mode outputs and effects for modal CR 605.1a mana abilities. -/
  modeChoices : Array ManaAbilityMode := #[]
  /-- Optional non-pure-mana effect resolved directly without using the stack. -/
  extraEffect? : Option Effect := none
  /-- True when the source `CostSpec` contains a `CostItem` (or duplicate
  single-slot item) not projected and executed by `activateManaAbility`. -/
  hasUnmodeledCostItem : Bool := false
deriving Inhabited

namespace ManaAbilityDef

@[inline] def tap (d : ManaAbilityDef) : Bool := d.ability.cost.tap
@[inline] def untap (d : ManaAbilityDef) : Bool := d.ability.cost.untap
@[inline] def exertSelf (d : ManaAbilityDef) : Bool := d.ability.cost.exertsSelf
@[inline] def cost (d : ManaAbilityDef) : ManaCost := d.ability.cost.mana
@[inline] def payLife (d : ManaAbilityDef) : Nat := d.ability.cost.payLife
@[inline] def payPlayerCounters (d : ManaAbilityDef) : Array (CounterKind × Nat) :=
  d.ability.cost.fixedPlayerCounterCosts
@[inline] def sacrificeSelf (d : ManaAbilityDef) : Bool := d.ability.cost.sacrificeSource
@[inline] def exileSelf (d : ManaAbilityDef) : Bool := d.ability.cost.exileSourceFromBattlefield
@[inline] def fromHand (d : ManaAbilityDef) : Bool := d.ability.isFromHand
@[inline] def fromGraveyard (d : ManaAbilityDef) : Bool := d.ability.isFromGraveyard
@[inline] def exileSelfFromHand (d : ManaAbilityDef) : Bool := d.ability.cost.exileSourceFromHand
@[inline] def exileSelfFromGraveyard (d : ManaAbilityDef) : Bool := d.ability.cost.exileSourceFromGraveyard
@[inline] def discardSelf (d : ManaAbilityDef) : Bool := d.ability.cost.discardSource
@[inline] def removeStoryCounter (d : ManaAbilityDef) : Bool := d.ability.cost.removeStoryCounter
@[inline] def removeIndestructibleCounter (d : ManaAbilityDef) : Bool := d.ability.cost.removeIndestructibleCounter
@[inline] def removeChargeCounter (d : ManaAbilityDef) : Bool := d.ability.cost.removesCounterFromSelf .charge
@[inline] def removeAnyNumberPlusOne (d : ManaAbilityDef) : Bool := d.ability.cost.removeAnyNumberPlusOne
@[inline] def putSelfCounterOnSource? (d : ManaAbilityDef) : Option CounterKind :=
  d.ability.cost.putSelfCounterOnSource?

@[inline] def putStunCounterOnSource (d : ManaAbilityDef) : Bool := d.ability.cost.putStunCounterOnSource
@[inline] def crewPower? (d : ManaAbilityDef) : Option Nat := d.ability.cost.crewPower?
@[inline] def crewExcludesSelf (d : ManaAbilityDef) : Bool := Game.crewExcludesSelf d.ability.cost
@[inline] def exileManaSymbols? (d : ManaAbilityDef) : Option (Option Color × Nat × ObjectPred) := d.ability.cost.exileManaSymbols?
@[inline] def tapObjectsXPred? (d : ManaAbilityDef) : Option ObjectPred :=
  d.ability.cost.items.findSome? fun
    | .tapObjects (.count .chosenX) pred => some pred
    | _ => none
@[inline] def turnLimit? (d : ManaAbilityDef) : Option Nat := d.ability.turnLimit?
@[inline] def lifetimeLimit? (d : ManaAbilityDef) : Option Nat := d.ability.lifetimeLimit?
@[inline] def isPowerUp (d : ManaAbilityDef) : Bool := d.ability.isPowerUp
@[inline] def isExhaust (d : ManaAbilityDef) : Bool := d.ability.isExhaust
@[inline] def isBoast (d : ManaAbilityDef) : Bool := d.ability.isBoast
@[inline] def isForecast (d : ManaAbilityDef) : Bool := d.ability.isForecast
@[inline] def revealSelf (d : ManaAbilityDef) : Bool := d.ability.cost.items.contains .revealSelf

/-- Whether paying `d`'s cost moves its source out of its current zone. -/
def removesSource (d : ManaAbilityDef) : Bool :=
  d.sacrificeSelf || d.exileSelf || d.exileSelfFromHand ||
    d.exileSelfFromGraveyard || d.discardSelf

/-- Whether `d` has variable/multi-object extra costs requiring `activateManaAbility`. -/
def hasExtraInteractiveCost (d : ManaAbilityDef) : Bool :=
  d.removeAnyNumberPlusOne || d.crewPower?.isSome || d.exileManaSymbols?.isSome || d.tapObjectsXPred?.isSome

/-- Non-battlefield zone from which `d` exiles its source, if any. -/
def exileFromZone? (d : ManaAbilityDef) : Option ZoneKind :=
  if d.exileSelfFromHand then some .hand
  else if d.exileSelfFromGraveyard then some .graveyard
  else none

/-- Every distinct non-empty mana production tuple `d` can produce across all
modes, paired with its spending restriction and spell riders. -/
def allChoicesFor (d : ManaAbilityDef)
    (dedupTypes : Array ManaType → Array ManaType := id) :
    Array (Array ManaType × Option ManaSpendRestriction × Array SpellRiderSpec) :=
  if !d.modeChoices.isEmpty then
    d.modeChoices.foldl (fun acc m =>
      match m.output? with
      | some out =>
        acc ++ (out.allChoices dedupTypes).map (fun ts => (ts, m.restriction, m.riders))
      | none => acc) #[]
  else
    (d.output.allChoices dedupTypes).map (fun ts => (ts, d.restriction, d.riders))

/-- Shared plain-`{T}` predicate parameterized by effective mana cost (`d.cost`
for `ManaAbilityDef.isPlainTap`, `manaAbilityEffectiveCost` for `isPlainTapManaAbilityDef`). -/
def isPlainTapWithCost (d : ManaAbilityDef) (effCost : ManaCost) : Bool :=
  let onlyTapOrMana :=
    d.ability.cost.items.all fun
      | .tapSelf | .mana _ => true
      | _ => false
  d.tap && onlyTapOrMana && !d.hasUnmodeledCostItem && !d.fromHand && !d.fromGraveyard &&
    !d.removesSource && !d.hasExtraInteractiveCost &&
    !d.removeStoryCounter && !d.removeIndestructibleCounter && !d.removeChargeCounter && d.putSelfCounterOnSource?.isNone &&
    d.picks.isEmpty && d.modeChoices.isEmpty && d.extraEffect?.isNone &&
    !effCost.includesManaPayment && !effCost.containsX && d.payLife == 0 && d.damageYou == 0 &&
    d.turnLimit?.isNone && d.lifetimeLimit?.isNone &&
    !d.isExhaust && !d.isPowerUp && !d.isBoast && !d.isForecast && !d.revealSelf

/-- Whether `d` can be activated by tapping alone, without sacrificing/exiling
the source, removing counters, choosing other objects, paying life, or paying
mana (the `tap` shortcut and automatic payment). -/
def isPlainTap (d : ManaAbilityDef) : Bool :=
  d.isPlainTapWithCost d.cost

end ManaAbilityDef

private def uniqMana (ts : Array ManaType) : Array ManaType :=
  ts.foldl (fun acc t => if acc.contains t then acc else acc.push t) #[]

/-- True when `item` is projected onto `ManaAbilityDef` and enforced/executed
by `manaAbilityDefUsable` and `activateManaAbility`. -/
def manaAbilityCostItemModeled : CostItem → Bool
  | .mana _ => true
  | .tapSelf => true
  | .untapSelf => true
  | .exertSelf => true
  | .payLife (.const n) => n ≥ 0
  | .payPlayerCounters (.count (.const n)) _ => n ≥ 0
  | .sacrifice (.count (.const 1)) .self => true
  | .sacrifice (.count (.const n)) (.filter _) => n > 0
  | .sacrifice (.countDistinctNames (.const n)) (.filter _) => n > 0
  | .discard (.count (.const 1)) .self => true
  | .discard (.count (.const n)) .hand => n > 0
  | .discard (.count (.const n)) (.matching _) => n > 0
  | .exile (.count (.const 1)) zones .self false =>
    zones.zones.size == 1 &&
      (zones.zones.contains .battlefield || zones.zones.contains .hand || zones.zones.contains .graveyard)
  | .exile (.totalManaSymbolsAtLeast _ (.const n)) zones (.filter _) false =>
    n ≥ 0 && zones.zones == #[.graveyard]
  | .exile (.totalManaValueAtLeast (.const n)) zones (.filter _) _ =>
    n ≥ 0 && zones.zones == #[.graveyard]
  | .exile (.count (.const n)) zones (.filter _) false =>
    n > 0 && !zones.zones.isEmpty &&
      zones.zones.all (fun z => z == .graveyard || z == .hand || z == .battlefield)
  | .tapObjects (.count (.const n)) _ => n > 0
  | .untapObjects (.count (.const n)) _ => n > 0
  | .tapObjects (.count .chosenX) _ => true
  | .tapObjects (.totalPowerAtLeast (.const n)) pred =>
    n ≥ 0 &&
      (pred == .all #[.hasType .creature, .tapped false, .controlledBy .you] ||
        pred == .all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you] ||
        pred == .all #[.hasType .creature, .otherThan .this, .tapped false, .controlledBy .you])
  | .removeCounters (.count (.const 1)) (some .story) .self _ _ => true
  | .removeCounters (.count (.const 1)) (some .indestructible) .self _ _ => true
  | .removeCounters (.count (.const 1)) (some .charge) .self _ _ => true
  | .removeCounters (.count (.const 1)) (some _) (.filter _) _ _ => true
  | .removeCounters .anyNumber (some .plusOnePlusOne) .self _ _ => true
  | .putCounters (.const 1) .stun .self => true
  | .putCounters (.const 1) .minusZeroMinusOne .self => true
  | .returnToHand (.count (.const n)) (.filter _) => n > 0
  | .unattach (.count (.const n)) _ _ => n > 0
  | .forage => true
  | .revealSelf => true
  | .or choices =>
    !choices.isEmpty &&
      choices.all fun cs =>
        match cs.items.toList with
        | [.sacrifice (.count (.const 1)) (.filter _)] => true
        | [.discard (.count (.const 1)) .hand] => true
        | [.discard (.count (.const 1)) (.matching _)] => true
        | _ => false
  | _ => false

/-- True when `c` contains any unmodeled `CostItem` or duplicate single-slot
cost item that `ManaAbilityDef` / `activateManaAbility` cannot execute. -/
def manaAbilityCostHasUnmodeledItems (c : CostSpec) : Bool :=
  if c.items.any (fun item => !manaAbilityCostItemModeled item) then true
  else
    let cnt (p : CostItem → Bool) : Nat := (c.items.filter p).size
    let isSacOtherCreatArt : CostItem → Bool
      | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))
      | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .artifact, .hasType .creature]])) => true
      | _ => false
    cnt (fun | .tapSelf => true | _ => false) > 1 ||
      cnt (fun | .untapSelf => true | _ => false) > 1 ||
      cnt (fun | .exertSelf => true | _ => false) > 1 ||
      cnt (fun | .tapObjects (.totalPowerAtLeast _) _ => true | _ => false) > 1 ||
      cnt (fun | .tapObjects (.count .chosenX) _ => true | _ => false) > 1 ||
      cnt (fun | .exile (.totalManaSymbolsAtLeast _ _) _ _ _ => true | _ => false) > 1 ||
      cnt (fun | .removeCounters (.count (.const 1)) (some .story) .self _ _ => true | _ => false) > 1 ||
      cnt (fun | .removeCounters (.count (.const 1)) (some .indestructible) .self _ _ => true | _ => false) > 1 ||
      cnt (fun | .removeCounters (.count (.const 1)) (some .charge) .self _ _ => true | _ => false) > 1 ||
      cnt (fun | .removeCounters .anyNumber (some .plusOnePlusOne) .self _ _ => true | _ => false) > 1 ||
      cnt (fun | .putCounters (.const 1) .stun .self => true | _ => false) > 1 ||
      cnt (fun | .putCounters (.const 1) .minusZeroMinusOne .self => true | _ => false) > 1 ||
      cnt isSacOtherCreatArt > 1

/-- Mana a land can produce from its evaluated Layer-6 battlefield mana abilities
(CR 106.7 / 305.6 / 305.7 / 605.1a / 613.1f). Abilities that themselves query
"could produce" (`ManaSpec.usesLandsCouldProduce`) are skipped so two such
lands do not look at each other. -/
def intrinsicLandMana (g : Game) (o : GameObject) : Array ManaType :=
  if !o.isOnBattlefield || !g.isLand o then #[]
  else
    let p := (g.controllerOf o).getD o.owner
    let produced := (g.activatedAbilitiesOf o).foldl (fun acc ab =>
      if !isManaActivation ab || ab.isFromHand || ab.isFromGraveyard ||
          !EvalExpr.evalActivationCondition g p o.id ab.condition? then acc
      else
        let maxX :=
          if ab.cost.removeAnyNumberPlusOne then o.status.plusOnePlusOne
          else o.status.monstrosityX.getD 0
        let env : EvalEnv := { controller := p, sourceId := some o.id, chosenX := maxX }
        ab.allModes.foldl (fun acc m =>
          let mp? : Option ManaProductionSpec :=
            match m.body with
            | .player (.addMana _ mp) => some mp
            | .seq steps =>
              match (steps[0]? : Option Instruction) with
              | some (.player (.addMana _ mp)) => some mp
              | _ => none
            | .ifCond cond t e =>
              let chosen := if EvalExpr.evalCondition g env cond then t else e
              chosen.manaProduction?
            | _ => none
          match mp? with
          | some mp =>
            if mp.spec.usesLandsCouldProduce then acc
            else
              let out := EvalExpr.evalManaSpec g env (fun _ _ => #[]) mp.spec
              acc ++ out.producibleTypes
          | none => acc) acc) #[]
    uniqMana produced

/-- Mana any of `lands` could produce from intrinsic abilities (CR 106.7). -/
def landsCouldProduce (g : Game) (lands : Array GameObject) : Array ManaType :=
  uniqMana (lands.foldl (fun acc o => acc ++ g.intrinsicLandMana o) #[])

/-- Evaluate a symbolic `ManaPoolPalette` in `(g, env)` with full CR 106.7
`landsCouldProduce` resolution. -/
def evalManaPalette (g : Game) (env : EvalEnv) (palette : ManaPoolPalette) : Array ManaType :=
  EvalExpr.evalManaPalette g env Game.landsCouldProduce palette

/-- Evaluate a symbolic `ManaSpec` in `(g, env)` into a concrete `ManaOutput`
(CR 106.1 / 106.7 / 605). -/
def evalManaSpec (g : Game) (env : EvalEnv) (spec : ManaSpec) : ManaOutput :=
  EvalExpr.evalManaSpec g env Game.landsCouldProduce spec

/-- Evaluate one mode of an activated mana ability on `o` at `chosenX`. -/
def evalActivatedManaMode (g : Game) (o : GameObject) (p : PlayerId)
    (mode : Effect) (chosenX : Nat := 0) (costPaidIds : Array ObjectId := #[]) :
    ManaAbilityMode :=
  let env : EvalEnv := { controller := p, sourceId := some o.id, chosenX := chosenX, costPaidObjects := costPaidIds }
  let mp? : Option ManaProductionSpec :=
    match mode.body with
    | .player (.addMana _ mp) => some mp
    | .ifCond cond t e =>
      let chosen := if EvalExpr.evalCondition g env cond then t else e
      chosen.manaProduction?
    | _ => none
  match mp? with
  | some mp =>
    let rawOut := g.evalManaSpec env mp.spec
    let normOut :=
      match rawOut with
      | .colorAmong _ _ => rawOut
      | _ => if rawOut.amount == 0 then .fixed #[] else rawOut
    { effect := mode
      output? := some normOut
      restriction := mp.restriction.map (fun r => (r.resolveChosenSubtype o.status.chosenCreatureType).resolveChosenColor o.status.chosenColor)
      riders := mp.allRiders
      damageYou := mp.damageYou
      keepUntilEndOfTurn := mp.dontLoseUntilEot }
  | none => { effect := mode }

/-- Populate `output`, `modeChoices`, `restriction`, `riders`, `damageYou`,
`keepUntilEndOfTurn`, and `extraEffect?` on `base` by evaluating `base.ability`
at `chosenX` (shared by `manaAbilityDefOfActivated` and `manaAbilityDefAtZeroPlusOnes`). -/
private def populateManaAbilityOutputs (g : Game) (p : PlayerId) (o : GameObject)
    (base : ManaAbilityDef) (chosenX : Nat) : ManaAbilityDef :=
  let ab := base.ability
  if ab.isModal then
    let modes := ab.allModes.map fun mode =>
      evalActivatedManaMode g o p mode (chosenX := chosenX)
    let manaOuts := modes.filterMap (·.output?)
    let summaryOut : ManaOutput :=
      if h1 : manaOuts.size = 1 then manaOuts[0]'(by omega)
      else
        let ts := uniqMana (manaOuts.foldl (fun acc out => acc ++ out.producibleTypes) #[])
        if ts.isEmpty then .fixed #[] else .oneOf ts 1
    { base with
      output := summaryOut
      restriction := none
      riders := #[]
      damageYou := 0
      keepUntilEndOfTurn := false
      modeChoices := modes
      extraEffect? := none }
  else
    let m0 := evalActivatedManaMode g o p ab.effect (chosenX := chosenX)
    match m0.output? with
    | some out =>
      { base with
        output := out
        restriction := m0.restriction
        riders := m0.riders
        damageYou := m0.damageYou
        keepUntilEndOfTurn := m0.keepUntilEndOfTurn
        modeChoices := #[]
        extraEffect? := none }
    | none =>
      -- CR 605.1a mana ability with a leading `.addMana` followed by extra non-mana
      -- instructions (e.g. Codie, Vociferous Codex's delayed trigger).
      match ab.effect.body with
      | .seq steps =>
        match (steps[0]? : Option Instruction) with
        | some (.player (.addMana .you mp)) =>
          let env : EvalEnv := { controller := p, sourceId := some o.id, chosenX := chosenX }
          let rawOut := g.evalManaSpec env mp.spec
          let normOut :=
            match rawOut with
            | .colorAmong _ _ => rawOut
            | _ => if rawOut.amount == 0 then .fixed #[] else rawOut
          let restSteps := steps.extract 1 steps.size
          let restEff? : Option Effect :=
            if restSteps.isEmpty then none
            else if h1 : restSteps.size = 1 then some { ab.effect with body := restSteps[0]'(by omega) }
            else some { ab.effect with body := .seq restSteps }
          { base with
            output := normOut
            restriction := mp.restriction.map (fun r => (r.resolveChosenSubtype o.status.chosenCreatureType).resolveChosenColor o.status.chosenColor)
            riders := mp.allRiders
            damageYou := mp.damageYou
            keepUntilEndOfTurn := mp.dontLoseUntilEot
            modeChoices := #[]
            extraEffect? := restEff? }
        | _ =>
          { base with
            output := .fixed #[]
            restriction := none
            riders := #[]
            damageYou := 0
            keepUntilEndOfTurn := false
            modeChoices := #[]
            extraEffect? := some ab.effect }
      | .bind v (.player (.addMana .you mp)) rest =>
        let env : EvalEnv := { controller := p, sourceId := some o.id, chosenX := chosenX }
        let rawOut := g.evalManaSpec env mp.spec
        let normOut :=
          match rawOut with
          | .colorAmong _ _ => rawOut
          | _ => if rawOut.amount == 0 then .fixed #[] else rawOut
        { base with
          output := normOut
          restriction := mp.restriction.map (fun r => (r.resolveChosenSubtype o.status.chosenCreatureType).resolveChosenColor o.status.chosenColor)
          riders := mp.allRiders
          damageYou := mp.damageYou
          keepUntilEndOfTurn := mp.dontLoseUntilEot
          modeChoices := #[]
          extraEffect? := some { ab.effect with body := .bind v .noop rest } }
      | _ =>
        { base with
          output := .fixed #[]
          restriction := none
          riders := #[]
          damageYou := 0
          keepUntilEndOfTurn := false
          modeChoices := #[]
          extraEffect? := some ab.effect }

/-- Build a `ManaAbilityDef` from an evaluated Layer-6 `ActivatedAbility`
satisfying CR 605.1a (`isManaActivation`). Always returns `some` whenever
`isManaActivation ab` holds so no CR 605.1a mana ability is routed to the stack. -/
def manaAbilityDefOfActivated (g : Game) (o : GameObject) (i : Nat)
    (ab : ActivatedAbility) : Option ManaAbilityDef :=
  if !isManaActivation ab then none
  else
    let p := (g.controllerOf o).getD o.owner
    let maxX :=
      if ab.cost.removeAnyNumberPlusOne && o.isOnBattlefield then o.status.plusOnePlusOne
      else match ab.cost.items.findSome? (fun | .tapObjects (.count .chosenX) pred => some pred | _ => none) with
        | some tapPred =>
          let env : EvalEnv := { controller := p, sourceId := some o.id }
          ((g.permanentsOf p).filter fun cand =>
            (!ab.cost.tap || cand.id != o.id) && !cand.status.tapped &&
              EvalExpr.evalObjectPred g env (.live cand) tapPred).size
        | none => o.status.monstrosityX.getD 0
    let base : ManaAbilityDef := {
      ability := ab
      activatedIdx := some i
      output := .fixed #[]
      picks := costPicksWithSacrificeOther (costPicksOf ab) ab.cost.sacrificeAnotherCreatureOrArtifact
      hasUnmodeledCostItem := manaAbilityCostHasUnmodeledItems ab.cost
    }
    some (populateManaAbilityOutputs g p o base maxX)

/-- Every mana ability `o` has, read exclusively from its evaluated Layer-6
`activatedAbilitiesOf` (CR 305.6 / 305.7 / 605.1a / 613.1f). -/
def manaAbilityDefs (g : Game) (o : GameObject) : Array ManaAbilityDef :=
  let abs := g.activatedAbilitiesOf o
  (Array.finRange abs.size).filterMap fun i =>
    g.manaAbilityDefOfActivated o i.val (abs[i.val]'i.isLt)

/-- Re-evaluate a `removeAnyNumberPlusOne` mana ability definition at `chosenX := 0`
(when `o`'s existing +1/+1 counters are reserved for an active proposed spell/ability
cost, CR 605.3a). -/
def manaAbilityDefAtZeroPlusOnes (g : Game) (p : PlayerId) (o : GameObject)
    (d : ManaAbilityDef) : ManaAbilityDef :=
  if !d.removeAnyNumberPlusOne then d
  else populateManaAbilityOutputs g p o d 0

/-- Effective mana cost of mana ability `d` on `o` for `p`, applying
`activationManaCost` reductions. -/
def manaAbilityEffectiveCost (g : Game) (p : PlayerId) (o : GameObject) (d : ManaAbilityDef) : ManaCost :=
  g.activationManaCost p d.ability (some o)

/-- Number of mana symbols on `card` matching `col?` (`none` counts all symbols). -/
def manaSymbolsCountFor (g : Game) (card : GameObject) (col? : Option Color) : Nat :=
  match col? with
  | some c => (g.baseCard card).manaCost.symbolsIncludingColor c
  | none => (g.baseCard card).manaCost.symbols.size

/-- Whether `card` in `p`'s graveyard satisfies an `exileManaSymbols?` cost predicate. -/
def exileManaSymbolsCardOk (g : Game) (p : PlayerId) (srcId : ObjectId)
    (col? : Option Color) (pred : ObjectPred) (card : GameObject) : Bool :=
  card.zone == .graveyard p && isDiscardableCard card &&
    EvalExpr.evalObjectPred g { controller := p, sourceId := some srcId } (.live card) pred &&
    (match col? with
     | some c => (g.colors card).contains c
     | none => true)

/-- Whether `p` has enough eligible cards in their graveyard to pay an
`exileManaSymbols?` cost (excluding `excludedIds`). -/
def canPayExileManaSymbols (g : Game) (p : PlayerId) (srcId : ObjectId)
    (col? : Option Color) (minSyms : Nat) (pred : ObjectPred)
    (excludedIds : Array ObjectId := #[]) : Bool :=
  if minSyms == 0 then true
  else
    let eligible :=
      (((g.findPlayer? p).map (·.graveyard)).getD #[]).filterMap fun cid =>
        if excludedIds.contains cid then none
        else
          (g.findObject? cid).bind fun card =>
            if g.exileManaSymbolsCardOk p srcId col? pred card then some card else none
    let total := eligible.foldl (fun acc card => acc + g.manaSymbolsCountFor card col?) 0
    !eligible.isEmpty && total ≥ minSyms

/-- Multiplicative mana factor when `p` taps a permanent (`tappedSource?`) for mana
(CR 106.12 / 614.1a, e.g. Nyxbloom Ancient, Virtue of Strength). Multiple instances
multiply cumulatively (e.g. two = 9×). -/
def tappedManaMultiplier (g : Game) (p : PlayerId)
    (tappedSource? : Option GameObject := none) : Nat :=
  (g.boardStaticsCandidates staticHasTappedManaRepl).foldl (fun acc o =>
    let ctrl := (g.controllerOf o).getD o.owner
    if !g.stillInGame ctrl then acc
    else
      let env : EvalEnv := { controller := ctrl, sourceId := some o.id }
      (g.staticAbilities o).foldl (fun acc ab =>
        match ab with
        | .replacement cond? (.multiplyTappedMana who factor srcPred?) =>
          let srcOk :=
            srcPred?.all fun sp =>
              tappedSource?.any fun src => EvalExpr.evalObjectPred g env (.live src) sp
          if factor > 1 && cond?.all (EvalExpr.evalCondition g env) &&
              EvalExpr.matchesPlayerFilter g env who p && srcOk then
            acc * factor
          else acc
        | _ => acc) acc) 1

/-- Repeat each produced `ManaType` `mult` times (`mult ≤ 1` is identity). -/
def scaleManaTypes (mult : Nat) (ts : Array ManaType) : Array ManaType :=
  if mult <= 1 || ts.isEmpty then ts
  else ts.foldl (fun acc t => acc ++ Array.replicate mult t) #[]

/-- Collect all active `.multiplyTappedMana` and `.replaceTappedMana` static replacement
candidates applicable when `p` taps `tappedSource?` for `curMana` (CR 106.12b / 616.1). -/
private def collectTappedManaCandidates (g : Game) (p : PlayerId)
    (tappedSource? : Option GameObject) (curMana : Array ManaType) :
    Array (ReplacementCandidate × (Nat ⊕ ManaType)) :=
  if curMana.isEmpty then #[]
  else
    let cands := g.boardStaticsCandidates staticHasTappedManaRepl
    if cands.isEmpty then #[]
    else Id.run do
    let mut specs : Array (ReplacementCandidate × (Nat ⊕ ManaType)) := #[]
    for o in cands do
      let srcCtrl := (g.controllerOf o).getD o.owner
      if g.stillInGame srcCtrl then
        let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
        for ab in g.staticAbilities o do
          match ab with
          | .replacement cond? rspec =>
            if cond?.all (EvalExpr.evalCondition g env) then
              for sp in rspec.flatten do
                match sp with
                | .multiplyTappedMana who factor srcPred? =>
                  let srcOk :=
                    srcPred?.all fun sp =>
                      tappedSource?.any fun src => EvalExpr.evalObjectPred g env (.live src) sp
                  if factor > 1 && EvalExpr.matchesPlayerFilter g env who p && srcOk then
                    let spec : ReplacementSpec :=
                      { id := { kind := .multiplyTappedMana, object := some o.id }
                        source := some o.id
                        controller := some srcCtrl
                        affectedPlayer := p
                        kind := .multiplyTappedMana factor }
                    specs := specs.push
                      ((ReplacementOrPrevention.replacement spec).toCandidate, Sum.inl factor)
                | .replaceTappedMana srcPred replMana minAmt =>
                  let srcOk :=
                    tappedSource?.any fun src => EvalExpr.evalObjectPred g env (.live src) srcPred
                  if curMana.size ≥ minAmt && srcOk then
                    let spec : ReplacementSpec :=
                      { id := { kind := .replaceTappedMana, object := some o.id }
                        source := some o.id
                        controller := some srcCtrl
                        affectedPlayer := p
                        kind := .replaceTappedMana replMana minAmt }
                    specs := specs.push
                      ((ReplacementOrPrevention.replacement spec).toCandidate, Sum.inr replMana)
                | _ => pure ()
          | _ => pure ()
    return specs

/-- Run the CR 616.1 / 106.12b replacement loop for tapping a permanent (`tappedSource?`)
for `mana` across all active `.multiplyTappedMana` (Nyxbloom Ancient, Virtue of Strength)
and `.replaceTappedMana` (Contamination, Damping Sphere) static replacement effects.
Returns `(resultingMana, appliedIds, pendingChoice?)`. -/
def applyTappedManaReplacements (g : Game) (p : PlayerId)
    (tappedSource? : Option GameObject) (mana : Array ManaType) :
    Array ManaType × Array ReplacementId × Option (PlayerId × Array ReplacementId) :=
  if mana.isEmpty then (mana, #[], none)
  else
    let loop :=
      g.runReplacementLoopPure (α := Array ManaType) (β := Nat ⊕ ManaType)
        (init := mana)
        (maxSteps := 32)
        (collectCandidates := fun curMana => g.collectTappedManaCandidates p tappedSource? curMana)
        (applyChosen := fun curMana _ action =>
          match action with
          | Sum.inl factor => scaleManaTypes factor curMana
          | Sum.inr replMana => #[replMana])
    (loop.state, loop.applied, loop.choice?)

private def collectTappedManaOutcomesGo (g : Game) (p : PlayerId)
    (tappedSource? : Option GameObject) :
    Nat → Array ManaType → Array ReplacementId → Array ReplacementId →
      Array (Array ManaType) → Array (Array ManaType)
  | 0, curMana, _, _, acc =>
    if acc.contains curMana then acc else acc.push curMana
  | fuel + 1, curMana, applied, order, acc =>
    if curMana.isEmpty then
      if acc.contains curMana then acc else acc.push curMana
    else
      let pairs := g.collectTappedManaCandidates p tappedSource? curMana
      let candidates := pairs.map Prod.fst
      match g.selectNextReplacementStep candidates applied order with
      | .none =>
        if acc.contains curMana then acc else acc.push curMana
      | .chosen chosen ord' =>
        match pairs.find? (fun (c, _) => c.id == chosen.id) with
        | none => if acc.contains curMana then acc else acc.push curMana
        | some (_, action) =>
          let nextMana :=
            match action with
            | Sum.inl factor => scaleManaTypes factor curMana
            | Sum.inr replMana => #[replMana]
          collectTappedManaOutcomesGo g p tappedSource? fuel nextMana (applied.push chosen.id) ord' acc
      | .needChoice _ choices ord' =>
        -- Explore `replaceTappedMana` choices before `multiplyTappedMana` so index 0
        -- preserves `effectiveTappedMana`'s preferred projection (e.g. Ancient Tomb +
        -- Nyxbloom Ancient + Damping Sphere -> {C}{C}{C}), while deduplicating choices
        -- with identical semantic `ReplacementKind` to bound branching.
        let orderedChoices :=
          (choices.filter (·.kind == .replaceTappedMana)) ++
          (choices.filter (·.kind != .replaceTappedMana))
        let distinctChoices : Array (ReplacementId × (Nat ⊕ ManaType)) := Id.run do
          let mut out : Array (ReplacementId × (Nat ⊕ ManaType)) := #[]
          let mut seenKinds : Array ReplacementKind := #[]
          for cid in orderedChoices do
            if let some (cand, action) := pairs.find? (fun (c, _) => c.id == cid) then
              match cand.spec with
              | .replacement s =>
                if !seenKinds.contains s.kind then
                  seenKinds := seenKinds.push s.kind
                  out := out.push (cid, action)
              | .prevention _ =>
                out := out.push (cid, action)
          return out
        distinctChoices.foldl (fun curAcc (cid, action) =>
          if curAcc.size ≥ 16 then curAcc
          else
            let nextMana :=
              match action with
              | Sum.inl factor => scaleManaTypes factor curMana
              | Sum.inr replMana => #[replMana]
            collectTappedManaOutcomesGo g p tappedSource? fuel nextMana (applied.push cid) ord' curAcc) acc

/-- Enumerate all distinct reachable tapped-mana outcomes across legal CR 616.1
replacement orderings (for example, Forest + Contamination + Nyxbloom Ancient +
Damping Sphere legally yields both `{C}` and `{B}`). Index 0 applies
`replaceTappedMana` before `multiplyTappedMana` when non-commuting choices tie. -/
def effectiveTappedManaOutcomes (g : Game) (p : PlayerId)
    (tappedSource? : Option GameObject) (mana : Array ManaType) : Array (Array ManaType) :=
  if mana.isEmpty then #[mana]
  else
    let out := collectTappedManaOutcomesGo g p tappedSource? 32 mana #[] g.replacementOrder #[]
    if out.isEmpty then #[mana] else out

/-- Single-outcome solver projection of `applyTappedManaReplacements`: returns
the first outcome from `effectiveTappedManaOutcomes` (applying `replaceTappedMana`
before `multiplyTappedMana` on non-commuting ties). Multi-outcome solver callers
should use `effectiveTappedManaOutcomes`. -/
def effectiveTappedMana (g : Game) (p : PlayerId)
    (tappedSource? : Option GameObject) (mana : Array ManaType) : Array ManaType :=
  if mana.isEmpty then mana
  else (g.effectiveTappedManaOutcomes p tappedSource? mana)[0]?.getD mana

/-- Validate that `o` is in the activation zone required by `ab` for `p`
(CR 113.6 / 602.5 / 605.3). Shared by `validateActivationCore`,
`activateManaAbility`, and `Activation.validateActivation`. -/
def validateActivationZone (g : Game) (p : PlayerId) (o : GameObject) (ab : ActivatedAbility)
    (isMana : Bool := false) : Except String Unit := do
  let _ := isMana
  let oname := fun () => g.name o
  let fromGy := ab.isFromGraveyard
  let fromHand := ab.isFromHand
  let fromExile := ab.isFromExile
  let fromCmd := ab.activeZones.contains .command
  if (fromGy && fromHand) || (fromGy && fromExile) || (fromHand && fromExile) ||
      (fromCmd && (fromGy || fromExile)) then
    throw s!"{oname ()}'s ability has conflicting activation zones"
  if (fromGy || fromHand || fromExile || fromCmd) && ab.needsBattlefieldSource then
    throw s!"{oname ()}'s ability has a battlefield cost that can't be paid from that zone"
  if fromHand && fromCmd then
    let inHand := o.zone == .hand o.owner && o.owner == p && isDiscardableCard o
    let inCmd := o.zone == .command && o.owner == p && !(g.baseCard o).types.isEmpty && isDiscardableCard o
    if !inHand && !inCmd then
      throw s!"{oname ()}'s ability can be activated only from your hand or the command zone"
  else if fromCmd then
    if !(o.zone == .command && o.owner == p && isDiscardableCard o) then
      throw s!"{oname ()}'s ability can be activated only from the command zone"
  else if fromGy then
    if !(o.zone == .graveyard o.owner && o.owner == p && isDiscardableCard o) then
      throw s!"{oname ()}'s ability can be activated only from the graveyard"
  else if fromHand then
    if !(o.zone == .hand o.owner && o.owner == p && isDiscardableCard o) then
      throw s!"{oname ()}'s ability can be activated only from your hand"
  else if fromExile then
    if !(o.zone == .exile && o.owner == p && isDiscardableCard o) then
      throw s!"{oname ()}'s ability can be activated only while it is exiled"
  else
    if !o.isOnBattlefield then
      throw s!"{oname ()} is not on the battlefield"
    if ab.opponentsOnlyCanActivate then
      if !((g.controllerOf o).any fun ctrl => ctrl != p && !g.areTeammates ctrl p) then
        throw s!"Only opponents of {oname ()}'s controller may activate this ability"
    else if !ab.anyPlayerCanActivate && !g.controlledBy o p then
      throw "You don't control that permanent"

/-- Shared timing, boast, condition, turn/lifetime-limit, self-sacrifice, and
counter legality checks across CR 605 mana abilities (`manaAbilityDefUsable` /
`activateManaAbility`) and CR 602 non-mana abilities (`Activation.validateActivation`). -/
def validateActivationRules (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (resolvedIdx? : Option Nat)
    (isMana : Bool := false) : Except String Unit := do
  if g.cantActivateAbilitiesThisTurn p then
    throw s!"{g.playerName p} can't activate abilities this turn"
  let oname := fun () => g.name o
  if g.cantActivateAbilitiesOfObject o (isMana := isMana) (activator? := some p) then
    throw s!"{oname ()}'s activated abilities can't be activated"
  if ab.isBoast then
    let boastUsed :=
      if isMana then false
      else
        match resolvedIdx? with
        | some i => g.abilityActivationsThisTurn o.id i (isBoast := true) > 0
        | none => g.boastUsedThisTurn o.id
    if !g.declaredAsAttackerThisTurn o.id || boastUsed then
      throw s!"{oname ()}'s boast ability can be activated only if it attacked this turn and only once each turn"
  if ab.isForecast then
    if g.step != .upkeep || !g.isOnActiveTeam o.owner then
      throw s!"{oname ()}'s forecast ability can be activated only during its owner's upkeep step (CR 702.57b)"
    let forecastUsed :=
      match resolvedIdx? with
      | some i => g.abilityActivationsThisTurn o.id i
      | none => g.activationsThisTurn o.id
    if forecastUsed > 0 then
      throw s!"{oname ()}'s forecast ability can be activated only once each turn (CR 702.57b)"
  if let some lim := ab.turnLimit? then
    let used :=
      match resolvedIdx? with
      | some i => g.abilityActivationsThisTurn o.id i (isBoast := ab.isBoast)
      | none => g.activationsThisTurn o.id
    if used ≥ lim then
      if ab.isBoast then
        throw s!"{oname ()}'s boast ability can be activated only if it attacked this turn and only once each turn"
      else if lim == 1 then
        throw s!"{oname ()}'s ability can be activated only once each turn"
      else
        throw s!"{oname ()}'s ability can be activated no more than {lim} times each turn"
  if ab.isPowerUp && g.powerUpsForbidden then
    throw "Power-up abilities can't be activated during this extra turn"
  if let some lim := ab.lifetimeLimit? then
    let effLim := if ab.isPowerUp then g.powerUpActivationLimit p (some o) else lim
    let used :=
      match resolvedIdx? with
      | some i => g.abilityActivationsSinceEntered o.id i (isPowerUp := ab.isPowerUp) (isExhaust := ab.isExhaust)
      | none =>
        if ab.isPowerUp then Nat.max (g.powerUpActivations o.id) (if g.powerUpUsed o.id then 1 else 0)
        else if ab.isExhaust && g.exhaustUsed o.id then 1
        else 0
    if used ≥ effLim && !(ab.isExhaust && g.mayActivateExhaustAsUnused p) then
      if ab.isExhaust then
        throw s!"{oname ()}'s exhaust ability can be activated only once (CR 702.177)"
      else if ab.isPowerUp then
        throw s!"{oname ()}'s power-up ability can be activated only once"
      else
        throw s!"{oname ()}'s ability can be activated only once"
  match ab.timing with
  | .sorcery =>
    let equipAsInstant :=
      ab.isEquip && !ab.isReconfigure &&
        g.battlefieldAndEmblems.any fun src =>
          let srcCtrl := g.you src
          (g.staticAbilities src).any fun sa =>
            sa.anyRule fun cond? r =>
              cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
                match r with
                | .play (.activateEquipAsInstant who) =>
                  (EvalExpr.evalPlayerFilter g { controller := srcCtrl, sourceId := some src.id } who).contains p
                | _ => false
    if !g.asSorcery? p && !equipAsInstant then
      throw s!"{oname ()}'s ability can be activated only as a sorcery"
  | .loyalty =>
    if isMana && !g.asSorcery? p then
      throw s!"{oname ()}'s ability can be activated only as a sorcery"
  | .instant => pure ()
  if let some cond := ab.condition? then
    if !EvalExpr.evalActivationCondition g p o.id (some cond) then
      if cond == .isYourTurn then
        throw s!"{oname ()}'s ability can be activated only during your turn"
      else if isMana && cond == ActivatedAbility.condEnteredThisTurnOrControlBasicLand then
        throw s!"{oname ()}'s colored mana ability can be activated only if this land entered this turn or if you control a basic land"
      else if isMana then
        throw s!"{oname ()}'s ability can't be activated now (its \"Activate only if\" condition isn't met)"
      else
        throw s!"{oname ()}'s ability can be activated only if {ToOracle.toOracle { capitalize := false } cond}"

/-- Whether `d` is a plain `{T}` mana ability after `activationManaCost`
reductions on `o` for `p`. -/
def isPlainTapManaAbilityDef (g : Game) (p : PlayerId) (o : GameObject) (d : ManaAbilityDef) : Bool :=
  d.isPlainTapWithCost (g.manaAbilityEffectiveCost p o d)


/-- Usability check specialized for plain `{T}` mana abilities (where
`isPlainTapManaAbilityDef` already guarantees no crew, choice-pick,
exile-symbol, life, counter, self-removal, or `{X}` costs). -/
def plainTapManaAbilityDefUsable (g : Game) (p : PlayerId) (o : GameObject)
    (d : ManaAbilityDef) : Bool :=
  (g.validateActivationZone p o d.ability (isMana := true)).isOk &&
    (g.validateActivationRules p o d.ability d.activatedIdx (isMana := true)).isOk &&
    g.stillInGame p

/-- Mana types `o` can currently add with plain `{T}` mana abilities. -/
def manaAbilitiesOf (g : Game) (o : GameObject) : Array ManaType :=
  let p := (g.controllerOf o).getD o.owner
  (g.manaAbilityDefs o).foldl (fun acc d =>
    if g.isPlainTapManaAbilityDef p o d && g.plainTapManaAbilityDefUsable p o d then
      d.output.producibleTypes.foldl (fun acc t => if acc.contains t then acc else acc.push t) acc
    else acc) #[]

/-- `p` may activate abilities of creatures they control as though those
creatures had haste (Shang-Chi, Master of Kung Fu; MSH 280). -/
def activatesAsThoughHaste (g : Game) (p : PlayerId) : Bool :=
  if g.battlefield.isEmpty then false
  else
    (g.boardStaticsCandidates staticHasActivateAsThoughHaste).any fun o =>
    o.isOnBattlefield &&
      let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
      (g.staticAbilities o).any fun ab =>
        ab.anyRule fun cond? r =>
          match r with
          | .player (.activateAsThoughHaste who _) =>
            cond?.all (EvalExpr.evalCondition g env) &&
              EvalExpr.matchesPlayerFilter g env who p
          | _ => false

/-- Whether `p` can currently tap `o` for a plain `{T}` mana ability (CR 302.6 / 605.3). -/
def canTapForPlainMana (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  o.isOnBattlefield && g.controlledBy o p && !o.status.tapped &&
    !(g.manaAbilitiesOf o).isEmpty &&
    !(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p))


end Game
end Mtg.Engine
