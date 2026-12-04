import Mtg.Engine.Card.ExprPrint
import Mtg.Engine.Game.ActivationCosts.Search
import Mtg.Engine.Game.Timing

/-!
# Mana Ability Definitions, Evaluation, Validation & Tap Queries (`Game.ManaAbilities.Defs`)

Pure mana-ability data definitions (`ManaAbilityMode`, `ManaAbilityDef`,
`TapManaChoice`), symbolic mana evaluation (`evalManaPalette`, `evalManaSpec`,
`intrinsicLandMana`, `landsCouldProduce`), activation zone/rule validation
(`validateActivationZone`, `validateActivationRules`, `manaAbilityDefUsable`,
`canTapForPlainMana`, `canActivateManaAbility`), triggered tap-for-mana queries
(`triggeredTapForManaUnits`), spending restrictions (`proposedManaSpend`,
`restrictionAllowsProposed`), and tap-choice ranking/enumeration
(`manaAbilityIndexForWithDefs`, `manaAbilityIndexFor`, `extraMountainRedFromTap`,
`tapChoicesForSource`).
-/

namespace Mtg.Engine
namespace Game

/-- Extra lifetime power-up activations granted by Wonder Man (MSH). -/
def grantsExtraPowerUp (g : Game) (o : GameObject) : Bool :=
  let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
  (g.staticAbilities o).any fun ab =>
    ab.anyRule fun cond? r =>
      match r with
      | .player (.extraAbilityActivation .powerUp _ n) =>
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
              | .player (.extraAbilityActivation .powerUp sc n) =>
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
  g.battlefieldAndEmblems.foldl (fun acc o =>
    let srcCtrl := (g.controllerOf o).getD o.owner
    let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
    (g.staticAbilities o).foldl (fun acc ab =>
      match ab with
      | .costModifier cond? (.abilities act (some .powerUp) sc none none) (.reduceGeneric amt) =>
        if EvalExpr.matchesPlayerFilter g env act p &&
            cond?.all (EvalExpr.evalCondition g env) &&
            srcObj?.any (fun s => EvalExpr.evalObjectPred g env (.live s) sc.pred) then
          acc + (EvalExpr.evalValue g env amt).toNat
        else acc
      | _ => acc) acc) 0

def activationManaCost (g : Game) (p : PlayerId) (ab : ActivatedAbility)
    (source : Option GameObject := none) (chosenX : Option Nat := none)
    (targets : Array Target := #[]) : ManaCost :=
  let withX (cost : ManaCost) : ManaCost :=
    match chosenX with
    | some x => cost.substituteX x
    | none => cost
  let firstEquipFree :=
    ab.isEquip && g.loggedEquipActivations p == 0 &&
      g.battlefieldAndEmblems.any (fun o =>
        let srcCtrl := (g.controllerOf o).getD o.owner
        let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
        (g.staticAbilities o).any fun sab =>
          match sab with
          | .costModifier cond? (.abilities act (some (.equip _)) sc none (some 1)) .alternativeFree =>
            EvalExpr.matchesPlayerFilter g env act p &&
              cond?.all (EvalExpr.evalCondition g env) &&
              source.all (fun s => EvalExpr.evalObjectPred g env (.live s) sc.pred)
          | _ => false)
  let generalAbRed : Nat :=
    if ab.isPowerUp then 0
    else
      g.battlefieldAndEmblems.foldl (fun acc o =>
        let srcCtrl := (g.controllerOf o).getD o.owner
        let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
        (g.staticAbilities o).foldl (fun acc sab =>
          match sab with
          | .costModifier cond? (.abilities act tag? sc none none) (.reduceGeneric amt) =>
            let tagOk := match tag? with
              | none => true
              | some t => ab.tag? == some t || (match t with | .equip _ => ab.isEquip | _ => false)
            if tagOk && EvalExpr.matchesPlayerFilter g env act p &&
                cond?.all (EvalExpr.evalCondition g env) &&
                source.any (fun s => EvalExpr.evalObjectPred g env (.live s) sc.pred) then
              acc + (EvalExpr.evalValue g env amt).toNat
            else acc
          | _ => acc) acc) 0
  let declRed : Nat :=
    if ab.costReductions.isEmpty then 0
    else EvalExpr.evalActivationCostReductions g p (source.map (·.id)) ab.costReductions targets
  let cost :=
    if firstEquipFree then ManaCost.empty
    else if ab.isPowerUp then
      match source with
      | some o =>
        let afterEnter :=
          if g.loggedEntered o.id then
            ab.cost.mana.reduceByCost (g.copiableValues o).manaCost
          else ab.cost.mana
        (withX afterEnter).reduceGeneric (g.hulkPowerUpGenericReduction p o.id + declRed)
      | none => (withX ab.cost.mana).reduceGeneric declRed
    else if declRed + generalAbRed > 0 then
      (withX ab.cost.mana).reduceGeneric (declRed + generalAbRed)
    else withX ab.cost.mana
  ManaCost.afterReduction ab.cost.mana cost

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
@[inline] def cost (d : ManaAbilityDef) : ManaCost := d.ability.cost.mana
@[inline] def payLife (d : ManaAbilityDef) : Nat := d.ability.cost.payLife
@[inline] def sacrificeSelf (d : ManaAbilityDef) : Bool := d.ability.cost.sacrificeSource
@[inline] def exileSelf (d : ManaAbilityDef) : Bool := d.ability.cost.exileSourceFromBattlefield
@[inline] def fromHand (d : ManaAbilityDef) : Bool := d.ability.isFromHand
@[inline] def fromGraveyard (d : ManaAbilityDef) : Bool := d.ability.isFromGraveyard
@[inline] def exileSelfFromHand (d : ManaAbilityDef) : Bool := d.ability.cost.exileSourceFromHand
@[inline] def exileSelfFromGraveyard (d : ManaAbilityDef) : Bool := d.ability.cost.exileSourceFromGraveyard
@[inline] def discardSelf (d : ManaAbilityDef) : Bool := d.ability.cost.discardSource
@[inline] def removeStoryCounter (d : ManaAbilityDef) : Bool := d.ability.cost.removeStoryCounter
@[inline] def removeIndestructibleCounter (d : ManaAbilityDef) : Bool := d.ability.cost.removeIndestructibleCounter
@[inline] def removeAnyNumberPlusOne (d : ManaAbilityDef) : Bool := d.ability.cost.removeAnyNumberPlusOne
@[inline] def putStunCounterOnSource (d : ManaAbilityDef) : Bool := d.ability.cost.putStunCounterOnSource
@[inline] def crewPower? (d : ManaAbilityDef) : Option Nat := d.ability.cost.crewPower?
@[inline] def crewExcludesSelf (d : ManaAbilityDef) : Bool := Game.crewExcludesSelf d.ability.cost
@[inline] def exileManaSymbols? (d : ManaAbilityDef) : Option (Option Color × Nat × ObjectPred) := d.ability.cost.exileManaSymbols?
@[inline] def turnLimit? (d : ManaAbilityDef) : Option Nat := d.ability.turnLimit?
@[inline] def lifetimeLimit? (d : ManaAbilityDef) : Option Nat := d.ability.lifetimeLimit?
@[inline] def isPowerUp (d : ManaAbilityDef) : Bool := d.ability.isPowerUp
@[inline] def isExhaust (d : ManaAbilityDef) : Bool := d.ability.isExhaust
@[inline] def isBoast (d : ManaAbilityDef) : Bool := d.ability.isBoast

/-- Whether paying `d`'s cost moves its source out of its current zone. -/
def removesSource (d : ManaAbilityDef) : Bool :=
  d.sacrificeSelf || d.exileSelf || d.exileSelfFromHand ||
    d.exileSelfFromGraveyard || d.discardSelf

/-- Whether `d` has variable/multi-object extra costs requiring `activateManaAbility`. -/
def hasExtraInteractiveCost (d : ManaAbilityDef) : Bool :=
  d.removeAnyNumberPlusOne || d.crewPower?.isSome || d.exileManaSymbols?.isSome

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
    !d.removeStoryCounter && !d.removeIndestructibleCounter && !d.putStunCounterOnSource &&
    d.picks.isEmpty && d.modeChoices.isEmpty && d.extraEffect?.isNone &&
    !effCost.includesManaPayment && !effCost.containsX && d.payLife == 0 && d.damageYou == 0 &&
    d.turnLimit?.isNone && d.lifetimeLimit?.isNone &&
    !d.isExhaust && !d.isPowerUp && !d.isBoast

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
private def manaAbilityCostItemModeled : CostItem → Bool
  | .mana _ => true
  | .tapSelf => true
  | .payLife (.const n) => n ≥ 0
  | .sacrifice (.count (.const 1)) .self => true
  | .sacrifice (.count (.const n)) (.filter _) => n > 0
  | .discard (.count (.const 1)) .self => true
  | .discard (.count (.const n)) .hand => n > 0
  | .discard (.count (.const n)) (.matching _) => n > 0
  | .exile (.count (.const 1)) zones .self false =>
    zones.zones.size == 1 &&
      (zones.zones.contains .battlefield || zones.zones.contains .hand || zones.zones.contains .graveyard)
  | .exile (.totalManaSymbolsAtLeast _ (.const n)) zones (.filter _) false =>
    n ≥ 0 && zones.zones == #[.graveyard]
  | .exile (.count (.const n)) zones (.filter _) false =>
    n > 0 && !zones.zones.isEmpty &&
      zones.zones.all (fun z => z == .graveyard || z == .hand || z == .battlefield)
  | .tapObjects (.count (.const n)) _ => n > 0
  | .tapObjects (.totalPowerAtLeast (.const n)) pred =>
    n ≥ 0 &&
      (pred == .all #[.hasType .creature, .tapped false, .controlledBy .you] ||
        pred == .all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you] ||
        pred == .all #[.hasType .creature, .otherThan .this, .tapped false, .controlledBy .you])
  | .removeCounters (.count (.const 1)) (some .story) .self => true
  | .removeCounters (.count (.const 1)) (some .indestructible) .self => true
  | .removeCounters (.count (.const 1)) (some _) (.filter _) => true
  | .removeCounters .anyNumber (some .plusOnePlusOne) .self => true
  | .putCounters (.const 1) .stun .self => true
  | .returnToHand (.count (.const n)) (.filter _) => n > 0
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
private def manaAbilityCostHasUnmodeledItems (c : CostSpec) : Bool :=
  if c.items.any (fun item => !manaAbilityCostItemModeled item) then true
  else
    let cnt (p : CostItem → Bool) : Nat := (c.items.filter p).size
    let isSacOtherCreatArt : CostItem → Bool
      | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))
      | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .artifact, .hasType .creature]])) => true
      | _ => false
    cnt (fun | .tapObjects (.totalPowerAtLeast _) _ => true | _ => false) > 1 ||
      cnt (fun | .exile (.totalManaSymbolsAtLeast _ _) _ _ _ => true | _ => false) > 1 ||
      cnt (fun | .removeCounters (.count (.const 1)) (some .story) .self => true | _ => false) > 1 ||
      cnt (fun | .removeCounters (.count (.const 1)) (some .indestructible) .self => true | _ => false) > 1 ||
      cnt (fun | .removeCounters .anyNumber (some .plusOnePlusOne) .self => true | _ => false) > 1 ||
      cnt (fun | .putCounters (.const 1) .stun .self => true | _ => false) > 1 ||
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
        let maxX := if ab.cost.removeAnyNumberPlusOne then o.status.plusOnePlusOne else 0
        let env : EvalEnv := { controller := p, sourceId := some o.id, chosenX := maxX }
        ab.allModes.foldl (fun acc m =>
          match m.manaProduction? with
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
    (mode : Effect) (chosenX : Nat := 0) :
    ManaAbilityMode :=
  match mode.manaProduction? with
  | some mp =>
    let env : EvalEnv := { controller := p, sourceId := some o.id, chosenX := chosenX }
    { effect := mode
      output? := some (g.evalManaSpec env mp.spec)
      restriction := mp.restriction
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
      if manaOuts.size == 1 then manaOuts[0]!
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
    let maxX := if ab.cost.removeAnyNumberPlusOne && o.isOnBattlefield then o.status.plusOnePlusOne else 0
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
  (List.range abs.size).toArray.filterMap fun i =>
    g.manaAbilityDefOfActivated o i abs[i]!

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
      (g.player p).graveyard.filterMap fun cid =>
        if excludedIds.contains cid then none
        else
          (g.findObject? cid).bind fun card =>
            if g.exileManaSymbolsCardOk p srcId col? pred card then some card else none
    let total := eligible.foldl (fun acc card => acc + g.manaSymbolsCountFor card col?) 0
    !eligible.isEmpty && total ≥ minSyms

/-- Validate that `o` is in the activation zone required by `ab` for `p`
(CR 113.6 / 602.5 / 605.3). Shared by `manaAbilitySourceZoneOk`,
`validateActivationCore`, `activateManaAbility`, and `Activation.validateActivation`. -/
def validateActivationZone (g : Game) (p : PlayerId) (o : GameObject) (ab : ActivatedAbility)
    (isMana : Bool := false) : Except String Unit := do
  let oname := g.name o
  let fromGy := ab.isFromGraveyard
  let fromHand := ab.isFromHand
  let fromExile := ab.isFromExile
  if (fromGy && fromHand) || (fromGy && fromExile) || (fromHand && fromExile) then
    throw s!"{oname}'s ability has conflicting activation zones"
  if (fromGy || fromHand || fromExile) && ab.needsBattlefieldSource then
    throw s!"{oname}'s ability has a battlefield cost that can't be paid from that zone"
  if fromGy then
    if !(o.zone == .graveyard o.owner && o.owner == p && isDiscardableCard o) then
      throw s!"{oname}'s ability can be activated only from the graveyard"
  else if fromHand then
    if !(o.zone == .hand o.owner && o.owner == p && isDiscardableCard o) then
      throw s!"{oname}'s ability can be activated only from your hand"
  else if fromExile then
    if !(o.zone == .exile && o.owner == p && isDiscardableCard o) then
      throw s!"{oname}'s ability can be activated only while it is exiled"
  else
    if !isMana && !o.isOnBattlefield then
      throw s!"{oname} is not on the battlefield"
    if !g.controlledBy o p || !o.isOnBattlefield then
      throw "You don't control that permanent"

/-- Shared timing, boast, condition, turn/lifetime-limit, self-sacrifice, and
counter legality checks across CR 605 mana abilities (`manaAbilityDefUsable` /
`activateManaAbility`) and CR 602 non-mana abilities (`Activation.validateActivation`). -/
def validateActivationRules (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (resolvedIdx? : Option Nat)
    (isMana : Bool := false) : Except String Unit := do
  let oname := g.name o
  if ab.isBoast then
    let boastUsed :=
      if isMana then false
      else
        match resolvedIdx? with
        | some i => g.abilityActivationsThisTurn o.id i (isBoast := true) > 0
        | none => g.boastUsedThisTurn o.id
    if !g.declaredAsAttackerThisTurn o.id || boastUsed then
      throw s!"{oname}'s boast ability can be activated only if it attacked this turn and only once each turn"
  if let some lim := ab.turnLimit? then
    let used :=
      match resolvedIdx? with
      | some i => g.abilityActivationsThisTurn o.id i (isBoast := ab.isBoast)
      | none => g.activationsThisTurn o.id
    if used ≥ lim then
      if ab.isBoast then
        throw s!"{oname}'s boast ability can be activated only if it attacked this turn and only once each turn"
      else if lim == 1 then
        throw s!"{oname}'s ability can be activated only once each turn"
      else
        throw s!"{oname}'s ability can be activated no more than {lim} times each turn"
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
    if used ≥ effLim then
      if ab.isExhaust then
        throw s!"{oname}'s exhaust ability can be activated only once (CR 702.177)"
      else if ab.isPowerUp then
        throw s!"{oname}'s power-up ability can be activated only once"
      else
        throw s!"{oname}'s ability can be activated only once"
  match ab.timing with
  | .sorcery =>
    if !g.asSorcery? p then
      throw s!"{oname}'s ability can be activated only as a sorcery"
  | .loyalty =>
    if isMana && !g.asSorcery? p then
      throw s!"{oname}'s ability can be activated only as a sorcery"
  | .instant => pure ()
  if let some cond := ab.condition? then
    if !EvalExpr.evalActivationCondition g p o.id (some cond) then
      if cond == .isYourTurn then
        throw s!"{oname}'s ability can be activated only during your turn"
      else if isMana && cond == ActivatedAbility.condEnteredThisTurnOrControlBasicLand then
        throw s!"{oname}'s colored mana ability can be activated only if this land entered this turn or if you control a basic land"
      else if isMana then
        throw s!"{oname}'s ability can't be activated now (its \"Activate only if\" condition isn't met)"
      else
        throw s!"{oname}'s ability can be activated only if {ToOracle.toOracle { capitalize := false } cond}"

/-- Whether `o` is in the activation zone required by `d` for `p` (CR 113.6 / 605.3). -/
def manaAbilitySourceZoneOk (g : Game) (p : PlayerId) (o : GameObject) (d : ManaAbilityDef) : Bool :=
  (g.validateActivationZone p o d.ability (isMana := true)).isOk

/-- Whether `d` is a plain `{T}` mana ability after `activationManaCost`
reductions on `o` for `p`. -/
def isPlainTapManaAbilityDef (g : Game) (p : PlayerId) (o : GameObject) (d : ManaAbilityDef) : Bool :=
  d.isPlainTapWithCost (g.manaAbilityEffectiveCost p o d)

/-- Whether mana ability `d` of object `o` currently satisfies its zone, timing,
frequency, condition, life, counter, crew, exile-symbol, and choice-cost
prerequisites for `p` (CR 605.3 / 602.5a / 702.177 / 702.193). -/
def manaAbilityDefUsable (g : Game) (p : PlayerId) (o : GameObject) (d : ManaAbilityDef) : Bool :=
  let sacOrExileBf := d.sacrificeSelf || d.exileSelf
  let discOrExileHand := d.discardSelf || d.exileSelfFromHand
  let crewOk : Bool :=
    match d.crewPower? with
    | some n =>
      o.isOnBattlefield &&
        (g.firstPayableCrewSelection? p o.id n d.picks
          (tapSource := d.tap) (sacrificeOrExileSource := sacOrExileBf)
          (discardOrExileHandSource := discOrExileHand)
          (excludeSelf := d.crewExcludesSelf)).isSome
    | none =>
      d.picks.isEmpty ||
        g.costPicksPayable p (some o.id) d.picks
          (tapSource := d.tap) (sacrificeOrExileSource := sacOrExileBf)
          (discardOrExileHandSource := discOrExileHand)
  let exileSymsOk : Bool :=
    match d.exileManaSymbols? with
    | some (col?, minSyms, pred) =>
      g.canPayExileManaSymbols p o.id col? minSyms pred
        (excludedIds := if d.exileSelfFromGraveyard then #[o.id] else #[])
    | none => true
  !d.hasUnmodeledCostItem &&
    !(d.sacrificeSelf && g.cantSacrificeObject p o) &&
    !(g.manaAbilityEffectiveCost p o d).containsX &&
    (g.validateActivationZone p o d.ability (isMana := true)).isOk &&
    (g.validateActivationRules p o d.ability d.activatedIdx (isMana := true)).isOk &&
    !(d.removeStoryCounter && o.status.story == 0) &&
    !(d.removeIndestructibleCounter && o.status.indestructibleCounters == 0) &&
    g.canPayLife p d.payLife &&
    crewOk &&
    exileSymsOk

/-- Mana types `o` can currently add with plain `{T}` mana abilities. -/
def manaAbilitiesOf (g : Game) (o : GameObject) : Array ManaType :=
  let p := (g.controllerOf o).getD o.owner
  (g.manaAbilityDefs o).foldl (fun acc d =>
    if g.isPlainTapManaAbilityDef p o d && g.manaAbilityDefUsable p o d then
      d.output.producibleTypes.foldl (fun acc t => if acc.contains t then acc else acc.push t) acc
    else acc) #[]

/-- Add `mana` to `p`'s pool with `r` and `riders` (CR 106.4 / 106.6 / 106.12). -/
def addRestrictedMana (pool : ManaPool) (mana : Array ManaType)
    (r : Option ManaSpendRestriction) (riders : Array SpellRiderSpec := #[])
    (source : Option ObjectId := none) (fromTreasure : Bool := false) : ManaPool :=
  mana.foldl (fun pool t =>
    pool.add t (restriction := r) (source := source) (fromTreasure := fromTreasure)
      (riders := riders)) pool

/-- `p` may activate abilities of creatures they control as though those
creatures had haste (Shang-Chi, Master of Kung Fu; MSH 280). -/
def activatesAsThoughHaste (g : Game) (p : PlayerId) : Bool :=
  g.battlefield.any fun o =>
    let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
    (g.staticAbilities o).any fun ab =>
      ab.anyRule fun cond? r =>
        match r with
        | .player (.activateAsThoughHaste who _) =>
          cond?.all (EvalExpr.evalCondition g env) &&
            EvalExpr.matchesPlayerFilter g env who p
        | _ => false

/-- Whether `p` can currently tap `o` for a plain `{T}` mana ability (CR 302.6 / 605.3). -/
@[export mtg_game_can_tap_for_plain_mana]
def canTapForPlainMana (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  o.isOnBattlefield && g.controlledBy o p && !o.status.tapped &&
    !(g.manaAbilitiesOf o).isEmpty &&
    !(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p))

/-- A player may activate mana abilities with priority, or while paying a
spell they are casting or another mana payment prompt (CR 605.3a / 601.2g / 608.2g). -/
def canActivateManaAbility (g : Game) (p : PlayerId) : Bool :=
  if g.over then false
  else if g.hasPriority p then true
  else
    match g.pending with
    | .activateManaAbilities caster =>
      caster == p && g.proposedSpell.all (·.cost.includesManaPayment)
    | .resolutionChoice q (.chooseBool _ cost? ..) =>
      q == p && cost?.any (·.hasMana)
    | .resolutionChoice q (.castDuringResolution spec) =>
      q == p && !spec.withoutPaying
    | .declareAttackers =>
      g.activePlayer == p &&
        (g.livingOpponents p).any (fun opp => g.attackTaxPerCreature opp.id > 0)
    | .payWard q _ cost _ =>
      q == p && cost.hasMana
    | _ => false

/-- Triggered tap-for-mana mana abilities (CR 106.12 / 605.1b / 605.4a, e.g. Forsaken Monument):
resolve immediately without using the stack when `p` taps `srcSnap` to activate a mana ability
that produces `baseMana`. -/
def triggeredTapForManaUnits (g : Game) (p : PlayerId) (srcSnap : EventObject)
    (baseMana : Array ManaType) : Array (PlayerId × Array ManaUnit) := Id.run do
  if baseMana.isEmpty then return #[]
  let mut out : Array (PlayerId × Array ManaUnit) := #[]
  for trigSrc in g.battlefield do
    let trigCtrl := (g.controllerOf trigSrc).getD trigSrc.owner
    if g.stillInGame trigCtrl then
      let env : EvalEnv := {
        controller := trigCtrl
        sourceId := some trigSrc.id
        triggerSubjectId := srcSnap.id
        triggerSubjectSnapshot := some srcSnap
      }
      for ab in g.triggeredAbilities trigSrc do
        if ab.isManaAbility then
          match ab.pattern with
          | .activateAbility who srcPred (.tappedForMana mType?) =>
            if EvalExpr.matchesPlayerFilter g env who p &&
                mType?.all (fun mt => baseMana.contains mt) &&
                EvalExpr.evalObjectPred g env (.lki srcSnap) srcPred &&
                ab.interveningIf?.all (EvalExpr.evalCondition g env) then
              match ab.effect.manaProduction? with
              | some mp =>
                let addTypes :=
                  match g.evalManaSpec env mp.spec with
                  | .fixed ts => ts
                  | .oneOf ts n => match ts[0]? with | some t => Array.replicate n t | none => #[]
                  | .combination ts n => match ts[0]? with | some t => Array.replicate n t | none => #[]
                  | .colorAmong ts incC => match ts[0]? with | some t => #[t] | none => if incC then #[.colorless] else #[]
                if !addTypes.isEmpty then
                  let units := addTypes.map fun t =>
                    ({ mana := t, source := some trigSrc.id, restriction := mp.restriction,
                       riders := mp.allRiders, keepUntilEndOfTurn := mp.dontLoseUntilEot } : ManaUnit)
                  out := out.push (trigCtrl, units)
              | none => pure ()
          | _ => pure ()
  return out

/-- Object whose types decide ability-source mana spending restrictions. -/
def proposedRestrictionSource (g : Game) (prop : ProposedSpell) : Option GameObject :=
  match prop.kind with
  | .spell => g.findObject? prop.spellId
  | .activatedAbility =>
    match prop.sourceId.bind g.findObject? with
    | some src => some src
    | none => some prop.original
  | .turnFaceUp => none

/-- What paying `prop` is for, as `ManaSpendRestriction` checks see it (CR 106.6). -/
def proposedManaSpend (g : Game) (prop : ProposedSpell) : ManaSpend :=
  match prop.kind with
  | .activatedAbility =>
    match g.proposedRestrictionSource prop with
    | some src =>
      { equip := prop.activation.any (·.isEquip)
        abilitySourceTypes := g.types src
        abilitySourceSupertypes := g.supertypes src
        abilitySourceSubtypes := g.subtypes src }
    | none =>
      { equip := prop.activation.any (·.isEquip) }
  | .turnFaceUp => {}
  | .spell =>
    match g.findObject? prop.spellId with
    | some o =>
      { spell := true, fromHand := prop.original.zone == .hand prop.caster
        castFromZone := some prop.original.zone.kind
        supertypes := g.supertypes o
        types := g.types o
        subtypes := g.subtypes o
        isCommander := o.isCommander || prop.original.isCommander }
    | none => {}

/-- Whether mana with restriction `r` may be spent on `prop` (CR 106.6). -/
def restrictionAllowsProposed (g : Game) (r : Option ManaSpendRestriction) (prop : ProposedSpell) : Bool :=
  match r with
  | none => true
  | some restr => restr.allows (g.proposedManaSpend prop)

/-- Index of the highest-ranked currently usable mana ability in precomputed
`defs` of `o` that can add `mana` by tapping alone, or without object-choice
costs when `plainOnly` is false. Prefers non-empty outputs, abilities spendable
on `prop?` (or `g.proposedSpell`), unrestricted abilities (or higher yield when
`prop?` is active), higher mana yield, plain `{T}` costs, and earlier indices. -/
def manaAbilityIndexForWithDefs (g : Game) (o : GameObject) (defs : Array ManaAbilityDef)
    (mana : ManaType) (plainOnly : Bool := true)
    (prop? : Option ProposedSpell := none) (spend : ManaSpend := {}) : Option Nat :=
  let p := (g.controllerOf o).getD o.owner
  let activeProp? := prop? <|> g.proposedSpell
  let hasSpendContext := activeProp?.isSome || spend != ({} : ManaSpend)
  let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
  let abSpend := ManaSpend.forAbility (g.types o) (g.supertypes o) (g.subtypes o)
  let propTapReserved : Array ObjectId :=
    match activeProp? with
    | some prop => g.proposedTapReservedIds prop sinceIdx
    | none => #[]
  let propBfRemReserved : Array ObjectId :=
    match activeProp? with
    | some prop => g.proposedBattlefieldRemovalReservedIds prop sinceIdx
    | none => #[]
  let rankBetter
      (a b : Bool × Bool × Nat × Bool × Nat × Bool) : Bool :=
    let (neA, spA, y1A, unA, y2A, plA) := a
    let (neB, spB, y1B, unB, y2B, plB) := b
    if neA != neB then neA
    else if spA != spB then spA
    else if y1A != y1B then y1A > y1B
    else if unA != unB then unA
    else if y2A != y2B then y2A > y2B
    else plA && !plB
  Id.run do
    let mut best? : Option (Nat × (Bool × Bool × Nat × Bool × Nat × Bool)) := none
    for i in [0 : defs.size] do
      let d := defs[i]!
      let isPlain := g.isPlainTapManaAbilityDef p o d
      if g.manaAbilityDefUsable p o d &&
          (if plainOnly then isPlain
           else d.picks.isEmpty && !d.fromHand && !d.fromGraveyard &&
             !d.hasExtraInteractiveCost && d.modeChoices.isEmpty && d.extraEffect?.isNone) then
        if let some added := d.output.withType mana then
          let tapOk :=
            !d.tap ||
              (!o.status.tapped &&
                !(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p)))
          let effCost := g.manaAbilityEffectiveCost p o d
          let costOk :=
            !effCost.containsX &&
              (plainOnly ||
                !effCost.includesManaPayment ||
                ((g.player p).manaPool.payUnits? effCost abSpend).isSome)
          let propOk :=
            match activeProp? with
            | none => true
            | some prop =>
              (!d.tap || !propTapReserved.contains o.id) &&
              (!(d.sacrificeSelf || d.exileSelf) || !propBfRemReserved.contains o.id) &&
              (!d.removeStoryCounter ||
                !(prop.sourceId == some o.id && prop.activation.any (·.cost.removeStoryCounter) &&
                  !g.sourceCounterCostPaidFor o.id (some prop.spellId) .removeCounters (some .story) sinceIdx &&
                  o.status.story ≤ 1)) &&
              (!d.removeIndestructibleCounter ||
                !(prop.sourceId == some o.id && prop.activation.any (·.cost.removeIndestructibleCounter) &&
                  !g.sourceCounterCostPaidFor o.id (some prop.spellId) .removeCounters (some .indestructible) sinceIdx &&
                  o.status.indestructibleCounters ≤ 1))
          if tapOk && costOk && propOk then
            let nonEmpty := !added.isEmpty
            let spendable :=
              match activeProp? with
              | some prop => g.restrictionAllowsProposed d.restriction prop
              | none => if hasSpendContext then d.restriction.all (·.allows spend) else true
            let unrestricted := d.restriction.isNone
            let yld := added.size
            let key :=
              (nonEmpty, spendable, (if hasSpendContext then yld else 0),
                unrestricted, yld, isPlain)
            match best? with
            | none => best? := some (i, key)
            | some (_, bestKey) =>
              if rankBetter key bestKey then
                best? := some (i, key)
    return best?.map (·.1)

/-- Index of the highest-ranked currently usable mana ability of `o` that can
add `mana` by tapping alone, or without object-choice costs when `plainOnly` is
false. -/
def manaAbilityIndexFor (g : Game) (o : GameObject) (mana : ManaType) (plainOnly : Bool := true)
    (prop? : Option ProposedSpell := none) (spend : ManaSpend := {}) : Option Nat :=
  g.manaAbilityIndexForWithDefs o (g.manaAbilityDefs o) mana (plainOnly := plainOnly)
    (prop? := prop?) (spend := spend)

/-- Base mana types `o`'s plain `{T}` mana ability itself adds when tapped for
`mana` (excluding `.mountainExtraRed` triggered `{R}`). -/
def baseManaTypesFromTap (g : Game) (o : GameObject) (mana : ManaType)
    (prop? : Option ProposedSpell := none) (spend : ManaSpend := {}) : Array ManaType :=
  let defs := g.manaAbilityDefs o
  match g.manaAbilityIndexForWithDefs o defs mana (plainOnly := true) (prop? := prop?) (spend := spend) with
  | some i =>
    match defs[i]? with
    | some d => (d.output.withType mana).getD #[]
    | none => #[]
  | none => #[]

/-- Extra unrestricted `{R}` added by `.mountainExtraRed` when `o` is tapped
for non-empty `baseAdded` mana (CR 106.1 / 605.4a). -/
def extraMountainRedFromTap (g : Game) (o : GameObject) (baseAdded : Array ManaType) :
    Array ManaType :=
  let p := (g.controllerOf o).getD o.owner
  if baseAdded.isEmpty || !g.stillInGame p then #[]
  else
    let mtn := if g.hasSubtype o .mountain then Array.replicate (g.mountainExtraRedThisTurn p) (.colored .red) else #[]
    let trig := (g.triggeredTapForManaUnits p (g.snapshot o) baseAdded).foldl (fun acc (q, us) =>
      if q == p then acc ++ us.map (·.mana) else acc) #[]
    mtn ++ trig

/-- Extra unrestricted `{R}` and triggered tap-for-mana `ManaUnit`s (preserving
per-entry `source` attribution) added when `o` is tapped for non-empty `baseAdded`
mana (CR 106.1 / 106.6 / 106.12 / 605.4a). -/
def extraMountainRedUnitsFromTap (g : Game) (o : GameObject) (baseAdded : Array ManaType) :
    Array ManaUnit :=
  let p := (g.controllerOf o).getD o.owner
  if baseAdded.isEmpty || !g.stillInGame p then #[]
  else
    let mtn :=
      if g.hasSubtype o .mountain then
        (g.mountainExtraRedEntriesThisTurn p).foldl (fun acc (n, src?) =>
          acc ++ Array.replicate n ({ mana := .colored .red, source := src? } : ManaUnit)) #[]
      else #[]
    let trig := (g.triggeredTapForManaUnits p (g.snapshot o) baseAdded).foldl (fun acc (q, us) =>
      if q == p then acc ++ us else acc) #[]
    mtn ++ trig

/-- Mana types `o` adds when tapped for `mana` with a plain `{T}` ability
(including mixed-type `.fixed` outputs such as `{U}{R}` and `.mountainExtraRed`
extra `{R}`, CR 106.1 / 605.3b / 605.4a). -/
def manaTypesFromTap (g : Game) (o : GameObject) (mana : ManaType)
    (prop? : Option ProposedSpell := none) (spend : ManaSpend := {}) : Array ManaType :=
  let base := g.baseManaTypesFromTap o mana (prop? := prop?) (spend := spend)
  base ++ g.extraMountainRedFromTap o base

/-- Mana count `o` adds when tapped for `mana` with a plain `{T}` ability. -/
def manaFromTap (g : Game) (o : GameObject) (mana : ManaType)
    (prop? : Option ProposedSpell := none) (spend : ManaSpend := {}) : Nat :=
  (g.manaTypesFromTap o mana (prop? := prop?) (spend := spend)).size

/-- Add the mana produced by tapping `o` for `mana` to `pool`, applying `o`'s
ability restriction and riders only to `baseManaTypesFromTap` and leaving
`extraMountainRedUnitsFromTap` unrestricted with per-entry source attribution
(CR 106.1 / 106.6 / 605.4a). -/
def addTapManaToPool (g : Game) (pool : ManaPool) (o : GameObject) (mana : ManaType)
    (prop? : Option ProposedSpell := none) (spend : ManaSpend := {}) : ManaPool :=
  let defs := g.manaAbilityDefs o
  let (base, r, riders) :=
    match g.manaAbilityIndexForWithDefs o defs mana (plainOnly := true) (prop? := prop?) (spend := spend) with
    | some i =>
      match defs[i]? with
      | some d => ((d.output.withType mana).getD #[], d.restriction, d.riders)
      | none => (#[], none, #[])
    | none => (#[], none, #[])
  let extra := g.extraMountainRedUnitsFromTap o base
  let isTreasure := g.hasSubtype o .treasure
  (addRestrictedMana pool base r riders (source := some o.id) (fromTreasure := isTreasure)).addUnits
    extra

/-- Concrete plain `{T}` mana activation choice on a permanent, supporting both
single-type `.tapForMana` choices and mixed-color `.combination` tuples via
`.activateManaAbility` (CR 106.1 / 605.3b). -/
structure TapManaChoice where
  abilityIdx : Nat
  baseAdded : Array ManaType
  extraRed : Array ManaUnit := #[]
  restriction : Option ManaSpendRestriction := none
  riders : Array SpellRiderSpec := #[]
  source : Option ObjectId := none
  fromTreasure : Bool := false
  /-- `some t` when `.tapForMana o.id t` executes this exact choice; `none` when
  `.activateManaAbility o.id abilityIdx baseAdded #[]` is required (e.g. a
  mixed-color `.combination` tuple). -/
  singleTapType? : Option ManaType := none
deriving DecidableEq, Inhabited

def TapManaChoice.totalSize (ch : TapManaChoice) : Nat :=
  ch.baseAdded.size + ch.extraRed.size

def TapManaChoice.primaryType (ch : TapManaChoice) : ManaType :=
  ch.singleTapType?.getD (ch.baseAdded[0]?.getD .colorless)

def TapManaChoice.applyToPool (ch : TapManaChoice) (pool : ManaPool) : ManaPool :=
  (addRestrictedMana pool ch.baseAdded ch.restriction ch.riders
    (source := ch.source) (fromTreasure := ch.fromTreasure)).addUnits ch.extraRed

/-- Distinct plain `{T}` mana activation choices for `(o, types)` toward `cost`,
enumerating every usable plain `{T}` ability on `o` (preserving distinct outputs,
restrictions, and riders across multi-ability permanents) as well as mixed-color
`.combination ts n` tuples. When `maxZeroReps? = some cap` (`0` keeps all colors;
`cap > 0` keeps up to `cap` zero-requirement colored representatives per ability),
enumerates choices via `ManaOutput.allChoices` for outcome-uniqueness probing.
When `needSingleTapResolution = false`, skips resolving `singleTapType?`. -/
def tapChoicesForSource (g : Game) (o : GameObject) (types : Array ManaType)
    (cost : ManaCost) (dedupSingleTypes : Array ManaType → Array ManaType := id)
    (prop? : Option ProposedSpell := none) (spend : ManaSpend := {})
    (maxZeroReps? : Option Nat := none)
    (needSingleTapResolution : Bool := true) : Array TapManaChoice :=
  let p := (g.controllerOf o).getD o.owner
  let defs := g.manaAbilityDefs o
  let activeProp? := prop? <|> g.proposedSpell
  let hasSpendContext := activeProp?.isSome || spend != ({} : ManaSpend)
  let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
  let isTreasure := g.hasSubtype o .treasure
  let tapPrereqOk : Bool :=
    !o.status.tapped &&
      !(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p)) &&
      (match activeProp? with
       | none => true
       | some prop => !(g.proposedTapReservedIds prop sinceIdx).contains o.id)
  if !tapPrereqOk then #[]
  else Id.run do
    let extraSample := g.extraMountainRedFromTap o #[.colorless]
    let mut out : Array TapManaChoice := #[]
    let mut singleTapCache : Array (ManaType × Option Nat) := #[]
    let getSingleTapIdx (t : ManaType) (cache : Array (ManaType × Option Nat)) :
        Option Nat × Array (ManaType × Option Nat) :=
      match cache.find? (·.1 == t) with
      | some (_, idx?) => (idx?, cache)
      | none =>
        let idx? := g.manaAbilityIndexForWithDefs o defs t (plainOnly := true) (prop? := activeProp?)
        (idx?, cache.push (t, idx?))
    let pushChoice (abilityIdx : Nat) (tup : Array ManaType) (d : ManaAbilityDef)
        (singleCands : Array ManaType) (curOut : Array TapManaChoice)
        (cache : Array (ManaType × Option Nat)) :
        Array TapManaChoice × Array (ManaType × Option Nat) :=
      if tup.isEmpty then (curOut, cache)
      else
        let extra := g.extraMountainRedUnitsFromTap o tup
        let dup :=
          curOut.any (fun ch =>
            ch.baseAdded == tup && ch.extraRed == extra &&
              ch.restriction == d.restriction && ch.riders == d.riders)
        if dup then (curOut, cache)
        else
          let (resolvedSingle?, nextCache) :=
            if !needSingleTapResolution || singleCands.isEmpty then (none, cache)
            else Id.run do
              let mut c := cache
              let mut found? : Option ManaType := none
              for t in singleCands do
                if found?.isNone then
                  let (idx?, c') := getSingleTapIdx t c
                  c := c'
                  if idx? == some abilityIdx && d.output.withType t == some tup then
                    found? := some t
              return (found?, c)
          let ch : TapManaChoice := {
            abilityIdx := abilityIdx
            baseAdded := tup
            extraRed := extra
            restriction := d.restriction
            riders := d.riders
            source := some o.id
            fromTreasure := isTreasure
            singleTapType? := resolvedSingle?
          }
          (curOut.push ch, nextCache)
    for i in [0 : defs.size] do
      let d := defs[i]!
      if g.isPlainTapManaAbilityDef p o d && g.manaAbilityDefUsable p o d then
        let spendOk : Bool :=
          match activeProp? with
          | some prop =>
            g.restrictionAllowsProposed d.restriction prop ||
              (!extraSample.isEmpty && g.restrictionAllowsProposed none prop)
          | none =>
            if hasSpendContext then
              (d.restriction.map (·.allows spend)).getD true || !extraSample.isEmpty
            else true
        if spendOk then
          match maxZeroReps? with
          | some maxZeroReps =>
            let dedupByCap (ts : Array ManaType) : Array ManaType := Id.run do
              let allowed := ts.filter types.contains
              if maxZeroReps == 0 then return allowed
              let mut acc : Array ManaType := #[]
              let mut zeroCnt : Nat := 0
              for t in allowed do
                match t with
                | .colored c =>
                  if cost.symbolsIncludingColor c == 0 then
                    if zeroCnt < maxZeroReps then
                      zeroCnt := zeroCnt + 1
                      acc := acc.push t
                  else
                    acc := acc.push t
                | .colorless =>
                  acc := acc.push t
              return acc
            let tuples : Array (Array ManaType) :=
              match d.output with
              | .fixed m =>
                if !m.isEmpty && m.any types.contains then #[m] else #[]
              | other => other.allChoices dedupByCap
            for tup in tuples do
              let (out', c') := pushChoice i tup d #[] out singleTapCache
              out := out'
              singleTapCache := c'
          | none =>
            match d.output with
            | .fixed m =>
              if !m.isEmpty && m.any types.contains then
                let cands := types.filter m.contains
                let (out', c') := pushChoice i m d cands out singleTapCache
                out := out'
                singleTapCache := c'
            | .combination comboTs n =>
              let allowedTs := types.filter comboTs.contains
              let dedupTs := dedupSingleTypes allowedTs
              for t in dedupTs do
                if let some tup := d.output.withType t then
                  let (out', c') := pushChoice i tup d #[t] out singleTapCache
                  out := out'
                  singleTapCache := c'
              if n ≥ 2 then
                let collapsedTs : Array ManaType := Id.run do
                  let mut acc : Array ManaType := #[]
                  let mut seenZero : Bool := false
                  for t in allowedTs do
                    match t with
                    | .colored c =>
                      if cost.symbolsIncludingColor c == 0 then
                        if !seenZero then
                          seenZero := true
                          acc := acc.push t
                      else
                        acc := acc.push t
                    | .colorless =>
                      acc := acc.push t
                  return acc
                for tup in ManaOutput.multisetChoices collapsedTs n do
                  let (out', c') := pushChoice i tup d #[] out singleTapCache
                  out := out'
                  singleTapCache := c'
            | _ =>
              let prodTs := d.output.producibleTypes
              let allowedTs := types.filter prodTs.contains
              let dedupTs := dedupSingleTypes allowedTs
              for t in dedupTs do
                if let some tup := d.output.withType t then
                  let (out', c') := pushChoice i tup d #[t] out singleTapCache
                  out := out'
                  singleTapCache := c'
    return out

end Game
end Mtg.Engine
