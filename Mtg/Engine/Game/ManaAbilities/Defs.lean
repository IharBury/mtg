import Mtg.Engine.Game.ActivationCosts.Search
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Game.ManaAbilities.PlainTap

/-!
# Mana Ability Usability, Restrictions & Tap-Choice Enumeration (`Game.ManaAbilities.Defs`)

Full mana-ability usability (`manaAbilityDefUsable`, including crew and
`CostPick` search), pool helpers (`addRestrictedMana`), activation timing
(`canActivateManaAbility`), triggered tap-for-mana queries
(`triggeredTapForManaUnits`), spending restrictions (`proposedManaSpend`,
`restrictionAllowsProposed`), and tap-choice ranking/enumeration
(`manaAbilityIndexForWithDefs`, `manaAbilityIndexFor`, `extraMountainRedFromTap`,
`tapChoicesForSource`).
-/

namespace Mtg.Engine
namespace Game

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
          (excludeSelf := d.crewExcludesSelf)
          (untapSource := d.untap)).isSome
    | none =>
      d.picks.isEmpty ||
        g.costPicksPayable p (some o.id) d.picks
          (tapSource := d.tap) (sacrificeOrExileSource := sacOrExileBf)
          (discardOrExileHandSource := discOrExileHand)
          (untapSource := d.untap)
  let exileSymsOk : Bool :=
    match d.exileManaSymbols? with
    | some (col?, minSyms, pred) =>
      g.canPayExileManaSymbols p o.id col? minSyms pred
        (excludedIds := if d.exileSelfFromGraveyard then #[o.id] else #[])
    | none => true
  !d.hasUnmodeledCostItem &&
    (!d.exertSelf || o.isOnBattlefield) &&
    !(d.sacrificeSelf && g.cantSacrificeObject p o) &&
    !(g.manaAbilityEffectiveCost p o d).containsX &&
    (g.validateActivationZone p o d.ability (isMana := true)).isOk &&
    (g.validateActivationRules p o d.ability d.activatedIdx (isMana := true)).isOk &&
    !(d.removeStoryCounter && o.status.story == 0) &&
    !(d.removeIndestructibleCounter && o.status.indestructibleCounters == 0) &&
    !(d.removeChargeCounter && o.status.charge == 0) &&
    g.canPayLife p d.payLife &&
    (d.payPlayerCounters.all fun (k, n) => g.canPayPlayerCounters p k n) &&
    crewOk &&
    exileSymsOk

/-- Add `mana` to `p`'s pool with `r` and `riders` (CR 106.4 / 106.6 / 106.12). -/
def addRestrictedMana (pool : ManaPool) (mana : Array ManaType)
    (r : Option ManaSpendRestriction) (riders : Array SpellRiderSpec := #[])
    (source : Option ObjectId := none) (fromTreasure : Bool := false)
    (fromArtifact : Bool := false) (fromCreature : Bool := false) (fromSnow : Bool := false)
    (fromLegendary : Bool := false) : ManaPool :=
  mana.foldl (fun pool t =>
    pool.add t (restriction := r) (source := source) (fromTreasure := fromTreasure)
      (riders := riders) (fromArtifact := fromArtifact) (fromCreature := fromCreature) (fromSnow := fromSnow)
      (fromLegendary := fromLegendary)) pool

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
    | .resolutionChoice q (.chooseObjects { action := .waterbendResolutionTap .., .. }) =>
      q == p
    | .resolutionChoice q (.chooseOption .assistManaWindow)
    | .resolutionChoice q (.chooseOption (.payBlockTax ..))
    | .resolutionChoice q (.chooseOption (.payManaX ..)) =>
      q == p
    | .resolutionChoice q (.castDuringResolution spec) =>
      q == p && !spec.withoutPaying
    | .declareAttackers =>
      g.activePlayer == p && g.hasAnyAttackTaxFor p
    | .payWard q _ cost _ =>
      q == p && cost.hasMana
    | _ => false

/-- Triggered tap-for-mana entries (CR 106.12 / 605.1b / 605.4a, e.g. Forsaken Monument,
Wild Growth, High Tide, Kinnan): each entry is `(recipient, sourceId?, choices, count, spec)`.
When `choices.size > 1`, `applyTriggeredTapForMana` offers an interactive color choice. -/
def triggeredTapForManaEntries (g : Game) (p : PlayerId) (srcSnap : EventObject)
    (baseMana : Array ManaType) (wasTapped : Bool := true) :
    Array (PlayerId × Option ObjectId × Array ManaType × Nat × ManaProductionSpec) := Id.run do
  if baseMana.isEmpty then return #[]
  let dedupBase : Array ManaType :=
    baseMana.foldl (fun acc t => if acc.contains t then acc else acc.push t) #[]
  let mut out : Array (PlayerId × Option ObjectId × Array ManaType × Nat × ManaProductionSpec) := #[]
  let recipientOf (env : EvalEnv) (eff : Effect) (fallback : PlayerId) : PlayerId :=
    match eff.body with
    | .player (.addMana whoExpr _) =>
      (EvalExpr.evalPlayer g env whoExpr)[0]?.getD fallback
    | _ => fallback
  let emitEntry (env : EvalEnv) (trigSrcId : Option ObjectId) (eff : Effect)
      (fallbackCtrl : PlayerId)
      (acc : Array (PlayerId × Option ObjectId × Array ManaType × Nat × ManaProductionSpec))
      (matchedColor? : Option Color := none) :
      Array (PlayerId × Option ObjectId × Array ManaType × Nat × ManaProductionSpec) :=
    match eff.manaProduction? with
    | some mp =>
      let recip := recipientOf env eff fallbackCtrl
      if !g.stillInGame recip then acc
      else
        match mp.spec with
        | .oneOf .typesProducedByTrigger amtExpr =>
          let n := (EvalExpr.evalValue g env amtExpr).toNat
          let opts := match matchedColor? with
            | some c => #[.colored c]
            | none => dedupBase
          if n > 0 && !opts.isEmpty then acc.push (recip, trigSrcId, opts, n, mp) else acc
        | _ =>
          match g.evalManaSpec env mp.spec with
          | .fixed ts =>
            if ts.isEmpty then acc else acc.push (recip, trigSrcId, ts, 0, mp)
          | .oneOf ts n =>
            let dedupTs := ts.foldl (fun a t => if a.contains t then a else a.push t) #[]
            if n > 0 && !dedupTs.isEmpty then acc.push (recip, trigSrcId, dedupTs, n, mp) else acc
          | .combination ts n =>
            let dedupTs := ts.foldl (fun a t => if a.contains t then a else a.push t) #[]
            if n > 0 && !dedupTs.isEmpty then acc.push (recip, trigSrcId, dedupTs, n, mp) else acc
          | .distinctColors ts n =>
            let dedupTs := ts.foldl (fun a t => if a.contains t then a else a.push t) #[]
            if n > 0 && dedupTs.size ≥ n then acc.push (recip, trigSrcId, dedupTs, n, mp) else acc
          | .colorAmong ts incC =>
            let dedupTs := ts.foldl (fun a t => if a.contains t then a else a.push t) #[]
            let opts := if incC && !dedupTs.contains .colorless then dedupTs.push .colorless else dedupTs
            if !opts.isEmpty then acc.push (recip, trigSrcId, opts, 1, mp) else acc
    | none => acc
  for trigSrc in g.boardTriggeredManaCandidates do
    let trigCtrl := (g.controllerOf trigSrc).getD trigSrc.owner
    if g.stillInGame trigCtrl then
      let env : EvalEnv := {
        controller := trigCtrl
        sourceId := some trigSrc.id
        triggerSubjectId := srcSnap.id
        triggerSubjectSnapshot := some srcSnap
        triggerPlayers := #[(.actor, p)]
      }
      for ab in g.triggeredAbilities trigSrc do
        if ab.isManaAbility then
          let mut fired := false
          for (atomicPat, whenConds) in ab.pattern.flattenDisjuncts do
            if !fired then
              match atomicPat with
              | .activateAbility who srcPred (.tappedForMana mType? chosenCol requireTap) _ _ _ _ _ _ =>
                let effType? : Option ManaType :=
                  if chosenCol then trigSrc.status.chosenColor.map ManaType.colored
                  else mType?
                let typeOk :=
                  if chosenCol then effType?.any (fun mt => baseMana.contains mt)
                  else mType?.all (fun mt => baseMana.contains mt)
                if (!requireTap || wasTapped) &&
                    EvalExpr.matchesPlayerFilter g env who p &&
                    typeOk &&
                    EvalExpr.evalObjectPred g env (.lki srcSnap) srcPred &&
                    whenConds.all (EvalExpr.evalCondition g env) &&
                    ab.interveningIf?.all (EvalExpr.evalCondition g env) then
                  let mCol? := if chosenCol then trigSrc.status.chosenColor else none
                  out := emitEntry env (some trigSrc.id) ab.effect trigCtrl out mCol?
                  fired := true
              | .activateAbility who srcPred .manaAbility _ _ _ _ _ _ =>
                if EvalExpr.matchesPlayerFilter g env who p &&
                    EvalExpr.evalObjectPred g env (.lki srcSnap) srcPred &&
                    whenConds.all (EvalExpr.evalCondition g env) &&
                    ab.interveningIf?.all (EvalExpr.evalCondition g env) then
                  out := emitEntry env (some trigSrc.id) ab.effect trigCtrl out
                  fired := true
              | _ => pure ()
  for dt in g.delayedTriggers do
    if g.stillInGame dt.controller then
      if let .generic pat _ intIf? eff _ _ _ _ := dt.kind then
        let ab := TriggeredAbility.mkTrigger pat eff (interveningIf? := intIf?)
        if ab.isManaAbility then
          let env : EvalEnv := {
            controller := dt.controller
            sourceId := dt.source.map (·.id)
            triggerSubjectId := srcSnap.id
            triggerSubjectSnapshot := some srcSnap
            triggerPlayers := #[(.actor, p)]
            stepEnv := dt.stepEnv
          }
          let mut fired := false
          for (atomicPat, whenConds) in pat.flattenDisjuncts do
            if !fired then
              match atomicPat with
              | .activateAbility who srcPred (.tappedForMana mType? chosenCol requireTap) _ _ _ _ _ _ =>
                let srcChosenCol? := dt.source.bind (fun s => (g.findObject? s.id).bind (·.status.chosenColor) <|> s.status.chosenColor)
                let effType? : Option ManaType :=
                  if chosenCol then srcChosenCol?.map ManaType.colored
                  else mType?
                let typeOk :=
                  if chosenCol then effType?.any (fun mt => baseMana.contains mt)
                  else mType?.all (fun mt => baseMana.contains mt)
                if (!requireTap || wasTapped) &&
                    EvalExpr.matchesPlayerFilter g env who p &&
                    typeOk &&
                    EvalExpr.evalObjectPred g env (.lki srcSnap) srcPred &&
                    whenConds.all (EvalExpr.evalCondition g env) &&
                    intIf?.all (EvalExpr.evalCondition g env) then
                  let mCol? := if chosenCol then srcChosenCol? else none
                  out := emitEntry env (dt.source.map (·.id)) eff p out mCol?
                  fired := true
              | .activateAbility who srcPred .manaAbility _ _ _ _ _ _ =>
                if EvalExpr.matchesPlayerFilter g env who p &&
                    EvalExpr.evalObjectPred g env (.lki srcSnap) srcPred &&
                    whenConds.all (EvalExpr.evalCondition g env) &&
                    intIf?.all (EvalExpr.evalCondition g env) then
                  out := emitEntry env (dt.source.map (·.id)) eff p out
                  fired := true
              | _ => pure ()
  return out

/-- Triggered tap-for-mana mana abilities (CR 106.12 / 605.1b / 605.4a, e.g. Forsaken Monument,
Wild Growth, High Tide, Kinnan): concrete `ManaUnit` projection (taking the first option when
multiple types are choosable, for solver/planning queries). -/
def triggeredTapForManaUnits (g : Game) (p : PlayerId) (srcSnap : EventObject)
    (baseMana : Array ManaType) (wasTapped : Bool := true) : Array (PlayerId × Array ManaUnit) :=
  (g.triggeredTapForManaEntries p srcSnap baseMana wasTapped).filterMap fun (recip, trigSrcId, opts, n, mp) =>
    let addTypes : Array ManaType :=
      if n == 0 then opts
      else match opts[0]? with | some t => Array.replicate n t | none => #[]
    if addTypes.isEmpty then none
    else
      let srcObj? := trigSrcId.bind g.findObject?
      let resolvedRest := mp.restriction.map fun r =>
        (r.resolveChosenSubtype (srcObj?.bind (·.status.chosenCreatureType))).resolveChosenColor
          (srcObj?.bind (·.status.chosenColor))
      let units := addTypes.map fun t =>
        ({ mana := t, source := trigSrcId, restriction := resolvedRest,
           riders := mp.allRiders, keepUntilEndOfTurn := mp.dontLoseUntilEot,
           keepUntilEndOfCombat := mp.dontLoseUntilEndOfCombat } : ManaUnit)
      some (recip, units)

/-- Object whose types decide ability-source mana spending restrictions. -/
def proposedRestrictionSource (g : Game) (prop : ProposedSpell) : Option GameObject :=
  match prop.kind with
  | .spell => g.findObject? prop.spellId
  | .activatedAbility =>
    match prop.sourceId.bind g.findObject? with
    | some src => some src
    | none => some prop.original
  | .turnFaceUp | .unlockDoor _ => none

/-- What paying `prop` is for, as `ManaSpendRestriction` and CR 609.4b checks see it (CR 106.6). -/
def proposedManaSpend (g : Game) (prop : ProposedSpell) : ManaSpend :=
  let base : ManaSpend :=
    match prop.kind with
    | .activatedAbility =>
      match g.proposedRestrictionSource prop with
      | some src =>
        { equip := prop.activation.any (·.isEquip)
          powerUp := prop.activation.any (·.isPowerUp)
          abilitySourceTypes := g.types src
          abilitySourceSupertypes := g.supertypes src
          abilitySourceSubtypes := g.subtypes src
          abilitySourceIsColorless := (g.colors src).isColorless
          abilitySourceOnBattlefield := src.isOnBattlefield
          costContainsX := prop.activation.any (·.cost.mana.containsX) || prop.cost.containsX
          onlyManaColor? := if prop.activation.any (·.spendOnlyChosenColor) then some src.status.chosenColor else none
          spendAsAnyColor := prop.activation.any (·.spendManaAsAnyColor) }
      | none =>
        { equip := prop.activation.any (·.isEquip)
          powerUp := prop.activation.any (·.isPowerUp)
          costContainsX := prop.activation.any (·.cost.mana.containsX) || prop.cost.containsX
          onlyManaColor? := if prop.activation.any (·.spendOnlyChosenColor) then some none else none
          spendAsAnyColor := prop.activation.any (·.spendManaAsAnyColor) }
    | .turnFaceUp =>
      let isCrea := (g.findObject? prop.spellId).any (g.isCreature ·)
      { ManaSpend.forTurnFaceUp with turnFaceUpIsCreature := isCrea }
    | .unlockDoor _ => ManaSpend.forUnlockDoor
    | .spell =>
      match g.findObject? prop.spellId with
      | some o =>
        let hasX := (g.baseCard o).manaCost.containsX
        let anyType :=
          prop.origPerm.any (·.anyMana) ||
            (prop.origPerm.isNone && prop.original.zone == .exile &&
              (g.exiledBySourcePlayPermission? prop.caster prop.original).any (·.anyMana)) ||
            g.playerCanSpendAnyTypeManaForSpell prop.caster
              { prop.original with controller := some prop.caster } (g.baseCard o)
        { spell := true, fromHand := prop.original.zone == .hand prop.caster
          castFromZone := some prop.original.zone.kind
          supertypes := g.supertypes o
          types := g.types o
          subtypes := g.subtypes o
          isCommander := o.isCommander || prop.original.isCommander
          manaValue := g.objectManaValue o
          spellNotOwnedByCaster := o.owner != prop.caster
          spellIsColorless := (g.colors o).isColorless
          spellIsMulticolored := (g.colors o).count ≥ 2
          spellColors := g.colors o
          spellHasDevoid := KeywordAbility.hasDevoid (g.currentKeywords o)
          spellHasFreerunning := !(g.freerunningCosts o).isEmpty
          spellIsFaceDown := o.status.faceDown || prop.morphAnnounced
          hasXInManaCost := hasX
          costContainsX := hasX || prop.cost.containsX
          spendAsAnyType := anyType }
      | none => {}
  g.withSpendAsAnyColor prop.caster base
    (forSource? := if prop.kind == .activatedAbility then prop.sourceId else none)

/-- Whether mana with restriction `r` may be spent on `prop` (CR 106.6). -/
def restrictionAllowsProposed (g : Game) (r : Option ManaSpendRestriction) (prop : ProposedSpell) : Bool :=
  match r with
  | none => true
  | some restr => restr.allows (g.proposedManaSpend prop)

/-- Whether `o` currently satisfies the `{T}` and/or `{Q}` tap-state, untappability,
and CR 302.6 / 602.5a / 702.10c summoning-sickness prerequisites of mana ability `d`
(CR 107.5 / 107.6 / 122.1d / 601.2h / 605.3). -/
def manaAbilityTapUntapReady (g : Game) (p : PlayerId) (o : GameObject)
    (d : ManaAbilityDef) : Bool :=
  let sickOk :=
    !(d.tap || d.untap) ||
      !(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p))
  let stateOk :=
    if d.tap && d.untap then g.canPayBothTapAndUntapSelf o
    else if d.tap then !o.status.tapped
    else if d.untap then g.canUntapSelfForCost o
    else true
  sickOk && stateOk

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
  let abSpend := g.withSpendAsAnyColor p
    (ManaSpend.forAbility (g.types o) (g.supertypes o) (g.subtypes o) (sourceOnBattlefield := o.isOnBattlefield) (sourceIsColorless := (g.colors o).isColorless)) (forSource? := some o.id)
  let propTapReserved : Array ObjectId :=
    match activeProp? with
    | some prop => g.proposedTapReservedIds prop sinceIdx
    | none => #[]
  let propUntapReserved : Array ObjectId :=
    match activeProp? with
    | some prop => g.proposedUntapReservedIds prop sinceIdx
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
      let some d := defs[i]? | continue
      let isPlain := g.isPlainTapManaAbilityDef p o d
      if g.manaAbilityDefUsable p o d &&
          (if plainOnly then isPlain
           else d.picks.isEmpty && !d.fromHand && !d.fromGraveyard &&
             !d.hasExtraInteractiveCost && d.modeChoices.isEmpty && d.extraEffect?.isNone) then
        if let some added := d.output.withType mana then
          let tapOk := g.manaAbilityTapUntapReady p o d
          let effCost := g.manaAbilityEffectiveCost p o d
          let costOk :=
            !effCost.containsX &&
              (plainOnly ||
                !effCost.includesManaPayment ||
                let pool := ((g.findPlayer? p).map Player.manaPool).getD {}
                let dSpend := { abSpend with spendAsAnyColor := abSpend.spendAsAnyColor || d.ability.spendManaAsAnyColor }
                if (pool.payUnits? effCost dSpend).isSome then true
                else if g.costHasLifePayableSymbol p effCost then
                  let availLife :=
                    match g.findPlayer? p with
                    | some pl =>
                      if pl.life > Int.ofNat d.payLife then (pl.life - Int.ofNat d.payLife).toNat else 0
                    | none => 0
                  (g.manaCostLifeVariants p effCost availLife).any fun (extraLife, mc) =>
                    (extraLife == 0 || g.canPayLife p (d.payLife + extraLife)) &&
                      (!mc.includesManaPayment || (pool.payUnits? mc dSpend).isSome)
                else false)
          let propOk :=
            match activeProp? with
            | none => true
            | some prop =>
              (!d.tap || !propTapReserved.contains o.id) &&
              (!d.untap || o.status.stun > 0 || !propUntapReserved.contains o.id) &&
              (!(d.sacrificeSelf || d.exileSelf) || !propBfRemReserved.contains o.id) &&
              (!d.removeStoryCounter ||
                !(prop.sourceId == some o.id && prop.activation.any (·.cost.removeStoryCounter) &&
                  !g.sourceCounterCostPaidFor o.id (some prop.spellId) .removeCounters (some .story) sinceIdx &&
                  o.status.story ≤ 1)) &&
              (!d.removeIndestructibleCounter ||
                !(prop.sourceId == some o.id && prop.activation.any (·.cost.removeIndestructibleCounter) &&
                  !g.sourceCounterCostPaidFor o.id (some prop.spellId) .removeCounters (some .indestructible) sinceIdx &&
                  o.status.indestructibleCounters ≤ 1)) &&
              (!d.removeChargeCounter ||
                !(prop.sourceId == some o.id && prop.activation.any (·.cost.removesCounterFromSelf .charge) &&
                  !g.sourceCounterCostPaidFor o.id (some prop.spellId) .removeCounters (some .charge) sinceIdx &&
                  o.status.charge ≤ 1))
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
  let p := (g.controllerOf o).getD o.owner
  match g.manaAbilityIndexForWithDefs o defs mana (plainOnly := true) (prop? := prop?) (spend := spend) with
  | some i =>
    match defs[i]? with
    | some d => g.effectiveTappedMana p (some o) ((d.output.withType mana).getD #[])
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
  let p := (g.controllerOf o).getD o.owner
  let (base, r, riders) :=
    match g.manaAbilityIndexForWithDefs o defs mana (plainOnly := true) (prop? := prop?) (spend := spend) with
    | some i =>
      match defs[i]? with
      | some d => (g.effectiveTappedMana p (some o) ((d.output.withType mana).getD #[]), d.restriction, d.riders)
      | none => (#[], none, #[])
    | none => (#[], none, #[])
  let extra := g.extraMountainRedUnitsFromTap o base
  let isTreasure := g.hasSubtype o .treasure
  let isArtifact := g.hasType o .artifact
  let isCreature := g.isCreature o
  let isSnow := g.hasSupertype o .snow
  let isLegendary := g.hasSupertype o .legendary
  (addRestrictedMana pool base r riders (source := some o.id) (fromTreasure := isTreasure)
    (fromArtifact := isArtifact) (fromCreature := isCreature) (fromSnow := isSnow) (fromLegendary := isLegendary)).addUnits
    extra

/-- Concrete plain `{T}` mana activation choice on a permanent, supporting both
single-type `.tapForMana` choices and mixed-color `.combination` tuples via
`.activateManaAbility` (CR 106.1 / 605.3b). -/
structure TapManaChoice where
  abilityIdx : Nat
  baseAdded : Array ManaType
  /-- Unscaled output tuple to pass to `Action.activateManaAbility` (before
  `tappedManaMultiplier` scaling in `finishActivateManaAbilityPostSacWith`,
  so `ManaOutput.allows` validates the ability's printed output count and
  CR 106.12b multipliers apply exactly once). -/
  actionMana : Array ManaType := baseAdded
  extraRed : Array ManaUnit := #[]
  restriction : Option ManaSpendRestriction := none
  riders : Array SpellRiderSpec := #[]
  source : Option ObjectId := none
  fromTreasure : Bool := false
  fromArtifact : Bool := false
  fromCreature : Bool := false
  fromSnow : Bool := false
  fromLegendary : Bool := false
  /-- `some t` when `.tapForMana o.id t` executes this exact choice; `none` when
  `.activateManaAbility o.id abilityIdx actionMana #[]` is required (e.g. a
  mixed-color `.combination` tuple). -/
  singleTapType? : Option ManaType := none
deriving DecidableEq, Inhabited

def TapManaChoice.totalSize (ch : TapManaChoice) : Nat :=
  ch.baseAdded.size + ch.extraRed.size

def TapManaChoice.primaryType (ch : TapManaChoice) : ManaType :=
  ch.singleTapType?.getD (ch.baseAdded[0]?.getD .colorless)

def TapManaChoice.applyToPool (ch : TapManaChoice) (pool : ManaPool) : ManaPool :=
  (addRestrictedMana pool ch.baseAdded ch.restriction ch.riders
    (source := ch.source) (fromTreasure := ch.fromTreasure)
    (fromArtifact := ch.fromArtifact) (fromCreature := ch.fromCreature) (fromSnow := ch.fromSnow)
    (fromLegendary := ch.fromLegendary)).addUnits ch.extraRed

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
  let isArtifact := g.hasType o .artifact
  let isSnow := g.hasSupertype o .snow
  let isLegendary := g.hasSupertype o .legendary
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
      else Id.run do
        let outcomes := g.effectiveTappedManaOutcomes p (some o) tup
        let mut nextOut := curOut
        let mut nextCache := cache
        let mut resolvedSingleCache? : Option (Option ManaType) := none
        for scaledTup in outcomes do
          let extra := g.extraMountainRedUnitsFromTap o scaledTup
          let dup :=
            nextOut.any (fun ch =>
              ch.baseAdded == scaledTup && ch.extraRed == extra &&
                ch.restriction == d.restriction && ch.riders == d.riders)
          if !dup then
            let (resolvedSingle?, updatedCache) :=
              match resolvedSingleCache? with
              | some cached => (cached, nextCache)
              | none =>
                if !needSingleTapResolution || singleCands.isEmpty then (none, nextCache)
                else Id.run do
                  let mut c := nextCache
                  let mut found? : Option ManaType := none
                  for t in singleCands do
                    if found?.isNone then
                      let (idx?, c') := getSingleTapIdx t c
                      c := c'
                      if idx? == some abilityIdx && d.output.withType t == some tup then
                        found? := some t
                  return (found?, c)
            nextCache := updatedCache
            resolvedSingleCache? := some resolvedSingle?
            let ch : TapManaChoice := {
              abilityIdx := abilityIdx
              baseAdded := scaledTup
              actionMana := tup
              extraRed := extra
              restriction := d.restriction
              riders := d.riders
              source := some o.id
              fromTreasure := isTreasure
              fromArtifact := isArtifact
              fromCreature := g.isCreature o
              fromSnow := isSnow
              fromLegendary := isLegendary
              singleTapType? := resolvedSingle?
            }
            nextOut := nextOut.push ch
        return (nextOut, nextCache)
    for i in [0 : defs.size] do
      let some d := defs[i]? | continue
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
            | .distinctColors comboTs n =>
              let allowedTs := types.filter comboTs.contains
              let collapsedTs : Array ManaType := Id.run do
                let mut acc : Array ManaType := #[]
                let mut zeroCnt : Nat := 0
                for t in allowedTs do
                  match t with
                  | .colored c =>
                    if cost.symbolsIncludingColor c == 0 then
                      if zeroCnt < n then
                        zeroCnt := zeroCnt + 1
                        acc := acc.push t
                    else
                      acc := acc.push t
                  | .colorless =>
                    acc := acc.push t
                return acc
              for tup in d.output.allChoices (fun _ => collapsedTs) do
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
