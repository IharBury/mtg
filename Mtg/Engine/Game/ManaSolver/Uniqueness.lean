import Mtg.Engine.Game.ManaSolver.Plan

/-!
# Spell-Mana Outcome Tracking & Forced-Source Uniqueness Probing (CR 106.6)

Material spell-mana outcomes (`SpellManaOutcome`, `ManaSpentInterest`,
`spellManaSpentInterest`, `spellManaOutcome`, `manaAbilityDefCanChangeOutcome`)
and $O(|P|)$ forced-source probing (`uniquePayingSourceSet`).
-/

namespace Mtg.Engine
namespace Game

/-! ### Spell-Mana Outcome Tracking & $O(|P|)$ Forced-Source Uniqueness Probing -/

/-- Material spell-mana outcome tracked by `hasUniqueManaPayment`:
`SpellRiderSpec` riders, Treasure-spent, *Path of Ancestry* scry provenance,
and all `ManaSpentPred` / `ValueExpr.manaSpent` attributes (CR 106.6 / 614.1c). -/
structure SpellManaOutcome where
  cantBeCountered : Bool := false
  gainsHaste : Bool := false
  extraPlusOneCounters : Nat := 0
  fromTreasure : Bool := false
  fromSnow : Bool := false
  artifactManaCount : Nat := 0
  creatureManaCount : Nat := 0
  ancestryScry : Bool := false
  fromSources : Array ObjectId := #[]
  spentColors : Array Color := #[]
  spentColorCounts : Array (Color × Nat) := #[]
  spentAmount : Nat := 0
  spentColorCount : Nat := 0
  explicitRiders : Array SpellRiderSpec := #[]
  copySpellOrAbilityCount : Nat := 0
  onCastMayExileCount : Nat := 0
  desertManaCount : Nat := 0
deriving BEq, Inhabited

/-- Summary of which `ManaSpentPred` / `ValueExpr.manaSpent` attributes are
referenced by the proposed spell, live objects in active zones, or delayed
triggers (CR 106.6 / 400.7d). -/
structure ManaSpentInterest where
  fromTreasure : Bool := false
  fromSnow : Bool := false
  fromArtifact : Bool := false
  fromCreature : Bool := false
  fromSourceIds : Array ObjectId := #[]
  colors : Array Color := #[]
  colorAmounts : Array Color := #[]
  anyAmount : Bool := false
  anyColorCount : Bool := false
  riders : Array SpellRiderSpec := #[]
deriving BEq, Inhabited

def ManaSpentInterest.isEmpty (i : ManaSpentInterest) : Bool :=
  !i.fromTreasure && !i.fromSnow && !i.fromArtifact && !i.fromCreature && i.fromSourceIds.isEmpty &&
    i.colors.isEmpty && i.colorAmounts.isEmpty &&
    !i.anyAmount && !i.anyColorCount && i.riders.isEmpty

def ManaSpentInterest.pushUnique {α : Type} [BEq α] (xs : Array α) (x : α) : Array α :=
  if xs.contains x then xs else xs.push x

def ManaSpentInterest.merge (a b : ManaSpentInterest) : ManaSpentInterest :=
  { fromTreasure := a.fromTreasure || b.fromTreasure
    fromSnow := a.fromSnow || b.fromSnow
    fromArtifact := a.fromArtifact || b.fromArtifact
    fromCreature := a.fromCreature || b.fromCreature
    fromSourceIds := b.fromSourceIds.foldl ManaSpentInterest.pushUnique a.fromSourceIds
    colors := b.colors.foldl ManaSpentInterest.pushUnique a.colors
    colorAmounts := b.colorAmounts.foldl ManaSpentInterest.pushUnique a.colorAmounts
    anyAmount := a.anyAmount || b.anyAmount
    anyColorCount := a.anyColorCount || b.anyColorCount
    riders := b.riders.foldl ManaSpentInterest.pushUnique a.riders }

/-- Merge a precompiled `StaticManaSpentInterest` into `acc`, binding
`fromSource` to `owner?` when present. -/
def ManaSpentInterest.mergeStatic (acc : ManaSpentInterest) (owner? : Option ObjectId)
    (s : StaticManaSpentInterest) : ManaSpentInterest :=
  if s.isEmpty then acc
  else
    { fromTreasure := acc.fromTreasure || s.fromTreasure
      fromSnow := acc.fromSnow || s.fromSnow
      fromArtifact := acc.fromArtifact || s.fromArtifact
      fromCreature := acc.fromCreature || s.fromCreature
      fromSourceIds :=
        match owner? with
        | some id =>
          if s.fromSource then ManaSpentInterest.pushUnique acc.fromSourceIds id
          else acc.fromSourceIds
        | none => acc.fromSourceIds
      colors := s.colors.foldl ManaSpentInterest.pushUnique acc.colors
      colorAmounts := s.colorAmounts.foldl ManaSpentInterest.pushUnique acc.colorAmounts
      anyAmount := acc.anyAmount || s.anyAmount
      anyColorCount := acc.anyColorCount || s.anyColorCount
      riders := s.riders.foldl ManaSpentInterest.pushUnique acc.riders }

/-- Whether spending mana with a `.cantBeCountered` rider changes the outcome of
paying for `prop?` by granting `.uncounterableThisCast` (CR 106.6). -/
def cantBeCounteredRiderMatters (g : Game) (spend : ManaSpend)
    (prop? : Option ProposedSpell := none) : Bool :=
  spend.spell &&
    match prop? with
    | none => true
    | some prop =>
      prop.kind == .spell && !(g.findObject? prop.spellId).any g.uncounterableThisCast

/-- Whether spending mana with a creature-spell rider (`.gainsHaste` or
`.entersWithPlusOneCounters`) changes the outcome of paying for `prop?`
(CR 106.6 / 614.1c). -/
def creatureSpellRiderMatters (g : Game) (spend : ManaSpend)
    (prop? : Option ProposedSpell := none) : Bool :=
  spend.spell && spend.hasType .creature &&
    match prop? with
    | none => true
    | some prop =>
      prop.kind == .spell && (g.findObject? prop.spellId).any g.isCreature

private def modIsLayer3Or6 : ContinuousModification → Bool :=
  modAnyLeaf fun
    | .grantKeywords _ | .loseKeywords _ | .grantActivated _ | .grantTriggered _
    | .grantStatic _ | .copyActivatedFrom _ _ _ _ _ | .copyActivatedFromExpr _ _ | .loseAllAbilities | .becomeCopyOf .. => true
    | _ => false

/-- Aggregate all `ManaSpentPred` and `ValueExpr.manaSpent` interests across the
proposed spell, all live objects in active zones, waiting triggers,
`g.delayedTriggers`, and active continuous ability/copy effects, powered by
precompiled `-O1` `CardDef.manaSpentInterest` summaries (CR 106.6 / 400.7d). -/
def spellManaSpentInterest (g : Game) (spend : ManaSpend)
    (prop? : Option ProposedSpell := none) : ManaSpentInterest :=
  if !spend.spell then {}
  else Id.run do
    let mut acc : ManaSpentInterest := {}
    let ls := g.layerSummary
    let anyBfStaticLayer3Or6 : Bool :=
      (g.boardStaticsCandidates staticHasLayer3Or6Mod ls).any fun o =>
        (g.staticAbilities o).any fun
          | .continuous _ _ mod => modIsLayer3Or6 mod
          | _ => false
    let hasDynamicLayer3Or6 :=
      ls.hasCopy || ls.hasText || ls.hasAbilities || ls.hasGrantedStaticAbilities ||
        ls.hasCwAbilities || anyBfStaticLayer3Or6
    match prop? with
    | none =>
      acc := { acc with fromTreasure := true }
    | some prop =>
      if prop.kind != .spell then return {}
      if let some spell := g.findObject? prop.spellId then
        let bc := g.baseCard spell
        let oid := some spell.id
        if let some eff := g.currentSpellEffect spell then
          acc := acc.mergeStatic oid eff.manaSpentInterest
        else if bc.isModal then
          for m in g.evalSpellModes prop.caster spell do
            acc := acc.mergeStatic oid m.manaSpentInterest
        for ac in g.additionalCostsFor spell bc do
          acc := acc.mergeStatic oid ac.cost.manaSpentInterest
        acc := acc.mergeStatic oid bc.manaSpentInterest.permanent
        for kw in g.currentKeywords spell do
          acc := acc.mergeStatic oid kw.manaSpentInterest
        for ab in g.activatedAbilitiesOf spell do
          acc := acc.mergeStatic oid ab.manaSpentInterest
        for ab in g.triggeredAbilities spell do
          acc := acc.mergeStatic oid ab.manaSpentInterest
        for sa in g.staticAbilities spell do
          acc := acc.mergeStatic oid sa.manaSpentInterest
        if let some back := bc.otherFace then
          acc := acc.mergeStatic oid back.manaSpentInterest.spell
    for o in g.objects do
      if !o.status.phasedOut then
        let oid := some o.id
        if o.isOnBattlefield || o.zone == .command then
          if !hasDynamicLayer3Or6 && !o.status.faceDown && o.status.counters.isEmpty && !o.status.suspected then
            acc := acc.mergeStatic oid (g.fastBaseCard false o).manaSpentInterest.permanent
          else
            let l6 := g.evalLayer6Fast o
            for kw in l6.kw do
              acc := acc.mergeStatic oid kw.manaSpentInterest
            for ab in g.finishActivatedAbilities o l6.activated l6.strippedAllAbilities do
              acc := acc.mergeStatic oid ab.manaSpentInterest
            for ab in l6.triggers do
              acc := acc.mergeStatic oid ab.manaSpentInterest
            for (sa, _) in l6.staticsWithTs do
              acc := acc.mergeStatic oid sa.manaSpentInterest
        else if o.zone == .stack then
          let zk := o.zone.kind
          let srcOid := o.sourceId.orElse fun () => oid
          for ab in g.activatedAbilitiesOf o do
            if ab.activeZones.contains zk then
              acc := acc.mergeStatic oid ab.manaSpentInterest
          acc := acc.mergeStatic oid ((g.baseCard o).manaSpentInterestForZone zk)
          for ab in g.triggeredAbilities o do
            if ab.activeZones.contains zk then
              acc := acc.mergeStatic oid ab.manaSpentInterest
          if let some eff := o.abilityEffect then
            acc := acc.mergeStatic srcOid eff.manaSpentInterest
          if let some tab := o.triggeredAbility then
            acc := acc.mergeStatic srcOid tab.manaSpentInterest
          if let some eff := g.currentSpellEffect o then
            acc := acc.mergeStatic oid eff.manaSpentInterest
          for kw in g.currentKeywords o do
            acc := acc.mergeStatic oid kw.manaSpentInterest
          for sa in g.staticAbilities o do
            acc := acc.mergeStatic oid sa.manaSpentInterest
        else
          let zk := o.zone.kind
          if !hasDynamicLayer3Or6 then
            if !isFaceDownMasked o then
              acc := acc.mergeStatic oid (o.printed.manaSpentInterestForZone zk)
          else
            acc := acc.mergeStatic oid ((g.baseCard o).manaSpentInterestForZone zk)
            for ab in g.activatedAbilitiesOf o do
              if ab.activeZones.contains zk then
                acc := acc.mergeStatic oid ab.manaSpentInterest
            for ab in g.triggeredAbilities o do
              if ab.activeZones.contains zk then
                acc := acc.mergeStatic oid ab.manaSpentInterest
    for w in g.waitingTriggers do
      let srcOid := some w.source.id
      acc := acc.mergeStatic srcOid w.ability.manaSpentInterest
      if let some eff := w.abilityEffect then
        acc := acc.mergeStatic srcOid eff.manaSpentInterest
    for dt in g.delayedTriggers do
      if let some instr := dt.instruction? then
        acc := acc.mergeStatic (dt.source.map (·.id)) instr.manaSpentInterest
    for (_, eff) in g.activeEffects do
      match eff with
      | .layered sc (.abilities add _) d =>
        if g.durationActive d then
          let srcOid? := match sc with | .objects #[oid] => some oid | _ => none
          for kw in add.keywords do
            acc := acc.mergeStatic srcOid? kw.manaSpentInterest
          for sa in add.staticAbilities do
            acc := acc.mergeStatic srcOid? sa.manaSpentInterest
          for ab in add.triggeredAbilities do
            acc := acc.mergeStatic srcOid? ab.manaSpentInterest
      | .layered sc (.copy card) d =>
        if g.durationActive d then
          let srcOid? := match sc with | .objects #[oid] => some oid | _ => none
          acc := acc.mergeStatic srcOid? card.manaSpentInterest.spell
          if let some back := card.otherFace then
            acc := acc.mergeStatic srcOid? back.manaSpentInterest.spell
      | _ => pure ()
    return acc

/-- Whether spending mana from a *Path of Ancestry* source changes the outcome
of paying for `prop?` by triggering its scry 1 (CR 106.6). -/
def ancestryManaMatters (g : Game) (spend : ManaSpend)
    (prop? : Option ProposedSpell := none) : Bool :=
  spend.spell && spend.hasType .creature &&
    match prop? with
    | none => true
    | some prop =>
      prop.kind == .spell &&
        match g.findObject? prop.spellId with
        | none => false
        | some spell =>
          let liveCmds := g.objects.filter (fun o => o.owner == prop.caster && o.isCommander)
          let cmdTypes :=
            if !liveCmds.isEmpty then
              liveCmds.foldl (fun acc o => acc ++ (g.subtypes o).filter CardSubtype.isCreatureType) #[]
            else
              ((g.findPlayer? prop.caster).map (·.commanderCreatureTypes)).getD #[]
          g.isCreature spell &&
            !g.ancestryManaSpentOn spell.id &&
            (g.subtypes spell).any (fun sub => sub.isCreatureType && cmdTypes.contains sub)

/-- Whether spending mana with a `.onCastMayExileLinkedToSource` rider (e.g. *Forger's Foundry*)
can occur and change the outcome of paying for `prop?` (CR 106.6). -/
def onCastMayExileRiderMatters (g : Game) (spend : ManaSpend)
    (prop? : Option ProposedSpell := none) : Bool :=
  let matchesPred (pred : ManaObjectPred) : Bool :=
    pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander spend.manaValue spend.hasXInManaCost
  let hasMatchingRider (r : SpellRiderSpec) : Bool :=
    match r with
    | .onCastMayExileLinkedToSource pred => matchesPred pred
    | _ => false
  (spend.spell || prop?.any (·.kind == .spell)) &&
    (g.players.any (fun pl => pl.manaPool.units.any (fun u => u.allRiders.any hasMatchingRider)) ||
     g.battlefield.any fun o =>
       (g.manaAbilityDefs o).any fun d =>
         d.riders.any hasMatchingRider ||
           d.restriction.any (fun r => r.riders.any hasMatchingRider) ||
           d.modeChoices.any fun m =>
             m.riders.any hasMatchingRider ||
               m.restriction.any (fun r => r.riders.any hasMatchingRider))

/-- Whether spending mana from a Desert source matters for the proposed spell (e.g. *Cataclysmic Prospecting*). -/
def desertManaMatters (g : Game) (prop? : Option ProposedSpell := none) : Bool :=
  match prop? with
  | none => false
  | some prop =>
    prop.kind == .spell &&
      match g.findObject? prop.spellId with
      | none => false
      | some spell =>
        match g.currentSpellEffect spell with
        | none => false
        | some eff =>
          ({ expr := { shortCircuit := id
                       onValueExpr := fun v acc => acc || match v with
                         | .manaSpent _ _ _ (some _) _ _ => true
                         | _ => false } } : AstFold Bool).foldEffect false eff

/-- Whether spending mana with a `.copySpellOrAbility` rider (e.g. *Sunken Palace*)
can occur and change the outcome of paying for `prop?` (CR 106.6). -/
def copySpellOrAbilityRiderMatters (g : Game) (spend : ManaSpend)
    (prop? : Option ProposedSpell := none) : Bool :=
  (spend.spell ||
      prop?.any (fun pr => pr.kind == .spell || pr.kind == .activatedAbility)) &&
    (g.players.any (fun pl => pl.manaPool.units.any (·.hasRider .copySpellOrAbility)) ||
     g.battlefield.any fun o =>
       (g.manaAbilityDefs o).any fun d =>
         d.riders.contains .copySpellOrAbility ||
           d.restriction.any (fun r => r.riders.contains .copySpellOrAbility) ||
           d.modeChoices.any fun m =>
             m.riders.contains .copySpellOrAbility ||
               m.restriction.any (fun r => r.riders.contains .copySpellOrAbility))

/-- Material spell-mana outcome produced by spending `spentUnits` on `prop?`
(CR 106.6 / 614.1c). -/
def spellManaOutcome (g : Game) (spend : ManaSpend)
    (prop? : Option ProposedSpell) (spentUnits : Array ManaUnit) : SpellManaOutcome :=
  let interest := spellManaSpentInterest g spend prop?
  let cbcMatters := cantBeCounteredRiderMatters g spend prop?
  let crMatters := creatureSpellRiderMatters g spend prop?
  let trMatters := interest.fromTreasure
  let snowMatters := interest.fromSnow
  let artMatters := interest.fromArtifact
  let creMatters := interest.fromCreature
  let ancMatters := ancestryManaMatters g spend prop?
  let colorCount : Nat :=
    if !interest.anyColorCount then 0
    else
      (spentUnits.foldl (fun (acc : Array Color) u =>
        match u.mana with
        | .colored c => if acc.contains c then acc else acc.push c
        | .colorless => acc) #[]).size
  { cantBeCountered := cbcMatters && spentUnits.any (fun u =>
      u.allRiders.any fun
        | .cantBeCountered => true
        | .cantBeCounteredIf pred =>
          pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander spend.manaValue spend.hasXInManaCost
            spend.spellIsColorless spend.spellHasFreerunning spend.spellHasDevoid spend.spellNotOwnedByCaster
            spend.spellIsFaceDown spend.spellIsMulticolored
        | _ => false)
    gainsHaste := crMatters && spentUnits.any (fun u =>
      u.allRiders.any fun
        | .gainsHaste => true
        | .gainsHasteIf pred =>
          pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander spend.manaValue spend.hasXInManaCost
        | _ => false)
    extraPlusOneCounters :=
      let base :=
        if !crMatters then 0
        else
          spentUnits.foldl (fun acc u =>
            acc + u.allRiders.foldl (fun s r =>
              match r with
              | .entersWithPlusOneCounters n => s + n
              | .entersWithPlusOneCountersIf pred n =>
                if pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander spend.manaValue spend.hasXInManaCost then
                  s + n
                else s
              | _ => s) 0) 0
      let cmdBonus :=
        if !spend.isCommander then 0
        else
          spentUnits.foldl (fun acc u =>
            acc + (u.allRiders.filter (fun | .commanderCastCountPlusOneCounters => true | _ => false)).size) 0
      base + cmdBonus
    fromTreasure := trMatters && spentUnits.any (·.fromTreasure)
    fromSnow := snowMatters && spentUnits.any (·.fromSnow)
    artifactManaCount := if artMatters then (spentUnits.filter (·.fromArtifact)).size else 0
    creatureManaCount := if creMatters then (spentUnits.filter (·.fromCreature)).size else 0
    ancestryScry :=
      (ancMatters && spentUnits.any (fun u => u.source.any g.isAncestrySourceId)) ||
        (spend.isCommander && spentUnits.any (·.hasRider .onCommanderCastScryCount))
    fromSources :=
      interest.fromSourceIds.filter (fun sid => spentUnits.any (·.source == some sid))
    spentColors :=
      interest.colors.filter (fun c => spentUnits.any (·.mana == .colored c))
    spentColorCounts :=
      interest.colorAmounts.map (fun c =>
        (c, (spentUnits.filter (·.mana == .colored c)).size))
    spentAmount := if interest.anyAmount then spentUnits.size else 0
    spentColorCount := colorCount
    explicitRiders :=
      interest.riders.filter (fun r => spentUnits.any (·.hasRider r))
    copySpellOrAbilityCount :=
      if spend.spell || prop?.any (fun pr => pr.kind == .spell || pr.kind == .activatedAbility) then
        (spentUnits.filter (·.hasRider .copySpellOrAbility)).size
      else 0
    onCastMayExileCount :=
      if spend.spell || prop?.any (·.kind == .spell) then
        (spentUnits.filter fun u => u.allRiders.any fun
          | .onCastMayExileLinkedToSource pred =>
            pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander spend.manaValue spend.hasXInManaCost
          | _ => false).size
      else 0
    desertManaCount :=
      if desertManaMatters g prop? then
        (spentUnits.filter fun u =>
          u.sourceSubtypes.contains .desert ||
            u.source.any (fun sid => (g.findObject? sid).any (fun so => g.hasSubtype so .desert))).size
      else 0 }

/-- Whether activating non-plain mana ability `d` on `o` can change the material
spell-mana outcome relative to `outcome0` for `prop` (CR 106.6 / 614.1c). -/
def manaAbilityDefCanChangeOutcome (g : Game) (spend : ManaSpend)
    (prop : ProposedSpell) (o : GameObject) (d : ManaAbilityDef)
    (outcome0 : SpellManaOutcome) : Bool :=
  if d.extraEffect?.isSome || d.modeChoices.any (·.output?.isNone) then
    true
  else
  let interest := spellManaSpentInterest g spend (some prop)
  let cbcMatters := cantBeCounteredRiderMatters g spend (some prop)
  let crMatters := creatureSpellRiderMatters g spend (some prop)
  let ancMatters := ancestryManaMatters g spend (some prop)
  let copyMatters := copySpellOrAbilityRiderMatters g spend (some prop)
  let exileMatters := onCastMayExileRiderMatters g spend (some prop)
  let desertMatters := desertManaMatters g (some prop)
  let hasTwobrid := prop.cost.symbols.any (fun | .twobrid _ => true | _ => false)
  let p := (g.controllerOf o).getD o.owner
  let spendsPoolMana := (g.manaAbilityEffectiveCost p o d).includesManaPayment
  let anyOutcomeMatters := cbcMatters || crMatters || ancMatters || copyMatters || exileMatters || desertMatters || !interest.isEmpty
  if spendsPoolMana && anyOutcomeMatters && !(((g.findPlayer? p).map Player.manaPool).getD ({} : ManaPool)).units.isEmpty then
    true
  else
  let checkVariant (prodTypes : Array ManaType) (restr : Option ManaSpendRestriction)
      (riders : Array SpellRiderSpec) (srcId? : Option ObjectId) (isTr : Bool) (isArt : Bool) (isCre : Bool) (isSnow : Bool) : Bool :=
    !prodTypes.isEmpty && g.restrictionAllowsProposed restr prop &&
      let allRiders : Array SpellRiderSpec :=
        let fromRestr := match restr with | some r => r.riders | none => #[]
        riders.foldl (fun acc r => if acc.contains r then acc else acc.push r) fromRestr
      let hasCbc := allRiders.any fun
        | .cantBeCountered => true
        | .cantBeCounteredIf pred =>
          pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander spend.manaValue spend.hasXInManaCost
            spend.spellIsColorless spend.spellHasFreerunning spend.spellHasDevoid spend.spellNotOwnedByCaster
            spend.spellIsFaceDown spend.spellIsMulticolored
        | _ => false
      let hasHaste := allRiders.any (fun
        | .gainsHaste => true
        | .gainsHasteIf pred =>
          pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander spend.manaValue spend.hasXInManaCost
        | _ => false)
      let hasCounters := allRiders.any (fun
        | .entersWithPlusOneCounters n => n > 0
        | .entersWithPlusOneCountersIf pred n =>
          n > 0 && pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander spend.manaValue spend.hasXInManaCost
        | .commanderCastCountPlusOneCounters => spend.isCommander
        | _ => false)
      let isAnc := srcId?.any g.isAncestrySourceId ||
        (spend.isCommander && allRiders.contains .onCommanderCastScryCount)
      let hasCopyRider := allRiders.contains .copySpellOrAbility
      let hasExileRider := allRiders.any fun
        | .onCastMayExileLinkedToSource pred =>
          pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander spend.manaValue spend.hasXInManaCost
        | _ => false
      let isDesertSrc := srcId?.any (fun sid => (g.findObject? sid).any (fun so => g.hasSubtype so .desert))
      let hasHybridOrTwobridDisplace :=
        prop.cost.symbols.any fun
          | .hybrid a b => prodTypes.contains (.colored a) || prodTypes.contains (.colored b)
          | .colorlessHybrid c => prodTypes.contains (.colored c) || prodTypes.contains .colorless
          | .twobrid c => prodTypes.contains (.colored c)
          | _ => false
      let canDisplaceRiderTier :=
        restr.isSome || !allRiders.isEmpty || hasHybridOrTwobridDisplace || spendsPoolMana
      let addsAttr :=
        (hasCbc && !outcome0.cantBeCountered && cbcMatters) ||
        (hasHaste && !outcome0.gainsHaste && crMatters) ||
        (hasCounters && crMatters) ||
        (hasCopyRider && copyMatters) ||
        (hasExileRider && exileMatters) ||
        (isDesertSrc && desertMatters) ||
        (isTr && !outcome0.fromTreasure && interest.fromTreasure) ||
        (isSnow && !outcome0.fromSnow && interest.fromSnow) ||
        (isArt && interest.fromArtifact) ||
        (isCre && interest.fromCreature) ||
        (isAnc && !outcome0.ancestryScry && ancMatters) ||
        (srcId?.any (fun sid =>
          interest.fromSourceIds.contains sid && !outcome0.fromSources.contains sid)) ||
        interest.colors.any (fun c =>
          !outcome0.spentColors.contains c && prodTypes.contains (.colored c)) ||
        interest.colorAmounts.any (fun c => prodTypes.contains (.colored c)) ||
        (interest.anyColorCount &&
          prodTypes.any (fun | .colored _ => true | .colorless => false)) ||
        (interest.anyAmount && hasTwobrid && hasHybridOrTwobridDisplace) ||
        interest.riders.any (fun r =>
          allRiders.contains r && !outcome0.explicitRiders.contains r)
      let displacesAttr :=
        prop.cost.includesManaPayment &&
          ((outcome0.cantBeCountered && !hasCbc && canDisplaceRiderTier) ||
           (outcome0.gainsHaste && !hasHaste && canDisplaceRiderTier) ||
           (outcome0.extraPlusOneCounters > 0 && !hasCounters && canDisplaceRiderTier) ||
           (outcome0.copySpellOrAbilityCount > 0 && !hasCopyRider && canDisplaceRiderTier) ||
           (outcome0.onCastMayExileCount > 0 && !hasExileRider && canDisplaceRiderTier) ||
           (outcome0.desertManaCount > 0 && !isDesertSrc) ||
           (outcome0.fromTreasure && !isTr && canDisplaceRiderTier) ||
           (outcome0.fromSnow && !isSnow) ||
           (outcome0.artifactManaCount > 0 && !isArt) ||
           (outcome0.creatureManaCount > 0 && !isCre) ||
           (outcome0.ancestryScry && !isAnc) ||
           outcome0.fromSources.any (fun sid => srcId? != some sid) ||
           outcome0.spentColors.any (fun c => prodTypes.any (· != .colored c)) ||
           outcome0.spentColorCounts.any (fun (c, n) => n > 0 && prodTypes.any (· != .colored c)) ||
           (interest.anyColorCount && outcome0.spentColorCount > 0) ||
           (interest.anyAmount && hasTwobrid && (hasHybridOrTwobridDisplace || spendsPoolMana)) ||
           outcome0.explicitRiders.any (fun r =>
             !allRiders.contains r && canDisplaceRiderTier))
      addsAttr || displacesAttr
  let isTr := g.hasSubtype o .treasure
  let isArt := g.hasType o .artifact
  let isCre := g.isCreature o
  let isSnow := g.hasSupertype o .snow
  let variants : Array (Array ManaType × Option ManaSpendRestriction × Array SpellRiderSpec) :=
    if d.modeChoices.isEmpty then
      #[(d.output.producibleTypes, d.restriction, d.riders)]
    else
      d.modeChoices.filterMap fun m =>
        m.output?.map fun out => (out.producibleTypes, m.restriction, m.riders)
  let mainFlips :=
    variants.any fun (pts, restr, riders) =>
      checkVariant pts restr riders (some o.id) isTr isArt isCre isSnow
  if mainFlips then true
  else
    let producesAny := variants.any (fun (pts, _, _) => !pts.isEmpty)
    if o.isOnBattlefield && g.hasSubtype o .mountain && d.tap && producesAny then
      (g.mountainExtraRedEntriesThisTurn p).any fun (n, src?) =>
        n > 0 && checkVariant #[.colored .red] none #[] src? false false false false
    else false

private def maskBit (mask i : Nat) : Bool :=
  ((mask >>> i) &&& 1) == 1

private def sameLeftoverPool (a b : ManaPool) : Bool :=
  let ua := a.units
  let ub := b.units
  ua.size == ub.size &&
    ua.all (fun x => (ua.filter (· == x)).size == (ub.filter (· == x)).size)

private def anyDistinctPermGo (blocks : Array (Array ManaUnit))
    (onPerm : Array (Array ManaUnit) → Bool) :
    Nat → Array (Array ManaUnit) → Nat → Nat → Bool × Nat
  | _, _, _, 0 => (true, 0)
  | 0, chosen, _, rem => (onPerm chosen, rem - 1)
  | left + 1, chosen, usedMask, rem => Id.run do
    let mut r := rem
    let mut tried : Array (Array ManaUnit) := #[]
    for i in List.finRange blocks.size do
      if !maskBit usedMask i.val then
        let blk := blocks[i.val]'i.isLt
        if !tried.contains blk then
          tried := tried.push blk
          let (hit, r') :=
            anyDistinctPermGo blocks onPerm left (chosen.push blk) (usedMask ||| (1 <<< i.val)) r
          if hit then return (true, r')
          r := r'
    return (false, r)

private def canExtraPlainDfs (g : Game) (prop? : Option (PlayerId × ProposedSpell))
    (extraEntries : Array (GameObject × Array TapManaChoice))
    (flips : Array (Array ManaUnit) → Bool) (maxDepth : Nat)
    (idx depth : Nat) (curExtra : Array (Array ManaUnit))
    (usedIds : Array ObjectId) (budget : Nat) : Bool × Nat :=
  if budget == 0 then (false, 0)
  else if depth ≥ maxDepth then (false, budget)
  else if hidx : idx < extraEntries.size then
    let (src, cs) := extraEntries[idx]'hidx
    let nextIds := usedIds.push src.id
    let (hitTake, remBudget) :=
      if prop?.all (fun (p, prop) => g.tapPreservesPostManaCosts p prop nextIds) then
        cs.foldl (fun (found, b) ch =>
          if found || b == 0 then (found, b)
          else
            let nextExtra := curExtra.push (ch.applyToPool {}).units
            if flips nextExtra then (true, b - 1)
            else canExtraPlainDfs g prop? extraEntries flips maxDepth
              (idx + 1) (depth + 1) nextExtra nextIds (b - 1)) (false, budget)
      else (false, budget)
    if hitTake || remBudget == 0 then (hitTake, remBudget)
    else canExtraPlainDfs g prop? extraEntries flips maxDepth (idx + 1) depth curExtra usedIds remBudget
  else (false, budget)
termination_by extraEntries.size - idx

/-- Whether tapping one or more cost-preserving extra plain sources in
`allSources \ baseIds` alongside `minSubBlocks` on top of `initPool` can change
`SpellManaOutcome` away from `outcome0` (CR 106.6). -/
def canExtraPlainSourcesChangeOutcome (g : Game) (initPool : ManaPool)
    (minSubBlocks : Array (Array ManaUnit)) (cost : ManaCost)
    (allSources : Array (GameObject × Array ManaType))
    (baseIds : Array ObjectId) (spend : ManaSpend)
    (prop? : Option (PlayerId × ProposedSpell)) (outcome0 : SpellManaOutcome) : Bool :=
  let activeProp? := prop?.map (·.2)
  let interest := spellManaSpentInterest g spend activeProp?
  let cbcMatters := cantBeCounteredRiderMatters g spend activeProp?
  let crMatters := creatureSpellRiderMatters g spend activeProp?
  let trMatters := interest.fromTreasure
  let snowMatters := interest.fromSnow
  let artMatters := interest.fromArtifact
  let creMatters := interest.fromCreature
  let ancMatters := ancestryManaMatters g spend activeProp?
  let copyMatters := copySpellOrAbilityRiderMatters g spend activeProp?
  let extraEntries : Array (GameObject × Array TapManaChoice) :=
    allSources.filterMap fun (src, types) =>
      if baseIds.contains src.id then none
      else if !prop?.all (fun (p, prop) => g.tapPreservesPostManaCosts p prop (baseIds.push src.id)) then
        none
      else
        let cs := g.tapChoicesForSource src types cost (prop? := activeProp?)
          (maxZeroReps? := some 0) (needSingleTapResolution := false)
        if cs.isEmpty then none else some (src, cs)
  if extraEntries.isEmpty then false
  else
    let flips (extraBlocks : Array (Array ManaUnit)) : Bool :=
      let checkBlocks (blocks : Array (Array ManaUnit)) : Bool :=
        let units := blocks.foldl (fun acc blk => acc ++ blk) initPool.units
        match ({ units } : ManaPool).payUnits? cost spend with
        | some (_, spent) => spellManaOutcome g spend activeProp? spent != outcome0
        | none => false
      let testBaseWithSingleExtra (base : Array (Array ManaUnit)) (ex : Array ManaUnit) : Bool :=
        if base.isEmpty then checkBlocks #[ex]
        else
          let k := base.size
          (List.range (k + 1)).any fun pos =>
            checkBlocks (base.extract 0 pos ++ #[ex] ++ base.extract pos k)
      let anyDistinctPermWithinBudget (blocks : Array (Array ManaUnit)) (budget : Nat)
          (onPerm : Array (Array ManaUnit) → Bool) : Bool :=
        (anyDistinctPermGo blocks onPerm blocks.size #[] 0 budget).1
      if h1 : extraBlocks.size = 1 then
        let ex := extraBlocks[0]'(by omega)
        if minSubBlocks.size ≤ 1 then
          testBaseWithSingleExtra minSubBlocks ex
        else
          anyDistinctPermWithinBudget minSubBlocks 128 (fun base => testBaseWithSingleExtra base ex)
      else
        anyDistinctPermWithinBudget (minSubBlocks ++ extraBlocks) 128 checkBlocks
    let singleFlips :=
      extraEntries.any fun (_, cs) => cs.any fun ch => flips #[(ch.applyToPool {}).units]
    if singleFlips then true
    else
      let choiceRiders (ch : TapManaChoice) : Array SpellRiderSpec :=
        let fromRestr := match ch.restriction with | some r => r.riders | none => #[]
        ch.riders.foldl (fun acc r => if acc.contains r then acc else acc.push r) fromRestr
      let choiceHasCbc (ch : TapManaChoice) : Bool := (choiceRiders ch).any fun
        | .cantBeCountered => true
        | .cantBeCounteredIf pred =>
          pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander spend.manaValue spend.hasXInManaCost
            spend.spellIsColorless spend.spellHasFreerunning spend.spellHasDevoid spend.spellNotOwnedByCaster
            spend.spellIsFaceDown spend.spellIsMulticolored
        | _ => false
      let choiceHasCopyRider (ch : TapManaChoice) : Bool := (choiceRiders ch).contains .copySpellOrAbility
      let choiceHasHaste (ch : TapManaChoice) : Bool :=
        (choiceRiders ch).any (fun
          | .gainsHaste => true
          | .gainsHasteIf pred =>
            pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander spend.manaValue spend.hasXInManaCost
          | _ => false)
      let choiceHasCounters (ch : TapManaChoice) : Bool :=
        (choiceRiders ch).any (fun
          | .entersWithPlusOneCounters n => n > 0
          | .entersWithPlusOneCountersIf pred n =>
            n > 0 && pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander spend.manaValue spend.hasXInManaCost
          | .commanderCastCountPlusOneCounters => spend.isCommander
          | _ => false)
      let choiceHasSource (ch : TapManaChoice) (sid : ObjectId) : Bool :=
        ch.source == some sid || ch.extraRed.any (·.source == some sid)
      let choiceIsAnc (ch : TapManaChoice) : Bool :=
        ch.source.any g.isAncestrySourceId ||
          ch.extraRed.any (fun u => u.source.any g.isAncestrySourceId) ||
          (spend.isCommander && (choiceRiders ch).contains .onCommanderCastScryCount)
      let choiceHasColor (ch : TapManaChoice) (c : Color) : Bool :=
        ch.baseAdded.contains (.colored c) || ch.extraRed.any (·.mana == .colored c)
      let choiceHasColored (ch : TapManaChoice) : Bool :=
        ch.baseAdded.any (fun | .colored _ => true | .colorless => false) ||
          ch.extraRed.any (fun u => match u.mana with | .colored _ => true | .colorless => false)
      let manaOrderRank : ManaType → Nat
        | .colorless => 6
        | .colored .white => 5
        | .colored .blue => 4
        | .colored .black => 3
        | .colored .red => 2
        | .colored .green => 1
      let neededTypesInit : Array ManaType :=
        cost.symbols.foldl (fun acc sym =>
          match sym with
          | .colored c | .phyrexian c => acc.push (.colored c)
          | .colorless | .phyrexianColorless => acc.push .colorless
          | .hybrid a b | .hybridPhyrexian a b => acc.push (.colored a) |>.push (.colored b)
          | .colorlessHybrid c => acc.push (.colored c) |>.push .colorless
          | .twobrid c => acc.push (.colored c)
          | .generic _ | .x | .landDrop | .snow | .legendary => acc) #[]
      let greedyPass (keepChoice : TapManaChoice → Bool) : Bool := Id.run do
        let mut remNeeded := neededTypesInit
        let scoreChoice (ch : TapManaChoice) : Nat :=
          let restrScore :=
            match ch.restriction with
            | some r => if r.isNarrow then 4000 else 3000
            | none => 0
          let needHits :=
            ch.baseAdded.foldl (fun acc t => if remNeeded.contains t then acc + 1 else acc) 0
          let orderBonus :=
            ch.baseAdded.foldl (fun acc t => max acc (manaOrderRank t)) 0
          restrScore + needHits * 100 + ch.totalSize * 10 + orderBonus
        let mut cands : Array (Nat × GameObject × TapManaChoice) := #[]
        for (src, cs) in extraEntries do
          let mut best? : Option (Nat × TapManaChoice) := none
          for ch in cs do
            if keepChoice ch then
              let sc := scoreChoice ch
              match best? with
              | none => best? := some (sc, ch)
              | some (bestSc, _) => if sc > bestSc then best? := some (sc, ch)
          if let some (sc, ch) := best? then
            cands := cands.push (sc, src, ch)
        let sorted := cands.qsort (fun a b => a.1 > b.1)
        let mut extraBlocks : Array (Array ManaUnit) := #[]
        let mut usedIds := baseIds
        for (_, src, ch0) in sorted do
          let mut chosen := ch0
          if let some (_, cs) := extraEntries.find? (fun e => e.1.id == src.id) then
            let mut bestSc := scoreChoice ch0
            for ch in cs do
              if keepChoice ch then
                let sc := scoreChoice ch
                if sc > bestSc then
                  bestSc := sc
                  chosen := ch
          let nextIds := usedIds.push src.id
          if prop?.all (fun (p, prop) => g.tapPreservesPostManaCosts p prop nextIds) then
            usedIds := nextIds
            extraBlocks := extraBlocks.push (chosen.applyToPool {}).units
            for t in chosen.baseAdded do
              if let some idx := remNeeded.findIdx? (· == t) then
                remNeeded := remNeeded.eraseIdxIfInBounds idx
            if flips extraBlocks then
              return true
        return false
      let greedyFlips : Bool :=
        (outcome0.cantBeCountered && greedyPass (fun ch => !choiceHasCbc ch)) ||
        (outcome0.gainsHaste && greedyPass (fun ch => !choiceHasHaste ch)) ||
        (outcome0.extraPlusOneCounters > 0 && greedyPass (fun ch => !choiceHasCounters ch)) ||
        (outcome0.copySpellOrAbilityCount > 0 && greedyPass (fun ch => !choiceHasCopyRider ch)) ||
        (outcome0.fromTreasure && greedyPass (fun ch => !ch.fromTreasure)) ||
        (outcome0.fromSnow && greedyPass (fun ch => !ch.fromSnow)) ||
        (outcome0.artifactManaCount > 0 && greedyPass (fun ch => !ch.fromArtifact)) ||
        (outcome0.creatureManaCount > 0 && greedyPass (fun ch => !ch.fromCreature)) ||
        (outcome0.ancestryScry && greedyPass (fun ch => !choiceIsAnc ch)) ||
        (cbcMatters && !outcome0.cantBeCountered && greedyPass choiceHasCbc) ||
        (crMatters && !outcome0.gainsHaste && greedyPass choiceHasHaste) ||
        (crMatters && greedyPass choiceHasCounters) ||
        (copyMatters && greedyPass choiceHasCopyRider) ||
        (trMatters && !outcome0.fromTreasure && greedyPass (fun ch => ch.fromTreasure)) ||
        (interest.fromSnow && !outcome0.fromSnow && greedyPass (fun ch => ch.fromSnow)) ||
        (artMatters && greedyPass (fun ch => ch.fromArtifact)) ||
        (creMatters && greedyPass (fun ch => ch.fromCreature)) ||
        (ancMatters && !outcome0.ancestryScry && greedyPass choiceIsAnc) ||
        interest.fromSourceIds.any (fun sid =>
          if outcome0.fromSources.contains sid then greedyPass (fun ch => !choiceHasSource ch sid)
          else greedyPass (fun ch => choiceHasSource ch sid)) ||
        interest.colors.any (fun c =>
          if outcome0.spentColors.contains c then greedyPass (fun ch => !choiceHasColor ch c)
          else greedyPass (fun ch => choiceHasColor ch c)) ||
        interest.colorAmounts.any (fun c =>
          greedyPass (fun ch => choiceHasColor ch c) ||
          greedyPass (fun ch => !choiceHasColor ch c)) ||
        (interest.anyColorCount &&
          (greedyPass choiceHasColored ||
           greedyPass (fun ch => ch.baseAdded.contains .colorless) ||
           Color.all.any (fun c => greedyPass (fun ch => choiceHasColor ch c)))) ||
        (interest.anyAmount &&
          cost.symbols.any (fun | .twobrid _ => true | _ => false) &&
          cost.symbols.any (fun
            | .twobrid c => greedyPass (fun ch => choiceHasColor ch c)
            | .hybrid a b =>
              greedyPass (fun ch => choiceHasColor ch a) ||
                greedyPass (fun ch => choiceHasColor ch b)
            | .colorlessHybrid c =>
              greedyPass (fun ch => choiceHasColor ch c) ||
                greedyPass (fun ch => ch.baseAdded.contains .colorless)
            | _ => false)) ||
        interest.riders.any (fun r =>
          if outcome0.explicitRiders.contains r then
            greedyPass (fun ch => !(choiceRiders ch).contains r)
          else
            greedyPass (fun ch => (choiceRiders ch).contains r))
      if greedyFlips then true
      else
        let maxDepth := min extraEntries.size (max 2 cost.manaValue)
        let (hit, remBudget) :=
          canExtraPlainDfs g prop? extraEntries flips maxDepth 0 0 #[] baseIds 256
        hit || remBudget == 0

private def minSubPermSearch (blocks : Array (Array ManaUnit))
    (testOrder : Array (Array ManaUnit) → Bool) :
    Nat → Array (Array ManaUnit) → Nat → Bool
  | 0, chosen, _ => testOrder chosen
  | left + 1, chosen, usedMask =>
    (List.finRange blocks.size).any fun i =>
      if maskBit usedMask i.val then false
      else minSubPermSearch blocks testOrder left
        (chosen.push (blocks[i.val]'i.isLt)) (usedMask ||| (1 <<< i.val))

private def minSubOrderFlips (g : Game) (initPool : ManaPool)
    (blocks : Array (Array ManaUnit)) (cost : ManaCost) (spend : ManaSpend)
    (activeProp? : Option ProposedSpell) (left0 : ManaPool)
    (out0 : SpellManaOutcome) : Bool :=
  let testOrder (perm : Array (Array ManaUnit)) : Bool :=
    let u := perm.foldl (fun acc blk => acc ++ blk) initPool.units
    match ({ units := u } : ManaPool).payUnits? cost spend with
    | none => true
    | some (lp', su') =>
      let ro' := spellManaOutcome g spend activeProp? su'
      ro' != out0 || !sameLeftoverPool lp' left0
  let k := blocks.size
  if k < 2 || left0.units.isEmpty then false
  else if k ≤ 4 then
    minSubPermSearch blocks testOrder blocks.size #[] 0
  else Id.run do
    if testOrder blocks.reverse then return true
    for j in List.finRange blocks.size do
      let bj := blocks[j.val]'j.isLt
      let rest := blocks.extract 0 j.val ++ blocks.extract (j.val + 1) blocks.size
      if j.val > 0 && testOrder (#[bj] ++ rest) then return true
      if j.val + 1 < blocks.size && testOrder (rest.push bj) then return true
    let mut swaps := 0
    for i in List.finRange blocks.size do
      for j in List.finRange blocks.size do
        if i.val < j.val then
          let bi := blocks[i.val]'i.isLt
          let bj := blocks[j.val]'j.isLt
          if bi != bj && swaps < 64 then
            swaps := swaps + 1
            let b1 := blocks.set i.val bj i.isLt
            let swapped := b1.set j.val bi (by simp [b1])
            if testOrder swapped then return true
    return false

private def sameBlockSeq (a b : Array (Array ManaUnit)) : Bool :=
  if hsz : a.size = b.size then
    (List.finRange a.size).all fun i =>
      sameLeftoverPool { units := a[i.val]'i.isLt } { units := b[i.val]'(hsz ▸ i.isLt) }
  else false

private def collectUniqueOutcomes (g : Game) (pool : ManaPool) (cost : ManaCost)
    (spend : ManaSpend) (activeProp? : Option ProposedSpell)
    (needReps : Bool) (minUnits : Nat)
    (srcArr : Array (GameObject × Array TapManaChoice × Nat))
    (sufMax : Array Nat) (hsuf : sufMax.size = srcArr.size + 1)
    (curPool : ManaPool) (addedBlocks : Array (Array ManaUnit)) (idx : Nat)
    (outcomes : Array (ManaPool × SpellManaOutcome))
    (repAdded : Array (Array (Array ManaUnit)))
    (repOverflow : Bool) (budget : Nat) :
    Array (ManaPool × SpellManaOutcome) × Array (Array (Array ManaUnit)) × Bool × Nat :=
  if outcomes.size ≥ 2 || repOverflow || budget == 0 then
    (outcomes, repAdded, repOverflow, budget)
  else if hidx : idx < srcArr.size then
    if curPool.total + sufMax[idx]'(by omega) < minUnits then
      (outcomes, repAdded, repOverflow, budget)
    else
      let (_, cs, _) := srcArr[idx]'hidx
      cs.foldl (fun (acc, reps, ov, b) (ch : TapManaChoice) =>
        if acc.size ≥ 2 || ov || b == 0 then (acc, reps, ov, b)
        else
          let blk := (ch.applyToPool {}).units
          collectUniqueOutcomes g pool cost spend activeProp? needReps minUnits srcArr sufMax hsuf
            (ch.applyToPool curPool) (addedBlocks.push blk) (idx + 1) acc reps ov b)
        (outcomes, repAdded, repOverflow, budget)
  else
    match curPool.payUnits? cost spend with
    | none => (outcomes, repAdded, repOverflow, budget - 1)
    | some (leftPool, spentUnits) =>
      let rOut := spellManaOutcome g spend activeProp? spentUnits
      if addedBlocks.size ≥ 2 && !leftPool.units.isEmpty &&
          minSubOrderFlips g pool addedBlocks cost spend activeProp? leftPool rOut then
        (outcomes, repAdded, true, budget - 1)
      else
        let (repAdded, repOverflow) :=
          if !needReps || repAdded.any (fun a => sameBlockSeq a addedBlocks) then
            (repAdded, repOverflow)
          else if repAdded.size < 64 then
            (repAdded.push addedBlocks, repOverflow)
          else
            (repAdded, true)
        if outcomes.any (fun (lp, ro) => ro == rOut && sameLeftoverPool lp leftPool) then
          (outcomes, repAdded, repOverflow, budget - 1)
        else
          (outcomes.push (leftPool, rOut), repAdded, repOverflow, budget - 1)
termination_by srcArr.size - idx

private def uniqueSubsetHasUniqueOutcome (g : Game) (pool : ManaPool) (cost : ManaCost)
    (allSources minSub : Array (GameObject × Array ManaType))
    (spend : ManaSpend := {})
    (prop? : Option (PlayerId × ProposedSpell) := none) : Bool :=
  let activeProp? := prop?.map (·.2)
  let interest := spellManaSpentInterest g spend activeProp?
  let anyOutcomeMatters :=
    cantBeCounteredRiderMatters g spend activeProp? ||
      creatureSpellRiderMatters g spend activeProp? ||
      ancestryManaMatters g spend activeProp? ||
      copySpellOrAbilityRiderMatters g spend activeProp? ||
      !interest.isEmpty
  let minSubIds := minSub.map (·.1.id)
  let hasExtraPlain : Bool :=
    allSources.any fun (src, _) =>
      !minSubIds.contains src.id &&
        prop?.all (fun (p, prop) => g.tapPreservesPostManaCosts p prop (minSubIds.push src.id))
  let needReps : Bool := anyOutcomeMatters && hasExtraPlain
  let minUnits := Game.minManaUnitsForCost cost
  let roughMaxAdded : Nat :=
    minSub.foldl (fun acc (src, types) =>
      let cs := g.tapChoicesForSource src types cost (prop? := activeProp?)
        (maxZeroReps? := some 1) (needSingleTapResolution := false)
      acc + cs.foldl (fun m (ch : TapManaChoice) => max m ch.totalSize) 0) 0
  let maxZeroReps : Nat :=
    if anyOutcomeMatters || !pool.units.isEmpty || pool.total + roughMaxAdded > minUnits then 0
    else 1
  let srcArr : Array (GameObject × Array TapManaChoice × Nat) := minSub.map fun (src, types) =>
    let cs := g.tapChoicesForSource src types cost (prop? := activeProp?)
      (maxZeroReps? := some maxZeroReps) (needSingleTapResolution := false)
    let maxOut := cs.foldl (fun m (ch : TapManaChoice) => max m ch.totalSize) 0
    (src, cs, maxOut)
  let sufMax := buildSuffixSums srcArr.size (fun i hi => (srcArr[i]'hi).2.2)
  have hsuf : sufMax.size = srcArr.size + 1 :=
    buildSuffixSums_size srcArr.size (fun i hi => (srcArr[i]'hi).2.2)
  let (outcomes, repAdded, repOverflow, remBudget) :=
    collectUniqueOutcomes g pool cost spend activeProp? needReps minUnits srcArr sufMax hsuf
      pool #[] 0 #[] #[] false 4096
  if remBudget == 0 || repOverflow then false
  else
    match outcomes with
    | #[(_, outcome0)] =>
      if !needReps then true
      else if repAdded.isEmpty then false
      else
        !repAdded.any fun minSubBlocks =>
          canExtraPlainSourcesChangeOutcome g pool minSubBlocks cost allSources minSubIds
            spend prop? outcome0
    | _ => false

private def collectPreparedAt (n : Nat) (indexed : Array (Option PreparedManaSource))
    (hsize : indexed.size = n) (indices : Array (Fin n)) (idx : Nat)
    (acc : Array PreparedManaSource) : Array PreparedManaSource :=
  if hi : idx < indices.size then
    let k := indices[idx]'hi
    match indexed[k.val]'(by omega) with
    | some s => collectPreparedAt n indexed hsize indices (idx + 1) (acc.push s)
    | none => collectPreparedAt n indexed hsize indices (idx + 1) acc
  else acc
termination_by indices.size - idx

private theorem collectPreparedAt_valid (n : Nat) (indexed : Array (Option PreparedManaSource))
    (hsize : indexed.size = n)
    (hvalid : ∀ (k : Fin n) (s : PreparedManaSource), indexed[k.val]'(by omega) = some s → s.Valid)
    (indices : Array (Fin n)) (idx : Nat) (acc : Array PreparedManaSource)
    (hacc : ∀ s ∈ acc, s.Valid) :
    ∀ s ∈ collectPreparedAt n indexed hsize indices idx acc, s.Valid := by
  unfold collectPreparedAt
  split
  · rename_i hi
    dsimp only
    split
    · rename_i s hsEq
      apply collectPreparedAt_valid n indexed hsize hvalid indices (idx + 1) _
      intro x hx
      rcases Array.mem_push.mp hx with h1 | rfl
      · exact hacc x h1
      · exact hvalid (indices[idx]'hi) x hsEq
    · exact collectPreparedAt_valid n indexed hsize hvalid indices (idx + 1) acc hacc
  · exact hacc
termination_by indices.size - idx

/-- The unique inclusion-minimal non-empty set of sources that can pay `cost`,
if any, computed via exact $O(|P|)$ forced-source probing with equivalence-class
symmetry collapsing (CR 106.4 / 106.6 / 601.2g).

A non-empty set $M \subseteq S$ is the unique inclusion-minimal paying subset
(when `pool` alone cannot pay `cost`) if and only if $M = F$, where
$F = \{ s \in S \mid \neg \text{anySubsetOk}(S \setminus \{s\}) \}$, and
`subOk(F)` holds. -/
def uniquePayingSourceSet (g : Game) (pool : ManaPool) (cost : ManaCost)
    (sources : Array (GameObject × Array ManaType))
    (spend : ManaSpend := {})
    (prop? : Option (PlayerId × ProposedSpell) := none) :
    Option (Array (GameObject × Array ManaType)) :=
  if sources.isEmpty then none
  else
    let activeProp? := prop?.map (·.2)
    let indexedPrepared : Array (Option PreparedManaSource) :=
      sources.map fun (src, types) =>
        g.prepareManaSource src types cost spend activeProp? (needSingleTapResolution := false)
    have hidxSize : indexedPrepared.size = sources.size := by simp [indexedPrepared]
    have hidxValid : ∀ (k : Fin sources.size) (s : PreparedManaSource),
        indexedPrepared[k.val]'(by omega) = some s → s.Valid := by
      intro k s hsEq
      simp only [indexedPrepared, Array.getElem_map] at hsEq
      exact prepareManaSource_valid g (sources[k.val]'k.isLt).1 (sources[k.val]'k.isLt).2
        cost spend activeProp? false s hsEq
    let preparedAt (indices : Array (Fin sources.size)) : Array PreparedManaSource :=
      collectPreparedAt sources.size indexedPrepared hidxSize indices 0 #[]
    have preparedAt_valid (indices : Array (Fin sources.size)) :
        ∀ s ∈ preparedAt indices, s.Valid :=
      collectPreparedAt_valid sources.size indexedPrepared hidxSize hidxValid indices 0 #[]
        (by intro _ h; simp at h)
    let subOkIndices (indices : Array (Fin sources.size)) : Bool :=
      let ids := indices.map (fun i => (sources[i.val]'i.isLt).1.id)
      prop?.all (fun (p, prop) => g.tapPreservesPostManaCosts p prop ids) &&
        canPayPreparedExact pool (preparedAt indices) (preparedAt_valid indices) cost spend
    let anySubsetOkIndices (indices : Array (Fin sources.size)) : Bool :=
      (findCostPreservingPrepared? g pool cost (preparedAt indices) (preparedAt_valid indices)
        spend prop? #[] (needPlan := false)).isSome
    let checkOutcome (indices : Array (Fin sources.size)) : Option (Array (GameObject × Array ManaType)) :=
      let minSub := indices.map (fun i => sources[i.val]'i.isLt)
      if uniqueSubsetHasUniqueOutcome g pool cost sources minSub spend prop? then
        some minSub
      else none
    let allIndices : Array (Fin sources.size) := Array.finRange sources.size
    if pool.canPay cost spend then
      -- Only a single valid singleton can be the unique non-empty paying subset.
      let validSingles := allIndices.filter (fun i => subOkIndices #[i])
      if validSingles.size == 1 then checkOutcome validSingles else none
    else if !anySubsetOkIndices allIndices then
      none
    else Id.run do
      -- Probe once per symmetry equivalence class of sources.
      let symKey (i : Fin sources.size) : Option PostManaSourceKey :=
        match indexedPrepared[i.val]'(by omega) with
        | none => none
        | some s =>
          match prop? with
          | some (p, prop) =>
            let (allPicks, sacSrc, discSrc) := proposalPostManaCritInfo prop
            some (postManaSourceKey g p prop allPicks sacSrc discSrc s.obj s.choices)
          | none =>
            some (false, false, false, false, false, 0, #[],
              s.choices.map (fun ch => (ch.baseAdded, ch.extraRed, ch.restriction, ch.riders)))
      let mut keyCache : Array (PostManaSourceKey × Bool) := #[]
      let mut forcedIndices : Array (Fin sources.size) := #[]
      for i in Array.finRange sources.size do
        match symKey i with
        | none => pure () -- Unusable source can never be forced.
        | some k =>
          let mut isForced := false
          match keyCache.find? (·.1 == k) with
          | some (_, f) => isForced := f
          | none =>
            let withoutI := allIndices.extract 0 i.val ++ allIndices.extract (i.val + 1) sources.size
            let f := !anySubsetOkIndices withoutI
            keyCache := keyCache.push (k, f)
            isForced := f
          if isForced then
            forcedIndices := forcedIndices.push i
      if !forcedIndices.isEmpty && subOkIndices forcedIndices then
        return checkOutcome forcedIndices
      else
        return none

/-- Alias for `uniquePayingSourceSet`, retained for callers that previously
dispatched to a large-board fallback. -/
abbrev uniquePayingSourceSetLarge := @uniquePayingSourceSet

end Game
end Mtg.Engine
