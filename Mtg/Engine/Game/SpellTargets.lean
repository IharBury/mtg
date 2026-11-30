import Mtg.Engine.Game.Targeting

/-!
# Announcing targets and modes (CR 601.2b–d)

Legal targets and modes while announcing a spell or ability, optional
target slots, divided-damage announcement, and the default choices the
demo agent uses (CR 700.2 / 115.1c).
-/

namespace Mtg.Engine
namespace Game

def legalTargets (g : Game) (caster : PlayerId) (effect : Effect)
    (sourceId : Option ObjectId := none) : Array Target :=
  g.legalTargetsForSpec caster effect.effectiveTargetSpec sourceId

/-- What an Aura spell targets (CR 303.4a): reads any `StaticAbility.enchantRestriction`
slot, defaulting to `"Enchant creature"`. -/
def auraTargetSpec (aura : CardDef) (tcs : Array TextChange := #[]) : TargetSpec :=
  let sas :=
    if tcs.isEmpty then aura.staticAbilities
    else aura.staticAbilities.map (TextChange.applyStaticAbility tcs)
  match sas.findSome? StaticAbility.enchantRestriction? with
  | some slot => { slots := #[slot] }
  | none => .creature

/-- Legal targets for an Aura spell with “Enchant creature” (CR 303.4). -/
def legalAuraTargets (g : Game) (caster : PlayerId) (aura : CardDef)
    (sourceId : Option ObjectId := none) (tcs : Array TextChange := #[]) : Array Target :=
  g.legalTargetsForSpec caster (auraTargetSpec aura tcs) sourceId

/-- What an Aura object targets (CR 303.4a / 613.1c,f): reads Layer-6/Layer-3
`g.staticAbilities obj` for any `StaticAbility.enchantRestriction` slot,
defaulting to `"Enchant creature"`. -/
def auraTargetSpecOf (g : Game) (obj : GameObject) : TargetSpec :=
  match (g.staticAbilities obj).findSome? StaticAbility.enchantRestriction? with
  | some slot => { slots := #[slot] }
  | none => .creature

/-- Legal targets for an Aura object using Layer-6/Layer-3 `g.staticAbilities` (CR 303.4). -/
def legalAuraTargetsOf (g : Game) (caster : PlayerId) (obj : GameObject) : Array Target :=
  g.legalTargetsForSpec caster (g.auraTargetSpecOf obj) (some obj.id)

/-- Chosen mode of `o` if it is a modal spell on the stack (CR 700.2). -/
def chosenModeOf (g : Game) (o : GameObject) : Option Nat :=
  match g.stack.find? (fun e => e.objectId == o.id) with
  | some e => e.chosenMode
  | none => none

/-- Modes chosen for `o` on the stack, in printed order (CR 700.2). -/
def chosenModesOf (g : Game) (o : GameObject) : Array Nat :=
  match g.stack.find? (fun e => e.objectId == o.id) with
  | some e => ((e.chosenMode.toArray ++ e.extraModes).qsort (· < ·))
  | none => #[]

/-- Effective `TargetSpec` of a single mode (CR 115.1c / 601.2c / 700.2). -/
def modeTargetSpec (m : Effect) : TargetSpec :=
  m.targets

/-- One effect standing for several chosen modes while targets are
announced: the instances of “target” of each mode, in printed order. -/
def combinedModesEffect (modes : Array Effect) : Option Effect :=
  match modes.toList with
  | [] => none
  | [e] => some e
  | e :: _ =>
    let targeted := modes.filter (·.requiresTarget)
    match targeted.toList with
    | [] => some { e with targets := .none }
    | t0 :: tRest =>
      let spec := tRest.foldl (fun s m => s.append (modeTargetSpec m)) (modeTargetSpec t0)
      some { e with targets := spec }

/-- Combine the chosen modes of a modal triggered ability into one effect,
preserving the targeting shapes of every targeted mode in printed order (CR 700.2). -/
def combineTriggerModes (modes : Array Effect) (chosen : Array Nat) : Option Effect :=
  let picked := (chosen.qsort (· < ·)).filterMap (modes[·]?)
  match picked.toList with
  | [] => none
  | [e] => some e
  | es =>
    let targeted := picked.filter (·.requiresTarget)
    let targets : TargetSpec :=
      match targeted.toList with
      | [] => .none
      | [t0] => modeTargetSpec t0
      | t0 :: tRest =>
        tRest.foldl (fun s m => s.append (modeTargetSpec m)) (modeTargetSpec t0)
    some {
      targets
      body := .seq (es.toArray.map (·.body)) }

/-- Structural body matching *The Eagles Are Coming!* (kicker widens its
target count from 1 to any number, CR 702.33g / 601.2c). -/
private def eaglesAreComingBody : Instruction :=
  .bind ⟨0⟩ (Instruction.bounce .allTargets)
    (.installEffect (.createDelayedTrigger {
      pattern := .stepEachUpkeep
      duration := .indefinite
      oneShot := true
      effect := {
        body := Instruction.createTokens .birdSoldier (.stepMetric .movedCount ⟨0⟩)
      }
    }))

/-- Structural `Effect` matching *Call Damage Control* (multi-clause graveyard
return represented as a single up-to-2 `TargetSpec` for round-trip printing). -/
def returnUpToTwoGyModalEffect : Effect :=
  Effect.mkSpell (.single {
      domain := .object .yourGraveyard (.all #[
        .any #[.hasType .artifact, .hasType .creature, .hasType .enchantment, .hasType .land],
        .isKind .card])
      count := .upTo 2 })
    (.moveZone .allTargets (.hand .controller) .returnToHand {})

/-- Structural `Effect` matching `"put a +1/+1 counter on each of up to X target
creatures you control"` where X is the life gained in the triggering event. -/
def resourceGainLifePlusOnesEffect : Effect :=
  { targets := TargetSpec.creatureYouControl.asAnyNumber
    body := Instruction.putPlusOne .allTargets 1 }

/-- The targets a kicked spell announces instead (CR 702.33g / 601.2c): The
Eagles Are Coming! chooses any number of creatures you own, and target-replacing
kickers (e.g. Galadriel's Dismissal) switch via `altDomainIf?`. -/
def kickedSpellEffect (e : Effect) : Effect :=
  if e.body == eaglesAreComingBody then
    { e with
      targets := .ofDomain
        (.object .battlefield (ObjectPred.andAll #[.hasType .creature, .ownedBy .you]))
        .anyNumber }
  else
    match e.targets.slots[0]?.bind (·.altDomainIf?) with
    | some (Condition.castPred (.wasKicked .this), altDom) =>
      let slot0 := e.targets.slots[0]!
      let altCount : CountRange :=
        if altDom == slot0.domain then .anyNumber else slot0.count
      { e with
        targets := { e.targets with
          slots := e.targets.slots.set! 0
            { slot0 with domain := altDom, count := altCount, altDomainIf? := none } } }
    | _ => e

/-- True when `c` is a “Choose up to two” graveyard-return modal spell
(*Call Damage Control*, whose printed representation uses
`returnUpToTwoGyModalEffect` so its multi-clause choice round-trips cleanly). -/
def isReturnUpToTwoGyModal (c : CardDef) : Bool :=
  c.spellEffect.any (·.body == returnUpToTwoGyModalEffect.body)

/-- The four CR 700.2 modes of *Call Damage Control* in printed order:
0 = target artifact card, 1 = target creature card,
2 = target enchantment card, 3 = target land card (in your graveyard). -/
def returnUpToTwoGyModes : Array Effect :=
  #[.artifact, .creature, .enchantment, .land].map fun ty =>
    Effect.mkSpell
      (.ofDomain (.object .yourGraveyard (ObjectPred.andAll #[.isKind .card, .hasType ty])))
      (.moveZone .allTargets (.hand .controller) .returnToHand {})

/-- Modes a modal spell face offers during CR 601.2b announcement. -/
def effectiveSpellModes (c : CardDef) : Array Effect :=
  if isReturnUpToTwoGyModal c then returnUpToTwoGyModes
  else c.modes

/-- True when `c` announces modes at CR 601.2b (`c.isModal` or `isReturnUpToTwoGyModal c`). -/
def isModalSpellFace (c : CardDef) : Bool :=
  c.isModal || isReturnUpToTwoGyModal c

/-- Modes of `spell` after Layer 1 copy, Layer 3 text-changing effects, and
`eachOpponent` target expansion (CR 612 / 613.1c / 700.2). -/
def evalSpellModes (g : Game) (p : PlayerId) (spell : GameObject) : Array Effect :=
  let bc := g.baseCard spell
  let tcs := g.evalLayer3 spell
  let stackId := if spell.zone == .stack then some spell.id else none
  (effectiveSpellModes bc).map fun e =>
    let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
    g.expandEachOpponentEffect p m stackId

/-- Spell effect of `o` after a modal choice, if one has been announced (CR 700.2),
after Layer 1 copy and Layer 3 text-changing effects (CR 612 / 613.1c).
With `extra` modes, the combined effect of all of them. -/
def spellEffectOf (g : Game) (o : GameObject) (chosenMode : Option Nat)
    (extra : Array Nat := #[]) (kicked : Bool := false) : Option Effect :=
  let bc := g.baseCard o
  let tcs := g.evalLayer3 o
  let caster :=
    ((g.stackEntry? o.id).map (·.controller)).orElse (fun _ => g.controllerOf o)
      |>.getD o.owner
  let stackId := if o.zone == .stack then some o.id else none
  let evalEff (e : Effect) : Effect :=
    let e' := if kicked then kickedSpellEffect e else e
    let e'' := if tcs.isEmpty then e' else TextChange.applyEffect tcs e'
    g.expandEachOpponentEffect caster e'' stackId
  if isModalSpellFace bc then
    let modes := effectiveSpellModes bc
    match chosenMode with
    | some i =>
      if extra.isEmpty then modes[i]?.map evalEff
      else combinedModesEffect ((((#[i] ++ extra).qsort (· < ·)).filterMap (modes[·]?)).map evalEff)
    | none => none
  else
    bc.spellEffect.map evalEff

/-- Spell effect of `o` using the mode announced on the stack, if any (CR 700.2),
after Layer 1 copy and Layer 3 text-changing effects (CR 612 / 613.1c). -/
def currentSpellEffect (g : Game) (o : GameObject) : Option Effect :=
  let kicked := g.wasKicked o.id
  match g.stack.find? (fun e => e.objectId == o.id) with
  | some e => g.spellEffectOf o e.chosenMode e.extraModes (kicked := kicked)
  | none => g.spellEffectOf o none (kicked := kicked)

/-- Legal targets for card face `c`, using `chosenMode` when a modal mode has
been announced (CR 115.1, 303.4, 601.2c). `none` on a modal card unions every
mode's targets (used when beginning to cast). -/
def legalTargetsForFace (g : Game) (p : PlayerId) (c : CardDef)
    (chosenMode : Option Nat := none) (tcs : Array TextChange := #[])
    (sourceId : Option ObjectId := none) : Array Target :=
  let evalEff (e : Effect) : Effect :=
    g.expandEachOpponentEffect p (if tcs.isEmpty then e else TextChange.applyEffect tcs e)
  let modes := effectiveSpellModes c
  if isModalSpellFace c && chosenMode.isNone then
    modes.foldl (fun acc e => acc ++ g.legalTargets p (evalEff e) sourceId) #[]
  else
    let effect :=
      if isModalSpellFace c then chosenMode.bind (fun i => modes[i]?)
      else c.spellEffect
    match effect with
    | some e => g.legalTargets p (evalEff e) sourceId
    | none =>
      if c.isAura then
        match sourceId.bind g.findObject? with
        | some obj =>
          let auraObj :=
            if c == g.baseCard obj then obj
            else { obj with printed := c, status := { obj.status with faceDown := (c.name == "") } }
          g.legalAuraTargetsOf p auraObj
        | none => g.legalAuraTargets p c sourceId tcs
      else #[]

/-- Legal targets for beginning to cast `o`, or for the chosen mode (CR 115.1, 303.4, 601.2c). -/
def legalSpellTargets (g : Game) (p : PlayerId) (o : GameObject) : Array Target :=
  g.legalTargetsForFace p (g.baseCard o) (g.chosenModeOf o) (g.evalLayer3 o) (some o.id)

/-- Whether `c` may be proposed kicked with legal targets even when none of its unkicked
targets are legal: kicker may be chosen at CR 601.2b, and the kicked effect then announces
its own targets at CR 601.2c (CR 702.33d,g). Choosing not to kick afterwards with no legal
unkicked target reverses the proposal (CR 734.1). -/
def kickedFaceHasLegalTarget (g : Game) (p : PlayerId) (c : CardDef)
    (tcs : Array TextChange := #[]) (sourceId : Option ObjectId := none) : Bool :=
  match c.kicker, c.spellEffect with
  | some _, some e =>
    if isModalSpellFace c then false
    else
      let k := kickedSpellEffect e
      let k' := g.expandEachOpponentEffect p (if tcs.isEmpty then k else TextChange.applyEffect tcs k)
      !k'.requiresTarget || k'.targets.allowsZero ||
        g.effectHasEnoughTargets p k' sourceId
  | _, _ => false

/-- Whether `e` currently has enough legal targets, or does not require one
(CR 601.2c / 602.2b / 115.3 / 115.5). -/
def modeIsChoosable (g : Game) (p : PlayerId) (e : Effect)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none) : Bool :=
  let e := g.expandEachOpponentEffect p e stackSelfId
  !e.requiresTarget || e.targets.allowsZero ||
    g.effectHasEnoughTargets p e sourceId stackSelfId

/-- Legal mode indices for a modal spell (CR 700.2a). Untargeted modes stay
choosable even when another mode has no legal target. -/
def legalModes (g : Game) (p : PlayerId) (o : GameObject) : Array Nat :=
  let bc := g.baseCard o
  if !isModalSpellFace bc then #[]
  else
    let modes := g.evalSpellModes p o
    Id.run do
      let mut acc : Array Nat := #[]
      for i in [0:modes.size] do
        if g.modeIsChoosable p modes[i]! (some o.id) then
          acc := acc.push i
      return acc

/-- True when `e` targets a stack spell an opponent of `p` controls. -/
def effectHasOppSpellTarget (g : Game) (p : PlayerId) (e : Effect) : Bool :=
  e.targetSpec.targetsStackSpell &&
    (g.legalTargetsForSpec p e.targets).any (g.isOppStackSpellTarget p)

/-- Default mode: a preferred mode if that mode is legal, else the first legal
mode. Spell-counter modes are skipped unless an opponent's spell is a legal
target, so the demonstration agent does not counter its own spells. -/
def defaultMode (g : Game) (p : PlayerId) (spell : GameObject) : Option Nat :=
  let legal := g.legalModes p spell
  let modes := g.evalSpellModes p spell
  let modeAt? (i : Nat) : Option Effect := modes[i]?
  let avoidOwnCounter (i : Nat) : Bool :=
    match modeAt? i with
    | some e => e.targetSpec.targetsStackSpell && !g.effectHasOppSpellTarget p e
    | none => false
  let usable := legal.filter (fun i => !avoidOwnCounter i)
  let pool := if usable.isEmpty then legal else usable
  let preferredIdx := pool.find? (fun i =>
    match modeAt? i with
    | some e => e.isPreferredDefaultMode
    | none => false)
  match preferredIdx with
  | some i => some i
  | none => pool[0]?

/-- The spell, activated ability, or triggered ability currently waiting for
targets (CR 601.2c / 603.3d). -/
def objectAwaitingTargets (g : Game) : Option GameObject :=
  match g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
  | some o => some o
  | none => g.triggerNeedingTargets.bind (fun e => g.findObject? e.objectId)

/-- True while announcing a “divided as you choose” damage trigger (CR 601.2d). -/
def announcingDividedDamage (g : Game) : Bool :=
  match g.objectAwaitingTargets with
  | some o => (o.triggeredAbility.bind TriggeredAbility.dividedDamage?).isSome
  | none => false

/-- Targeting specification of the object currently being announced (CR 601.2c). -/
def targetSpecOf (g : Game) (obj : GameObject) : TargetSpec :=
  let tcs := g.evalLayer3 obj
  let fromObj : TargetSpec :=
    match obj.abilityEffect with
    | some e =>
      let e' := if tcs.isEmpty then e else TextChange.applyEffect tcs e
      e'.targets
    | none =>
      match obj.triggeredAbility with
      | some ab =>
        let ab' := if tcs.isEmpty then ab else TextChange.applyTriggeredAbility tcs ab
        ab'.targetSpec
      | none =>
        match g.currentSpellEffect obj with
        | some e => e.targets
        | none =>
          if g.isAura obj then g.auraTargetSpecOf obj
          else .none
  match g.proposedSpell with
  | some prop =>
    if prop.spellId == obj.id then
      prop.targetSpecOverride.getD fromObj
    else fromObj
  | none => fromObj

/-- Targeting preference of the object currently being announced for the
demonstration agent (computed purely from `(TargetSpec, Instruction)`). -/
def targetPreferenceOf (g : Game) (obj : GameObject) : TargetPreference :=
  let tcs := g.evalLayer3 obj
  let fromObj : TargetPreference :=
    match obj.abilityEffect with
    | some e =>
      let e' := if tcs.isEmpty then e else TextChange.applyEffect tcs e
      e'.targetPreference
    | none =>
      match obj.triggeredAbility with
      | some ab =>
        let ab' := if tcs.isEmpty then ab else TextChange.applyTriggeredAbility tcs ab
        ab'.effect.targetPreference
      | none =>
        match g.currentSpellEffect obj with
        | some e => e.targetPreference
        | none =>
          if g.isAura obj then
            let s := g.auraTargetSpecOf obj
            if s == .creature || s == .creatureYouControl then .own
            else s.defaultPreference
          else .own
  match g.proposedSpell with
  | some prop =>
    if prop.spellId == obj.id then
      match prop.targetSpecOverride with
      | some ts => ts.defaultPreference
      | none => fromObj
    else fromObj
  | none => fromObj

/-- Current instance of the word “target” being announced (0-based).
Skipped optional slots count toward this index so the next instance is
the next “target” word in the card text (CR 601.2c). -/
def currentTargetSlot (g : Game) (obj : GameObject) : Nat :=
  match g.stackEntry? obj.id with
  | some e => e.targets.size + e.skippedOptionalSlots.size
  | none => 0

/-- Skip the current optional “up to one” instance without announcing a
target, recording its 0-based slot index (CR 115.1c / 601.2c). -/
def skipOptionalTargetSlot (g : Game) (objectId : ObjectId) : Game :=
  match g.findObject? objectId, g.stackEntry? objectId with
  | some obj, some _ =>
    let slot := g.currentTargetSlot obj
    g.change (.stackEntry objectId (.skipOptionalSlot slot))
  | _, _ => g

/-- Record whether every instance of “target” on this stack object has been
announced. A triggered ability with several instances stays unfinished until
the last one is chosen or skipped (CR 603.3d). -/
def markTargetsAnnounced (g : Game) (objectId : ObjectId) (done : Bool) : Game :=
  if g.stack.any (fun e => e.objectId == objectId) then
    g.change (.stackEntry objectId (.targetsAnnounced done))
  else g

/-- True when the current instance of “target” is optional (“up to one”). -/
def canSkipCurrentOptionalSlot (g : Game) (obj : GameObject) : Bool :=
  let spec := g.targetSpecOf obj
  let i := g.currentTargetSlot obj
  spec.isMultiSlot && i < spec.totalPositions && spec.isOptionalPos i

/-- Legal targets for the object currently being announced (spell or ability).
Already-chosen targets are excluded (CR 115.3). Multiple instances of the
word “target” offer the next unset slot from `TargetSpec.slotAtPos`.
Multiple targets of one instance are announced together. -/
def legalProposedTargets (g : Game) (p : PlayerId) (o : GameObject) : Array Target :=
  let (already, skipped) :=
    match g.stackEntry? o.id with
    | some e => (e.targets, e.skippedOptionalSlots)
    | none => (#[], #[])
  let spec := g.targetSpecOf o
  let curPos := g.currentTargetSlot o
  let slot := spec.slotAtPos curPos
  let selfSource := o.sourceId.orElse (fun _ => if o.zone == .stack then some o.id else none)
  let selfStackId := if o.zone == .stack then some o.id else none
  let priorPos : Array Nat :=
    if skipped.isEmpty then (List.range already.size).toArray
    else ((List.range curPos).filter (fun s => !skipped.contains s)).toArray
  let forbidden : Array Target :=
    if spec.isSingleSlot then already
    else
      Id.run do
        let mut out : Array Target := #[]
        for grp in spec.distinctPosGroups do
          if grp.contains curPos then
            for idx in [0:already.size] do
              if grp.contains (priorPos[idx]?.getD idx) then
                out := out.push already[idx]!
        return out
  let legal := (g.legalTargetsForSlot p slot selfSource selfStackId).filter (fun t => !forbidden.contains t)
  let priorChosen : Array (Nat × Target) :=
    (List.range already.size).toArray.map (fun idx => (priorPos[idx]?.getD idx, already[idx]!))
  let constraintGrps := spec.constraintPosGroups
  let legal :=
    if constraintGrps.any (fun (_, grp) => grp.contains curPos) then
      legal.filter fun t =>
        constraintGrps.all fun (gc, grp) =>
          if !grp.contains curPos then true
          else
            let inGrp :=
              if spec.isSingleSlot then already
              else (priorChosen.filter fun (j, _) => grp.contains j).map (·.2)
            g.satisfiesGroupConstraint p selfSource gc (inGrp.push t)
    else legal
  if spec.isSingleSlot then
    if slot.minCount > 1 && slot.groupConstraint?.isSome && already.isEmpty then
      let remaining : List (Nat × Array Target) :=
        ((List.range slot.minCount).drop 1).map fun s => (s, legal)
      legal.filter fun t =>
        g.slotAssignmentExists p selfSource spec remaining #[(0, t)]
    else legal
  else if curPos >= spec.totalPositions then legal
  else
    let totalPos := spec.totalPositions
    let remPositions : List Nat := (List.range totalPos).drop (curPos + 1)
    if remPositions.isEmpty then legal
    else
      -- Cache per-slot candidate arrays so multi-position slots evaluate `legalTargetsForSlot` once.
      let slotCands : Array (Option (Array Target)) := Id.run do
        let mut cache : Array (Option (Array Target)) := Array.replicate spec.slots.size none
        for s in remPositions do
          let si := spec.slotIndexOfPos s
          if cache[si]?.join.isNone then
            cache := cache.set! si (some (g.legalTargetsForSlot p (spec.slotAtPos s) selfSource selfStackId))
        return cache
      let remainingPos : List (Nat × Array Target) :=
        remPositions.map fun s => (s, (slotCands[spec.slotIndexOfPos s]?.join).getD #[])
      let curCoupled :=
        constraintGrps.any (fun (_, grp) => grp.contains curPos) ||
          spec.distinctPosGroups.any (fun grp =>
            grp.contains curPos && remPositions.any (fun s => !spec.isOptionalPos s && grp.contains s))
      if !curCoupled then
        if g.slotAssignmentExists p selfSource spec remainingPos priorChosen then legal else #[]
      else
        legal.filter fun t =>
          g.slotAssignmentExists p selfSource spec remainingPos (priorChosen.push (curPos, t))

/-- Required and maximum announced targets for `obj` (CR 601.2c). Spells
such as Gaze in Wonder require one target and allow a second; every target
of that one instance of the word “target” is announced together. -/
def announcedTargetBounds (g : Game) (obj : GameObject) : Nat × Nat :=
  match g.currentSpellEffect obj with
  | some e => (e.targets.minTargetCount, e.targets.maxTargetCount)
  | none =>
    match obj.abilityEffect with
    | some e => (e.targets.minTargetCount, e.targets.maxTargetCount)
    | none =>
      match obj.triggeredAbility with
      | some ab =>
        let spec := ab.targetSpec
        let lifeTargets := ab.effect == resourceGainLifePlusOnesEffect
        let minN := if lifeTargets then 0 else spec.minTargetCount
        let maxN :=
          if lifeTargets then ((g.lastKnownPowerOf? obj.id).getD 0).toNat
          else spec.maxTargetCount
        -- “Up to one” is min 0, max the printed count (usually 1).
        -- Heroic Feast’s maximum is the life gained in that event.
        (minN, maxN)
      | none => (1, 1)

/-- True when at least the required targets are announced and another
optional target may still be chosen. Unused for one-word variable counts
such as “one or two target creatures”, which are announced together. -/
def canFinishOptionalTargets (g : Game) (obj : GameObject) : Bool :=
  match g.stackEntry? obj.id with
  | none => false
  | some e =>
    let spec := g.targetSpecOf obj
    if !spec.isMultiSlot then false
    else
      let (minN, maxN) := g.announcedTargetBounds obj
      let cur := g.currentTargetSlot obj
      let total := spec.totalPositions
      e.targets.size >= minN && e.targets.size < maxN &&
        cur < total &&
        ((List.range total).drop cur).all spec.isOptionalPos

/-- True while announcing several targets of one instance of the word “target”
that is not a damage division (e.g. “one or two target creatures”). -/
def announcingSameWordMultiTargets (g : Game) : Bool :=
  match g.objectAwaitingTargets with
  | some o =>
    let spec := g.targetSpecOf o
    if !spec.isMultiSlot then
      (g.announcedTargetBounds o).2 > 1 && !g.announcingDividedDamage
    else
      let (s, e) := spec.instanceGroupBounds (g.currentTargetSlot o)
      e - s > 1 && !g.announcingDividedDamage
  | none => false

/-- Whether this activated ability currently has a legal target, or does not
require one (CR 702.6 / 601.2c / 702.16b). Subtype- and worthy-restricted Equip
targets are encoded directly in `ab.effect.targets`. -/
def abilityCanChooseTarget (g : Game) (p : PlayerId) (ab : ActivatedAbility)
    (sourceId : Option ObjectId := none) : Bool :=
  if ab.isEquipWorthy && ab.effect.targetSpec == .creatureYouControl then
    !(g.legalTargetsForSpec p .worthyCreatureYouControl sourceId).isEmpty
  else
    match ab.equipSubtype? with
    | some t =>
      if ab.effect.targetSpec == .creatureYouControl then
        !(g.legalTargetsForSpec p (.creatureYouControlSubtype t) sourceId).isEmpty
      else
        ab.allModes.any (fun m => g.modeIsChoosable p m sourceId)
    | none => ab.allModes.any (fun m => g.modeIsChoosable p m sourceId)

/-- Last target in `legal` matching `pred`. -/
def lastLegalTarget (legal : Array Target) (pred : Target → Bool) : Option Target :=
  legal.filter pred |>.back?

/-- Whether this target is a permanent `p` controls. -/
def isOwnPermanentTarget (g : Game) (p : PlayerId) : Target → Bool
  | .permanent oid => (g.findObject? oid).any (fun o => g.controlledBy o p)
  | _ => false

/-- Whether this target is a permanent an opponent of `p` controls. -/
def isOppPermanentTarget (g : Game) (p : PlayerId) : Target → Bool
  | .permanent oid =>
    (g.findObject? oid).any (fun o =>
      (g.livingOpponents p).any (fun pl => g.controlledBy o pl.id))
  | _ => false

/-- Default choice among `legal` for this targeting preference (CR 601.2c). -/
def preferredTarget (g : Game) (p : PlayerId) (prefer : TargetPreference)
    (legal : Array Target) : Option Target :=
  let own := lastLegalTarget legal (fun t =>
    g.isOwnPermanentTarget p t || g.isOwnStackSpellTarget p t)
  let opp := lastLegalTarget legal (fun t =>
    g.isOppPermanentTarget p t || g.isOppStackSpellTarget p t)
  match prefer with
  | .own => own
  | .opponent => opp
  | .opponentPlayer =>
    let player := Target.player (g.opponent p)
    if legal.contains player then some player else legal[0]?
  | .last => legal.back?
  | .ownThenOpponent => own <|> opp
  | .selfPlayer =>
    let player := Target.player p
    if legal.contains player then some player else legal[0]?

/-- Default object or player to announce as a target (CR 601.2c). Damage spells
and divided-damage enters or attack triggers prefer the opponent; creature-damage abilities
and dies triggers prefer an opposing creature; destroy-flying prefers an opponent's flyer;
destroy-creature prefers an opposing creature;
destroy-colorless prefers an opposing colorless nonland; destroy-artifact-or-land prefers
an opposing artifact or land; counterspells prefer an opposing spell; Mirkwood Elk prefers an Elf
card in the controller's graveyard; Crude Bent Blade prefers an opposing player; Smite the Deathless prefers an opposing creature; Quarrel prefers a creature you control, then
an opposing creature; Rogue's Passage, pumps, the +1/+1-counter
mode, Equip, landfall, Galion's and Oliphaunt's attack triggers, and Auras prefer a creature the
caster controls. -/
def defaultTarget (g : Game) (p : PlayerId) (obj : GameObject) : Option Target :=
  let legal := g.legalProposedTargets p obj
  let already := (g.stackEntry? obj.id).map (·.targets) |>.getD #[]
  let fresh := legal.filter (fun t => !already.contains t)
  let pool := if fresh.isEmpty then legal else fresh
  match g.preferredTarget p (g.targetPreferenceOf obj) pool with
  | some t => if legal.contains t then some t else pool[0]?
  | none => pool[0]?

/-- Default mode index for a modal activated ability (CR 601.2b). Prefers
dealing damage to an opposing creature, then destroying a colorless nonland. -/
def defaultAbilityMode (g : Game) (p : PlayerId) (modes : Array Effect)
    (sourceId : Option ObjectId := none) : Option Nat :=
  let choosable : Array (Nat × Effect) :=
    Id.run do
      let mut acc : Array (Nat × Effect) := #[]
      for i in [0:modes.size] do
        let e := modes[i]!
        if g.modeIsChoosable p e sourceId then
          acc := acc.push (i, e)
      return acc
  let findKind (pred : Effect → Bool) : Option Nat :=
    (choosable.find? (fun (_, e) => pred e)).map (·.1)
  let damageIdx :=
    findKind (fun e => e.abilityKind == .creatureDamage)
  let destroyIdx :=
    findKind (fun e => e.abilityKind == .destroyColorless)
  let oppHasCreature :=
    (g.livingOpponents p).any (fun pl => (g.permanentsOf pl.id).any (g.isCreature ·))
  let hasColorless := g.battlefield.any (g.isColorlessNonland ·)
  if oppHasCreature then
    damageIdx <|> destroyIdx <|> choosable[0]?.map (·.1)
  else if hasColorless then
    destroyIdx <|> damageIdx <|> choosable[0]?.map (·.1)
  else
    choosable[0]?.map (·.1)

def targetLogName (g : Game) : Target → String
  | .player pid => (g.player pid).name
  | .permanent oid | .card oid =>
    match g.findObject? oid with
    | some o => g.name o
    | none => toString oid

/-- Whether `candidate` is a legal complete target array for stack entry `e` /
`obj` with targeting shape `spec` (CR 115.3 / 115.7a,d / 707.10c): preserves
target count, satisfies each non-skipped slot's `slotAtPos`, enforces CR 115.3
distinctness within shared `"target"` groups (`distinctPosGroups` or single-slot
multi-target arrays), and checks all `GroupTargetConstraint`s. -/
def validTargetArrayForEntry (g : Game) (e : StackEntry) (obj : GameObject)
    (spec : TargetSpec) (candidate : Array Target)
    (allowUnchangedIllegal : Bool := false) : Bool :=
  if candidate.size != e.targets.size then false
  else
    let selfSource := obj.sourceId.orElse (fun _ => if obj.zone == .stack then some obj.id else none)
    let selfStackId := if obj.zone == .stack then some obj.id else none
    let totalPos := candidate.size + e.skippedOptionalSlots.size
    let posIndices : Array Nat :=
      if e.skippedOptionalSlots.isEmpty then (List.range candidate.size).toArray
      else ((List.range totalPos).filter (fun s => !e.skippedOptionalSlots.contains s)).toArray
    let slotsOk :=
      posIndices.size == candidate.size &&
        (List.range candidate.size).all fun idx =>
          let pos := posIndices[idx]!
          (allowUnchangedIllegal && candidate[idx]! == e.targets[idx]!) ||
            (g.legalTargetsForSlot e.controller (spec.slotAtPos pos) selfSource selfStackId).contains candidate[idx]!
    let distinctOk :=
      if spec.isSingleSlot then
        candidate.toList.eraseDups.length == candidate.size
      else
        spec.distinctPosGroups.all fun grp =>
          let picked := (List.range candidate.size).filterMap fun idx =>
            if grp.contains posIndices[idx]! then some candidate[idx]! else none
          picked.eraseDups.length == picked.length
    let posTargetAt (arr : Array Target) (s : Nat) : Option Target :=
      if spec.isSingleSlot then arr[s]?
      else (posIndices.findIdx? (· == s)).bind (fun idx => arr[idx]?)
    let relationOk :=
      (allowUnchangedIllegal && candidate == e.targets) ||
        spec.constraintPosGroups.all fun (gc, grp) =>
          (allowUnchangedIllegal &&
            grp.all fun s => posTargetAt candidate s == posTargetAt e.targets s) ||
            let picked : Array Target :=
              if spec.isSingleSlot then candidate
              else ((List.range candidate.size).filterMap fun idx =>
                if grp.contains posIndices[idx]! then some candidate[idx]! else none).toArray
            g.satisfiesGroupConstraint e.controller selfSource gc picked
    slotsOk && distinctOk && relationOk

end Game
end Mtg.Engine
