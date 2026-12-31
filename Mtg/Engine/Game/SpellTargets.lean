import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Targeting
import Mtg.Engine.Game.TriggerMatch.Tasks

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
  match g.effectiveEnchantRestriction? obj with
  | some slot => { slots := #[slot] }
  | none => .creature

/-- Legal targets for an Aura object using Layer-6/Layer-3 `g.staticAbilities` (CR 303.4). -/
def legalAuraTargetsOf (g : Game) (caster : PlayerId) (obj : GameObject) : Array Target :=
  g.legalTargetsForSpec caster (g.auraTargetSpecOf obj) (some obj.id)

/-- Target specification for a spell cast for its mutate cost (CR 702.140a):
`"target non-Human creature with the same owner as this spell"`. -/
def mutateTargetSpec (owner : PlayerId) : TargetSpec :=
  { slots := #[{
      domain := .object .battlefield (.all #[
        .hasType .creature,
        .not (.hasSubtype (.literal .human)),
        .ownedBy { relation := .anyPlayer, pred := .isSeat owner.idx }
      ])
      count := .exact 1
    }] }

/-- Legal targets for casting `obj` for its mutate cost (CR 702.140a). -/
def legalMutateTargetsOf (g : Game) (caster : PlayerId) (obj : GameObject) : Array Target :=
  g.legalTargetsForSpec caster (mutateTargetSpec obj.owner) (some obj.id)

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

/-- Shift all target-slot indices inside `instr` by `delta`, preserving nested
granted, reflexive, delayed, or modal `Effect`s that declare their own target slots. -/
def shiftInstrTargetSlots (delta : Nat) (instr : Instruction) : Instruction :=
  if delta == 0 then instr
  else
    let exprTr : ExprTransform := {
      onObjectRef := fun | .target s => .target (s + delta) | r => r
      onPlayerExpr := fun | .target s => .target (s + delta) | p => p
      onObjectExpr := fun | .target s => .target (s + delta) | o => o
    }
    let baseTr : AstTransform := { expr := exprTr }
    let tr : AstTransform := {
      expr := exprTr
      onRecipientExpr := fun | .targetSlot s => .targetSlot (s + delta) | r => r
      onEffect? := fun eff =>
        if eff.hasOwnTargets then some eff else none
      onActivatedAbility? := fun ab =>
        if ab.effect.hasOwnTargets then
          some { ab with
            cost := baseTr.mapCostSpec ab.cost
            condition? := ab.condition?.map exprTr.mapCondition
            tag? := ab.tag?.map baseTr.mapActivationMechanicTag }
        else none
      onInstr? := fun
        | .queueReflexiveTrigger ab =>
          if ab.effect.hasOwnTargets then
            let slots' := ab.effect.targets.slots.map fun sl =>
              { sl with xBound? := sl.xBound?.map exprTr.mapValueExpr }
            some (.queueReflexiveTrigger { ab with
              pattern := baseTr.mapTriggerPattern ab.pattern
              interveningIf? := ab.interveningIf?.map exprTr.mapCondition
              effect := { ab.effect with targets := { ab.effect.targets with slots := slots' } } })
          else none
        | _ => none
    }
    tr.mapInstruction instr

/-- Combine the chosen modes of a modal triggered ability into one effect,
preserving the targeting shapes and target-slot alignment of every targeted mode
in printed order (CR 700.2). -/
def combineTriggerModes (modes : Array Effect) (chosen : Array Nat)
    (distinctTargets : Bool := false) : Option Effect :=
  let picked := (chosen.qsort (· < ·)).filterMap (modes[·]?)
  match picked.toList with
  | [] => none
  | [e] => some e
  | es =>
    let targeted := picked.filter (·.requiresTarget)
    let targets0 : TargetSpec :=
      match targeted.toList with
      | [] => .none
      | [t0] => modeTargetSpec t0
      | t0 :: tRest =>
        tRest.foldl (fun s m => s.append (modeTargetSpec m)) (modeTargetSpec t0)
    let targets : TargetSpec :=
      if distinctTargets && targets0.slots.size > 1 then
        { targets0 with
          crossSlotConstraints := targets0.crossSlotConstraints.push
            { slots := (List.range targets0.slots.size).toArray, relation := .distinct } }
      else targets0
    let (shiftedBodies, _) := es.foldl (fun (acc, slotOff) m =>
      let body' := shiftInstrTargetSlots slotOff m.body
      let nextOff := if m.requiresTarget then slotOff + (modeTargetSpec m).slots.size else slotOff
      (acc.push body', nextOff)) (#[], 0)
    some {
      targets
      body := .seq shiftedBodies }

/-- Apply kicked, gift-promised, or bargained target-domain / target-count overrides to `e`
(CR 702.33g / 702.166 / 702.174m / 601.2c). -/
def applyCastContextTargetMods (e : Effect) (kicked giftPromised : Bool) (bargained : Bool := false) : Effect :=
  if !kicked && !giftPromised && !bargained then e
  else
    let predActive (c : Condition) : Bool :=
      match c with
      | .castPred (.wasKicked .this) => kicked
      | .castPred (.giftPromised .this) => giftPromised
      | .castPred (.wasBargained .this) => bargained
      | _ => false
    { e with
      targets := { e.targets with
        slots := e.targets.slots.map fun sl =>
          let sl1 :=
            match sl.altDomainIf? with
            | some (cond, altDom) =>
              if predActive cond then
                let altCount : CountRange :=
                  if cond == Condition.castPred (.wasKicked .this) && altDom == sl.domain then .anyNumber
                  else sl.count
                { sl with domain := altDom, count := altCount, altDomainIf? := none }
              else sl
            | none => sl
          let sl2 :=
            match sl1.altCountIf? with
            | some (cond, altCnt) =>
              if predActive cond then { sl1 with count := altCnt, altCountIf? := none }
              else sl1
            | none => sl1
          match sl2.onlyIf? with
          | some cond =>
            if predActive cond then { sl2 with onlyIf? := none }
            else sl2
          | none => sl2 } }

/-- The targets a kicked spell announces instead (CR 702.33g / 601.2c). -/
def kickedSpellEffect (e : Effect) : Effect :=
  applyCastContextTargetMods e true false

/-- Modes of `spell` after Layer 1 copy, Layer 3 text-changing effects, and
`eachOpponent` target expansion (CR 612 / 613.1c / 700.2). -/
def evalSpellModes (g : Game) (p : PlayerId) (spell : GameObject) : Array Effect :=
  let bc := g.baseCard spell
  let tcs := g.evalLayer3 spell
  let stackId := if spell.zone == .stack then some spell.id else none
  let srcId := spell.sourceId.orElse (fun _ => some spell.id)
  bc.modes.map fun e =>
    let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
    g.expandEachOpponentEffect p m stackId (sourceId := srcId)

/-- Spell effect of `o` after a modal choice, if one has been announced (CR 700.2),
after Layer 1 copy and Layer 3 text-changing effects (CR 612 / 613.1c).
With `extra` modes, the combined effect of all of them. -/
def spellEffectOf (g : Game) (o : GameObject) (chosenMode : Option Nat)
    (extra : Array Nat := #[]) (kicked : Bool := false) (giftPromised : Bool := false)
    (bargained : Bool := false) : Option Effect :=
  let bc := g.baseCard o
  let tcs := g.evalLayer3 o
  let caster :=
    ((g.stackEntry? o.id).map (·.controller)).orElse (fun _ => g.controllerOf o)
      |>.getD o.owner
  let stackId := if o.zone == .stack then some o.id else none
  let chosenX? :=
    if o.zone == .stack then o.chosenX.orElse (fun _ => g.chosenXOf? o.id) else none
  let evalEff (e : Effect) : Effect :=
    let e' := applyCastContextTargetMods e kicked giftPromised bargained
    let e'' := if tcs.isEmpty then e' else TextChange.applyEffect tcs e'
    let e3 := g.expandEachOpponentEffect caster e'' stackId (sourceId := o.sourceId.orElse (fun _ => some o.id))
    match chosenX? with
    | some x => { e3 with targets := e3.targets.resolveChosenXBounds x }
    | none => e3
  if bc.isModal then
    let modes := bc.modes
    match chosenMode with
    | some i =>
      if extra.isEmpty then modes[i]?.map evalEff
      else
        let comb := combinedModesEffect ((((#[i] ++ extra).qsort (· < ·)).filterMap (modes[·]?)).map evalEff)
        if bc.modalSpec?.any (·.distinctTargetsAcrossModes) then
          comb.map fun e =>
            if e.targets.slots.size > 1 then
              { e with targets := { e.targets with
                  crossSlotConstraints := e.targets.crossSlotConstraints.push
                    { slots := (List.range e.targets.slots.size).toArray, relation := .distinct } } }
            else e
        else comb
    | none => none
  else
    bc.spellEffect.map evalEff

/-- Spell effect of `o` using the mode announced on the stack, if any (CR 700.2),
after Layer 1 copy and Layer 3 text-changing effects (CR 612 / 613.1c). -/
def currentSpellEffect (g : Game) (o : GameObject) : Option Effect :=
  let kicked := g.wasKicked o.id
  let giftProm := (g.giftPromisedTo? o.id).isSome ||
    g.proposedSpell.any (fun p => p.spellId == o.id && p.giftTo.isSome)
  let bargained := g.wasBargained o.id ||
    g.proposedSpell.any (fun p => p.spellId == o.id && p.bargained)
  match g.stack.find? (fun e => e.objectId == o.id) with
  | some e => g.spellEffectOf o e.chosenMode e.extraModes (kicked := kicked) (giftPromised := giftProm) (bargained := bargained)
  | none => g.spellEffectOf o none (kicked := kicked) (giftPromised := giftProm) (bargained := bargained)

/-- Legal targets for card face `c`, using `chosenMode` when a modal mode has
been announced (CR 115.1, 303.4, 601.2c). `none` on a modal card unions every
mode's targets (used when beginning to cast). -/
def legalTargetsForFace (g : Game) (p : PlayerId) (c : CardDef)
    (chosenMode : Option Nat := none) (tcs : Array TextChange := #[])
    (sourceId : Option ObjectId := none) : Array Target :=
  let evalEff (e : Effect) : Effect :=
    g.expandEachOpponentEffect p (if tcs.isEmpty then e else TextChange.applyEffect tcs e)
      (sourceId := sourceId)
  let modes := c.modes
  if c.isModal && chosenMode.isNone then
    modes.foldl (fun acc e => acc ++ g.legalTargets p (evalEff e) sourceId) #[]
  else
    let effect :=
      if c.isModal then chosenMode.bind (fun i => modes[i]?)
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
    if c.isModal then false
    else
      let k := kickedSpellEffect e
      let k' := g.expandEachOpponentEffect p (if tcs.isEmpty then k else TextChange.applyEffect tcs k)
        (sourceId := sourceId)
      !k'.requiresTarget || k'.targets.allowsZero ||
        g.effectHasEnoughTargets p k' sourceId
  | _, _ => false

/-- True when `c` has Gift and promising the gift gives a legal target set
(e.g. *Into the Flood Maw*, *Long River's Pull*; CR 702.174m / 601.2b–c). -/
def giftFaceHasLegalTarget (g : Game) (p : PlayerId) (c : CardDef)
    (tcs : Array TextChange := #[]) (sourceId : Option ObjectId := none) : Bool :=
  if !c.hasGift || c.isModal || (g.livingOpponents p).isEmpty then false
  else
    match c.spellEffect with
    | some e =>
      let ge := applyCastContextTargetMods e false true
      if ge == e then false
      else
        let ge' := g.expandEachOpponentEffect p (if tcs.isEmpty then ge else TextChange.applyEffect tcs ge)
          (sourceId := sourceId)
        !ge'.requiresTarget || ge'.targets.allowsZero ||
          g.effectHasEnoughTargets p ge' sourceId
    | none => false

/-- True when `c` has Bargain and bargaining gives a legal target set
(CR 702.166 / 601.2b–c, e.g. *Brave the Wilds* WOE ruling 140). -/
def bargainFaceHasLegalTarget (g : Game) (p : PlayerId) (c : CardDef)
    (tcs : Array TextChange := #[]) (sourceId : Option ObjectId := none) : Bool :=
  if !c.hasBargain || c.isModal then false
  else
    let hasCand := (g.permanentsOf p).any fun perm =>
      sourceId.all (perm.id != ·) && !g.cantSacrificeObject p perm &&
        (g.isArtifact perm || g.isEnchantment perm || perm.printed.isToken)
    if !hasCand then false
    else
      match c.spellEffect with
      | some e =>
        let be := applyCastContextTargetMods e false false true
        if be == e then false
        else
          let be' := g.expandEachOpponentEffect p (if tcs.isEmpty then be else TextChange.applyEffect tcs be)
            (sourceId := sourceId)
          !be'.requiresTarget || be'.targets.allowsZero ||
            g.effectHasEnoughTargets p be' sourceId
      | none => false

/-- Whether `e` currently has enough legal targets, or does not require one
(CR 601.2c / 602.2b / 115.3 / 115.5). -/
def modeIsChoosable (g : Game) (p : PlayerId) (e : Effect)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (allowFreeX : Bool := true) : Bool :=
  let e := g.expandEachOpponentEffect p e stackSelfId (sourceId := sourceId)
  !e.requiresTarget || e.targets.maxTargetCount == 0 ||
    match e.targets.dividedDamage? with
    | some (0, _) => true
    | some (_, _) => g.effectHasEnoughTargets p e sourceId stackSelfId (allowFreeX := allowFreeX)
    | none => e.targets.allowsZero || g.effectHasEnoughTargets p e sourceId stackSelfId (allowFreeX := allowFreeX)

/-- Legal mode indices for a modal spell (CR 700.2a). Untargeted modes stay
choosable even when another mode has no legal target. -/
def legalModes (g : Game) (p : PlayerId) (o : GameObject) : Array Nat :=
  let bc := g.baseCard o
  if !bc.isModal then #[]
  else
    let modes := g.evalSpellModes p o
    Id.run do
      let mut acc : Array Nat := #[]
      for i in [0:modes.size] do
        if let some m := modes[i]? then
          if g.modeIsChoosable p m (some o.id) then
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
  let chosen := g.chosenModesOf spell
  let ms? := (g.baseCard spell).modalSpec?
  let allowRepeat := ms?.any (·.allowRepeat)
  let pawBudgetOk (i : Nat) : Bool :=
    match ms?.bind (·.pawprintBudget?) with
    | none => true
    | some budget =>
      let costOf (idx : Nat) : Nat := (ms?.bind (·.modePawprints[idx]?)).getD 1
      let spent := chosen.foldl (fun acc m => acc + costOf m) 0
      spent + costOf i <= budget
  let legal :=
    (if allowRepeat then g.legalModes p spell
     else (g.legalModes p spell).filter (!chosen.contains ·)).filter pawBudgetOk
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

/-- Materialize dynamic `xBound?` and `chosenX` target counts on `spec` for stack
object `obj` (CR 107.3a / 601.2b–c / 603.3d). -/
def resolveObjTargetSpec (g : Game) (obj : GameObject) (spec : TargetSpec) : TargetSpec :=
  let ctrl :=
    ((g.stackEntry? obj.id).map (·.controller)).orElse (fun _ => g.controllerOf obj)
      |>.getD obj.owner
  let stackId := if obj.zone == .stack then some obj.id else none
  let srcId := obj.sourceId.orElse (fun _ => some obj.id)
  let spec1 :=
    if spec.slots.any (fun s => s.forEach?.isSome || s.xBound?.isSome) then
      g.expandForEachSpec ctrl spec (stackObjId := stackId) (sourceId := srcId)
    else spec
  let spec1 := g.pruneInactiveOnlyIfSpec ctrl spec1 srcId stackId
  let chosenX? :=
    (obj.chosenX.orElse (fun _ => g.chosenXOf? obj.id)).orElse (fun _ =>
      obj.sourceId.bind (fun sid => (g.monstrosityXOf? sid).orElse (fun _ => g.chosenXOf? sid)))
  let spec2 :=
    match chosenX? with
    | some x => spec1.resolveChosenXBounds x
    | none => spec1
  -- Materialize dynamic `division?` expressions (e.g. Captain America's unattach-Equipment MV,
  -- CR 701.37c Polukranos `"deals X damage divided as you choose"`).
  let materializeDiv (sl : TargetSlot) : TargetSlot :=
    match sl.division? with
    | some (kind, expr) =>
      match expr with
      | .const _ => sl
      | _ =>
        let env : EvalEnv := { controller := ctrl, sourceId := srcId, chosenX := chosenX?.getD 0 }
        let direct := EvalExpr.evalValue g env expr
        let allowZeroDiv :=
          (expr == .chosenX && chosenX?.isSome) ||
          expr == .castTimeGreatestPower ||
          (match expr with
           | .ifCastPred _ .chosenX _ => chosenX?.isSome
           | _ => false)
        if direct > 0 || (direct == 0 && allowZeroDiv) then
          { sl with division? := some (kind, .const direct) }
        else if expr == .objectStat .manaValue .costPaidObjects then
          match g.proposedSpell with
          | some prop =>
            if prop.spellId == obj.id then
              -- CR 601.2b / 601.2d: Use the exact mana value of the Equipment announced
              -- for the unattach cost rather than taking a maximum over all attached Equipment.
              match prop.announcedUnattachId.bind g.findObject? with
              | some eq =>
                { sl with division? := some (kind, .const (Int.ofNat (g.objectManaValue eq))) }
              | none =>
                let unattachPred? : Option ObjectPred :=
                  prop.activation.bind fun ab =>
                    ab.cost.items.findSome? fun
                      | .unattach _ pred .self => some pred
                      | _ => none
                match unattachPred?, srcId with
                | some pred, some sid =>
                  let cands := (g.permanentsOf ctrl).filter fun eq =>
                    eq.attachedTo == some sid && EvalExpr.evalObjectPred g env (.live eq) pred
                  match cands with
                  | #[onlyEq] =>
                    { sl with division? := some (kind, .const (Int.ofNat (g.objectManaValue onlyEq))) }
                  | _ => { sl with division? := some (kind, .const 0) }
                | _, _ => sl
            else sl
          | none => sl
        else sl
    | none => sl
  if spec2.slots.any (fun sl => match sl.division? with | some (_, .const _) | none => false | _ => true) then
    { spec2 with slots := spec2.slots.map materializeDiv }
  else spec2

/-- Targeting specification of the object currently being announced (CR 601.2c). -/
def targetSpecOf (g : Game) (obj : GameObject) : TargetSpec :=
  let fromObj : TargetSpec :=
    match obj.abilityEffect with
    | some e => e.targets
    | none =>
      match obj.triggeredAbility with
      | some ab => ab.targetSpec
      | none =>
        let baseSpec :=
          match g.currentSpellEffect obj with
          | some e => e.targets
          | none =>
            if GameEvent.castWithMutate g.events obj.id ||
                g.proposedSpell.any (fun pr => pr.spellId == obj.id && pr.chosenAltCast == some .mutate) then
              mutateTargetSpec obj.owner
            else if g.isAura obj then g.auraTargetSpecOf obj
            else .none
        if obj.splicedEffects.isEmpty then baseSpec
        else
          obj.splicedEffects.foldl (fun acc se =>
            { slots := acc.slots ++ se.targets.slots
              crossSlotConstraints := acc.crossSlotConstraints ++ se.targets.crossSlotConstraints }) baseSpec
  let raw :=
    match g.proposedSpell with
    | some prop =>
      if prop.spellId == obj.id then
        prop.targetSpecOverride.getD fromObj
      else fromObj
    | none => fromObj
  resolveObjTargetSpec g obj raw

/-- True while announcing a “divided/distributed as you choose” spell or ability
(damage or counters, CR 601.2d). -/
def announcingDividedDamage (g : Game) : Bool :=
  match g.objectAwaitingTargets with
  | some o => (g.targetSpecOf o).dividedDamage?.isSome
  | none => false

/-- Targeting preference of the object currently being announced for the
demonstration agent (computed purely from `(TargetSpec, Instruction)`). -/
def targetPreferenceOf (g : Game) (obj : GameObject) : TargetPreference :=
  let fromObj : TargetPreference :=
    match obj.abilityEffect with
    | some e => e.targetPreference
    | none =>
      match obj.triggeredAbility with
      | some ab => ab.effect.targetPreference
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

/-- Living players matching target-slot chooser filter `pf` relative to `controller` (CR 601.2c,
e.g. Diaochan, Artful Beauty). -/
def targetChooserCandidates (g : Game) (obj : GameObject) (controller : PlayerId)
    (pf : PlayerFilter) : Array PlayerId :=
  let trigPs : Array (TriggerPlayerRole × PlayerId) :=
    (obj.triggerCausePlayers.map fun q => (.actor, q)) ++
    (obj.triggerCausePlayers.map fun q => (.damagedPlayer, q))
  let env : EvalEnv :=
    { controller, sourceId := obj.sourceId.orElse (fun _ => some obj.id), triggerPlayers := trigPs }
  let cands := (EvalExpr.evalPlayerFilter g env pf).filter g.stillInGame
  if cands.isEmpty && pf == ({ relation := .anyPlayer, pred := .matchesExpr (.triggerPlayer .damagedPlayer) } : PlayerFilter) then
    -- OTC ruling 10930 (Bladegriff Prototype): if the damaged opponent left the game before
    -- the trigger is put on the stack, another opponent chooses the target.
    (g.livingOpponents controller).map (·.id)
  else cands

/-- Next `Pending` prompt and log message for choosing the current target slot of `obj`
controlled by `controller` (CR 601.2c). Honors `TargetSlot.chooser?` (prompting that player
directly when unique, or prompting `controller` to pick among multiple candidates first). -/
def nextTargetPromptFor (g : Game) (obj : GameObject) (controller : PlayerId)
    (what : String := "a target") : Pending × String :=
  let spec := g.targetSpecOf obj
  let curPos := g.currentTargetSlot obj
  let slot := spec.slotAtPos curPos
  match slot.chooser? with
  | none =>
    (.chooseTargets controller, s!"{g.playerName controller} must choose {what} (CR 601.2c)")
  | some pf =>
    let cands := g.targetChooserCandidates obj controller pf
    match g.proposedSpell.bind (·.chosenTargetChooser?) with
    | some q =>
      if cands.contains q then
        (.chooseTargets q, s!"{g.playerName q} must choose {what} (CR 601.2c)")
      else if h1 : cands.size = 1 then
        let onlyP := cands[0]'(by omega)
        (.chooseTargets onlyP, s!"{g.playerName onlyP} must choose {what} (CR 601.2c)")
      else if cands.size > 1 then
        (.resolutionChoice controller (.chooseOption (.targetChooser cands)),
          s!"{g.playerName controller} must choose a player to choose {what} (CR 601.2c)")
      else
        (.chooseTargets controller, s!"{g.playerName controller} must choose {what} (CR 601.2c)")
    | none =>
      if h1 : cands.size = 1 then
        let onlyP := cands[0]'(by omega)
        (.chooseTargets onlyP, s!"{g.playerName onlyP} must choose {what} (CR 601.2c)")
      else if cands.size > 1 then
        (.resolutionChoice controller (.chooseOption (.targetChooser cands)),
          s!"{g.playerName controller} must choose a player to choose {what} (CR 601.2c)")
      else
        (.chooseTargets controller, s!"{g.playerName controller} must choose {what} (CR 601.2c)")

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
                if let some a := already[idx]? then
                  out := out.push a
        return out
  let priorSlots : Array (Array Target) := Id.run do
    let mut out : Array (Array Target) := Array.replicate spec.slots.size #[]
    for idx in [0:already.size] do
      let si := spec.slotIndexOfPos (priorPos[idx]?.getD idx)
      if h : si < out.size then
        if let some a := already[idx]? then
          out := out.set si ((out[si]'h).push a) h
    return out
  let legal := (g.legalTargetsForSlot p slot selfSource selfStackId priorSlots).filter (fun t => !forbidden.contains t)
  -- CR 601.3d (Flash Photography): if this proposed spell is being cast at instant speed
  -- solely via a target-conditional self-flash ability (`if it targets a permanent you control`),
  -- restrict target slot 0 to targets that satisfy that flash condition.
  let legal :=
    if curPos != 0 then legal
    else
      match g.proposedSpell with
      | some prop =>
        if prop.kind == .spell && prop.spellId == o.id &&
            !(prop.resolutionCast && prop.resolutionIgnoreTiming) &&
            !prop.origPerm.any (fun pm => pm.ignoreTiming || pm.asFlash) then
          let targetFlashPred? : Option ObjectPred :=
            (g.staticAbilities o).findSome? fun ab =>
              match ab with
              | .ruleModifying (some (.exists (.filter (.target 0) tgtPred)))
                  (.play (.castAsThoughFlash _ _ true _ _ _ _)) => some tgtPred
              | _ => none
          match targetFlashPred? with
          | none => legal
          | some tgtPred =>
            let bc := g.baseCard o
            let sorceryNow :=
              !g.over && !(g.stack.any (·.objectId != o.id)) &&
                g.step.isMainPhase && g.activePlayer == p
            let hasOtherFlash :=
              bc.types.contains .instant || KeywordAbility.hasFlash (g.currentKeywords o)
            if sorceryNow || hasOtherFlash then legal
            else
              let selfEnv : EvalEnv := { controller := p, sourceId := some o.id }
              legal.filter fun
                | .permanent tid => (g.findObject? tid).any (fun tObj => EvalExpr.evalObjectPred g selfEnv (.live tObj) tgtPred)
                | _ => false
        else legal
      | none => legal
  let priorChosen : Array (Nat × Target) :=
    already.mapIdx (fun idx a => (priorPos[idx]?.getD idx, a))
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
          if h : si < cache.size then
            if (cache[si]'h).isNone then
              cache := cache.set si (some (g.legalTargetsForSlot p (spec.slotAtPos s) selfSource selfStackId priorSlots)) h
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
  let spec := g.targetSpecOf obj
  if !spec.isEmpty then
    (spec.minTargetCount, spec.maxTargetCount)
  else
    match g.currentSpellEffect obj, obj.abilityEffect, obj.triggeredAbility with
    | some e, _, _ => (e.targets.minTargetCount, e.targets.maxTargetCount)
    | none, some e, _ => (e.targets.minTargetCount, e.targets.maxTargetCount)
    | none, none, some ab => (ab.targetSpec.minTargetCount, ab.targetSpec.maxTargetCount)
    | none, none, none => (1, 1)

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
  let hasOwnX :=
    ab.cost.mana.containsX || ab.cost.removeAnyNumberPlusOne || ab.cost.removeOneOrMorePlusOne ||
      ab.cost.removeOneOrMoreFilterPlusOne?.isSome ||
      ab.cost.loyaltySymbols.any (fun | .plusX | .minusX => true | _ => false) ||
      ab.cost.items.any (fun
        | .tapObjects (.count .chosenX) _ | .tapObjects (.countDistinctNames .chosenX) _
        | .untapObjects (.count .chosenX) _ | .untapObjects (.countDistinctNames .chosenX) _
        | .sacrifice (.count .chosenX) _ | .sacrifice (.countDistinctNames .chosenX) _
        | .exile (.count .chosenX) _ _ _ | .exile (.countDistinctNames .chosenX) _ _ _
        | .discard (.count .chosenX) _ | .discard (.countDistinctNames .chosenX) _
        | .putIntoGraveyard (.count .chosenX) _ _ | .putIntoGraveyard (.countDistinctNames .chosenX) _ _
        | .removeCounters (.count .chosenX) _ _ _ _ | .removeCounters (.countDistinctNames .chosenX) _ _ _ _ => true
        | .exile (.totalManaValueExact v _) _ _ _ => v.usesChosenX
        | _ => false)
  let resolveModeMonX (m : Effect) : Effect :=
    if hasOwnX then m
    else
      match sourceId.bind g.monstrosityXOf? with
      | none => m
      | some mx =>
        let spec1 := m.targets.resolveChosenXBounds mx
        let env : EvalEnv := { controller := p, sourceId := sourceId, chosenX := mx }
        let slots2 := spec1.slots.map fun sl =>
          match sl.division? with
          | some (_, .const _) | none => sl
          | some (kind, expr) =>
            let v := max 0 (EvalExpr.evalValue g env expr)
            { sl with division? := some (kind, .const v) }
        { m with targets := { spec1 with slots := slots2 } }
  if ab.isEquipWorthy && ab.effect.targetSpec == .creatureYouControl then
    !(g.legalTargetsForSpec p .worthyCreatureYouControl sourceId).isEmpty
  else
    match ab.equipSubtype? with
    | some t =>
      if ab.effect.targetSpec == .creatureYouControl then
        !(g.legalTargetsForSpec p (.creatureYouControlSubtype t) sourceId).isEmpty
      else
        ab.allModes.any (fun m => g.modeIsChoosable p (resolveModeMonX m) sourceId (allowFreeX := hasOwnX))
    | none => ab.allModes.any (fun m => g.modeIsChoosable p (resolveModeMonX m) sourceId (allowFreeX := hasOwnX))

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
        if let some e := modes[i]? then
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
  | .player pid => g.playerName pid
  | .permanent oid | .card oid =>
    match g.findObject? oid with
    | some o => g.name o
    | none => toString oid

/-- Reconstruct the active flat target positions corresponding to `targets` under
`spec` and `skipped` (CR 601.2c / 608.2b). On live announcements (`!skipped.isEmpty`
or `targets.size ≥ spec.totalPositions`), filters `0 .. spec.totalPositions` by
`!skipped.contains ·` (preserving variable-count slots such as Thorin's `#[0, 100]`
/ `#[100]` and Common Goal's `#[0, 2]`). On compact synthetic direct calls with
`skipped = #[]` and `targets.size < spec.totalPositions`, assigns slots sequentially
while reserving `minCount` positions for later slots. -/
def activeTargetPosIndices (spec : TargetSpec) (targets : Array Target)
    (skipped : Array Nat := #[]) : Array Nat :=
  if spec.slots.isEmpty then #[]
  else if !spec.isMultiSlot then
    (List.range targets.size).toArray
  else if !skipped.isEmpty || targets.size >= spec.totalPositions then
    let filtered := (List.range spec.totalPositions).toArray.filter (fun s => !skipped.contains s)
    if filtered.size == targets.size then filtered
    else
      let totalPos := targets.size + skipped.size
      ((List.range totalPos).filter (fun s => !skipped.contains s)).toArray
  else
    Id.run do
      let numSlots := spec.slots.size
      let mut suffixMin : Array Nat := Array.replicate (numSlots + 1) 0
      for k in [0:numSlots] do
        let i := numSlots - 1 - k
        if h1 : i < spec.slots.size then
          if h2 : i + 1 < suffixMin.size then
            suffixMin := suffixMin.set i ((suffixMin[i + 1]'h2) + (spec.slots[i]'h1).minCount) (by omega)
      let mut out : Array Nat := #[]
      let mut rem := targets.size
      let mut cursor : Nat := 0
      for i in [0:numSlots] do
        if let some s := spec.slots[i]? then
          let w := s.width
          let reserve := suffixMin[i + 1]?.getD 0
          let avail := rem - min rem reserve
          let take :=
            if i + 1 == numSlots then min w rem
            else min w avail
          for off in [0:take] do
            out := out.push (cursor + off)
          rem := rem - take
          cursor := cursor + w
      return out

/-- Bucket `targets` into `spec.slots` indices using `posIndices` so cross-slot
filters such as `controlledBy (.opponent, .matchesExpr (.target 0))` see prior
slots during validation and retargeting. -/
def targetSlotsForPosIndices (spec : TargetSpec) (posIndices : Array Nat)
    (targets : Array Target) : Array (Array Target) := Id.run do
  let mut out : Array (Array Target) := Array.replicate spec.slots.size #[]
  for idx in [0:Nat.min targets.size posIndices.size] do
    if let (some pos, some t) := (posIndices[idx]?, targets[idx]?) then
      let si := spec.slotIndexOfPos pos
      if h : si < out.size then
        out := out.set si ((out[si]'h).push t) h
  return out

/-- CR 608.2b / 115.1c: true when `targets` is non-empty, `spec` has targets,
and every announced target is illegal for its own non-skipped instance of
“target” (checking `sourceId` for CR 702.16b protection and “another” rules) or
every remaining target group fails its `GroupTargetConstraint`. -/
def targetsAllIllegalForSpec (g : Game) (controller : PlayerId)
    (spec : TargetSpec) (targets : Array Target)
    (skippedOptionalSlots : Array Nat := #[])
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none) : Bool :=
  if spec.isEmpty || targets.isEmpty then false
  else
    let posIndices := activeTargetPosIndices spec targets skippedOptionalSlots
    let announcedSlots := targetSlotsForPosIndices spec posIndices targets
    let survivingPairs : Array (Nat × Target) :=
      (targets.mapIdx fun i t => (i, t)).filterMap fun (i, t) =>
        let pos := posIndices[i]?.getD i
        let slot := spec.slotAtPos pos
        let legal := g.legalTargetsForSlot controller slot sourceId stackSelfId announcedSlots
        if legal.contains t then some (pos, t)
        else if skippedOptionalSlots.isEmpty && spec.isMultiSlot && slot.allowsZero &&
            (announcedSlots[spec.slotIndexOfPos pos + 1]?.getD #[]).isEmpty then
          let nextSi := spec.slotIndexOfPos pos + 1
          match spec.slots[nextSi]? with
          | some nextSlot =>
            let nextLegal := g.legalTargetsForSlot controller nextSlot sourceId stackSelfId announcedSlots
            if nextLegal.contains t then some ((spec.posRangeOfSlot nextSi).1, t)
            else none
          | none => none
        else none
    if survivingPairs.isEmpty then true
    else
      -- CR 608.2b: when a group constraint relates multiple targets (such as
      -- Run Away Together's distinct controllers or Unbury's shared creature type),
      -- check the group against all announced targets in that group using current
      -- information or LKI for any target that left its zone (ECL rulings 4356,
      -- 4357, 4394).
      let hasLiveOrLki : Target → Bool
        | .player _ => true
        | .permanent oid | .card oid =>
          (g.findObject? oid).isSome || (GameEvent.lastKnownBefore? g.events oid).isSome
      let allPairs : Array (Nat × Target) :=
        targets.mapIdx fun i t => (posIndices[i]?.getD i, t)
      let badConstraintPositions : Array Nat :=
        spec.constraintPosGroups.foldl (fun acc (gc, grp) =>
          let survInGrp :=
            if !spec.isMultiSlot then survivingPairs.map Prod.snd
            else survivingPairs.filterMap fun (s, t) => if grp.contains s then some t else none
          if survInGrp.isEmpty then acc
          else
            let checkSet :=
              match gc with
              | .sameToughness => survInGrp
              | _ =>
                let allInGrp :=
                  (if !spec.isMultiSlot then targets
                   else allPairs.filterMap fun (s, t) => if grp.contains s then some t else none).filter hasLiveOrLki
                if allInGrp.size >= survInGrp.size then allInGrp else survInGrp
            if g.satisfiesGroupConstraint controller sourceId gc checkSet (useLki := true) then acc
            else acc ++ grp) #[]
      if !spec.isMultiSlot then
        !badConstraintPositions.isEmpty
      else
        (survivingPairs.filter fun (s, _) => !badConstraintPositions.contains s).isEmpty

/-- Whether every target of resolving sequence `effect` is currently illegal (CR 608.2b). -/
def sequenceAllTargetsIllegal (g : Game) (controller : PlayerId) (effect : Effect)
    (targets : Array Target) (sourceId : Option ObjectId := none) : Bool :=
  let spec := effect.effectiveTargetSpec
  let stackSelf := g.resolvingAbility.orElse (fun _ => g.resolvingSpell)
  effect.requiresTarget &&
    !((effect.allowsZeroTargets || spec.allowsZero) && targets.isEmpty) &&
    (targets.isEmpty ||
      g.targetsAllIllegalForSpec controller spec targets
        (skippedOptionalSlots := g.resolvingSkippedSlots)
        (sourceId := sourceId) (stackSelfId := stackSelf))

/-- Whether `candidate` is a legal complete target array for stack entry `e` /
`obj` with targeting shape `spec` (CR 115.3 / 115.7a,d / 707.10c): preserves
target count, satisfies each non-skipped slot's `slotAtPos`, enforces CR 115.3
distinctness within shared `"target"` groups (`distinctPosGroups` or single-slot
multi-target arrays), and checks all `GroupTargetConstraint`s. -/
def validTargetArrayForEntry (g : Game) (e : StackEntry) (obj : GameObject)
    (spec : TargetSpec) (candidate : Array Target)
    (allowUnchangedIllegal : Bool := false) : Bool :=
  if hsz : candidate.size = e.targets.size then
    let selfSource := obj.sourceId.orElse (fun _ => if obj.zone == .stack then some obj.id else none)
    let selfStackId := if obj.zone == .stack then some obj.id else none
    let totalPos := candidate.size + e.skippedOptionalSlots.size
    let posIndices : Array Nat :=
      if e.skippedOptionalSlots.isEmpty then (List.range candidate.size).toArray
      else ((List.range totalPos).filter (fun s => !e.skippedOptionalSlots.contains s)).toArray
    let origSlots := targetSlotsForPosIndices spec posIndices e.targets
    let candidateSlots := targetSlotsForPosIndices spec posIndices candidate
    if hpos : posIndices.size = candidate.size then
      let effCtrl := (g.controllerOf obj).getD e.controller
      let slotsOk :=
        (List.finRange candidate.size).all fun idx =>
          let pos := posIndices[idx.val]'(by omega)
          let candT := candidate[idx.val]'idx.isLt
          let origT := e.targets[idx.val]'(by omega)
          let slot := spec.slotAtPos pos
          (allowUnchangedIllegal && candT == origT &&
            !slotDependencyChanged slot origSlots candidateSlots) ||
            (g.legalTargetsForSlot effCtrl slot selfSource selfStackId candidateSlots).contains candT
      let distinctOk :=
        if spec.isSingleSlot then
          candidate.toList.eraseDups.length == candidate.size
        else
          spec.distinctPosGroups.all fun grp =>
            let picked := (List.finRange candidate.size).filterMap fun idx =>
              if grp.contains (posIndices[idx.val]'(by omega)) then some (candidate[idx.val]'idx.isLt) else none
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
                else ((List.finRange candidate.size).filterMap fun idx =>
                  if grp.contains (posIndices[idx.val]'(by omega)) then some (candidate[idx.val]'idx.isLt) else none).toArray
              g.satisfiesGroupConstraint effCtrl selfSource gc picked
      slotsOk && distinctOk && relationOk
    else false
  else false

/-- Recover a `StackEntry` for `sid` either directly from `g.stack` or from LKI
`CastEvent.targeted` / `CastEvent.announced` history (walking `StackObjectEvent.copied`
ancestry) when the spell has already left the stack (CR 608.2h / 707.10). -/
def lastKnownStackEntryOf? (g : Game) (sid : ObjectId) (fallbackCtrl : PlayerId) :
    Option StackEntry :=
  match g.stackEntry? sid with
  | some e => some e
  | none =>
    if sid == noSourceSentinelId then none
    else Id.run do
      let mut curId := sid
      let mut targets? : Option (Array Target) := none
      let mut division : Array Nat := #[]
      let mut skipped : Array Nat := #[]
      let mut modes? : Option (Array Nat) := none
      for h : revIdx in [0:g.events.size] do
        have hrev : revIdx < g.events.size := h.upper
        let idx := g.events.size - 1 - revIdx
        match (g.events[idx]'(by omega)).change with
        | .rules (.cast (.targeted tid ts div sk)) =>
          if tid == curId && targets?.isNone then
            targets? := some ts
            division := div
            skipped := sk
        | .rules (.cast (.announced tid ms _ _)) =>
          if tid == curId && modes?.isNone && !ms.isEmpty then
            modes? := some ms
        | .rules (.stackObject (.copied original copy _)) =>
          if copy.id == some curId then
            curId := original
        | _ => pure ()
      match targets? with
      | none => return none
      | some ts =>
        let ms := modes?.getD #[]
        return some {
          objectId := sid
          controller := fallbackCtrl
          targets := ts
          dividedDamage := division
          targetsAnnounced := true
          chosenMode := ms[0]?
          extraModes := if ms.size > 1 then ms.extract 1 ms.size else #[]
          skippedOptionalSlots := skipped
        }

/-- Whether `cand` is a legal sole target for every active target slot of stack spell
`spellObj` / entry `e` when retargeting all of its announced targets onto `cand`
(CR 115.1 / 115.3 / 115.7 / 702.11 / 702.16; Exterminator Magmarch rulings 9864 & 9893).
Runs through `Game.targetSpecOf` and `Game.validTargetArrayForEntry` (which invokes
`Game.legalTargetsForSlot`, `Game.canBeTargetedBy`, `Game.protectedFrom`,
`Game.hasHexproofFrom`, and `Game.cantBeTargetedBySource` on every non-skipped slot,
plus distinctness and group target constraints). -/
def canRetargetSpellToPermanent (g : Game) (e : StackEntry) (spellObj : GameObject)
    (cand : GameObject) : Bool :=
  if !cand.isOnBattlefield || cand.status.phasedOut || e.targets.isEmpty then false
  else
    let gCheck : Game :=
      if (g.findObject? spellObj.id).any (·.zone == .stack) &&
          (g.stackEntry? spellObj.id).isSome then g
      else
        let stackObj : GameObject := { spellObj with zone := .stack }
        let objs' :=
          match g.objects.findIdx? (·.id == spellObj.id) with
          | some idx =>
            if h : idx < g.objects.size then g.objects.set idx stackObj h
            else g.objects.push stackObj
          | none => g.objects.push stackObj
        let g1 := g.withObjects objs'
        if (g1.stackEntry? spellObj.id).isSome then g1
        else { g1 with stack := g1.stack.push { e with objectId := spellObj.id } }
    let spellLive := (gCheck.findObject? spellObj.id).getD { spellObj with zone := .stack }
    let spec := gCheck.targetSpecOf spellLive
    let candTargets := Array.replicate e.targets.size (.permanent cand.id)
    gCheck.validTargetArrayForEntry { e with objectId := spellObj.id } spellLive spec candTargets
      (allowUnchangedIllegal := false)

/-- Real targeting legality evaluator for `ObjectPred.couldBeTargetedByTriggerSpell`
(Exterminator Magmarch rulings 9864 & 9893; CR 115.1 / 115.3 / 702.11 / 702.16). -/
def spellCouldTargetPerm (st : Game) (env : EvalEnv) (spellV : ObjectView)
    (cand : GameObject) (otherOpponentOnly : Bool) : Bool :=
  if !cand.isOnBattlefield || cand.status.phasedOut then false
  else
    let spellId? := spellV.id?
    let spellCtrl : PlayerId := (EvalExpr.viewController? st spellV).getD env.controller
    match spellId?.bind (fun sid => st.lastKnownStackEntryOf? sid spellCtrl) with
    | none => false
    | some e =>
      if e.targets.isEmpty then false
      else
        let origTgtCtrl? : Option PlayerId :=
          match e.targets[0]? with
          | some (Target.permanent tid) =>
            match st.findObject? tid with
            | some to =>
              if to.isOnBattlefield then st.controllerOf to
              else
                (st.events.findSomeRev? fun ev =>
                  match ev.change with
                  | .rules (.zone (.moved before _ .battlefield ..)) =>
                    if before.id == some tid then before.controller.orElse (fun _ => some before.owner) else none
                  | _ => none).orElse fun _ => st.controllerOf to
            | none =>
              st.events.findSomeRev? fun ev =>
                match ev.change with
                | .rules (.zone (.moved before _ .battlefield ..)) =>
                  if before.id == some tid then before.controller.orElse (fun _ => some before.owner) else none
                | _ => none
          | _ => none
        let oppOk : Bool :=
          if !otherOpponentOnly then true
          else
            match st.controllerOf cand with
            | some cp => st.isLivingOpponentOf env.controller cp && origTgtCtrl? != some cp
            | none => false
        if !oppOk then false
        else if otherOpponentOnly && e.targets.contains (.permanent cand.id) then false
        else
          let spellObj : GameObject :=
            match spellV with
            | .live so => so
            | .lki eo => Game.damageSourceObjectFromLki eo
          st.canRetargetSpellToPermanent { e with controller := spellCtrl } spellObj cand

end Game

namespace EvalExpr

/-- Full post-Layer-7 characteristic callbacks with real spell-targeting legality
(`Game.spellCouldTargetPerm`) wired for `.couldBeTargetedByTriggerSpell`. -/
def fullTargetingOps : CharacteristicOps :=
  { fullOps with spellCouldTargetPerm? := some Game.spellCouldTargetPerm }

end EvalExpr

end Mtg.Engine
