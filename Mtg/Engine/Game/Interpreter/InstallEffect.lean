import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Interpreter.Common
import Mtg.Engine.Game.ResolutionEffects
import Mtg.Engine.Game.ResolutionHelpers

/-!
# Interpreter Action Family 9: `installEffect`

Continuous modifications, control exchanges, rule modifications, delayed triggers,
and command-zone effect installation.
-/

namespace Mtg.Engine
namespace Game

/-! ### Action Family 9: `installEffect` -/

private def resolveFromStepTransform (env : EvalEnv) : AstTransform := {
  expr := {
    onSubtypeRef := fun
      | .fromStep sv =>
        match (env.stepOutcome? sv).bind (·.chosenSubtype?) with
        | some sub => .literal sub
        | none => .fromStep sv
      | sr => sr
    onColorRef := fun
      | .fromStep sv =>
        match (env.stepOutcome? sv).bind (·.chosenColor?) with
        | some col => .literal col
        | none => .fromStep sv
      | cr => cr
    onParityRef := fun
      | .fromStep sv =>
        match (env.stepOutcome? sv).bind (·.chosenParity?) with
        | some wantOdd => if wantOdd then .odd else .even
        | none => .fromStep sv
      | pr => pr
  }
}

def resolveFromStepPred (env : EvalEnv) (p : ObjectPred) : ObjectPred :=
  (resolveFromStepTransform env).expr.mapObjectPred p

def resolveFromStepProtectionQuality (env : EvalEnv) (q : ProtectionQuality) : ProtectionQuality :=
  match q with
  | .colorOrColorlessFromStep sv =>
    match (env.stepOutcome? sv).bind (·.chosenColor?) with
    | some col => .color (.literal col)
    | none => .colorless
  | .cardTypeFromStep sv =>
    match (env.stepOutcome? sv).bind (·.chosenCardType?) with
    | some ct => .cardType ct
    | none => .any
  | other => (resolveFromStepTransform env).mapProtectionQuality other

def resolveFromStepQualityFilter (env : EvalEnv) (q : QualityFilter) : QualityFilter :=
  (resolveFromStepTransform env).mapQualityFilter q

private def applyExchangeControl (g : Game) (a b : GameObject)
    (dur : EffectDuration) (cause : EventCause) : Game :=
  if !a.isOnBattlefield || !b.isOnBattlefield then g
  else
    match g.controllerOf a, g.controllerOf b with
    | some c1, some c2 =>
      if c1 == c2 || !g.stillInGame c1 || !g.stillInGame c2 then g
      else
        g.withBatch (some cause) fun g =>
          let g := g.createEffect (.layered (.objects #[a.id]) (.control c2) dur) (cause := some cause)
          let g := g.createEffect (.layered (.objects #[b.id]) (.control c1) dur) (cause := some cause)
          g.logMsg s!"{g.playerName c1} and {g.playerName c2} exchange control of {g.name a} and {g.name b}"
    | _, _ => g

@[noinline] private def applyContinuousModPT (g : Game) (env : EvalEnv)
    (o : GameObject) (dur : EffectDuration) (mod : ContinuousModification)
    (cause : EventCause) : Game :=
  match mod with
  | .modifyPT pwExpr twExpr =>
    let ops := { EvalExpr.fullOps with candidateView? := some (.live o) }
    let pw := EvalExpr.evalValueWith ops g env pwExpr
    let tw := EvalExpr.evalValueWith ops g env twExpr
    match dur with
    | .untilEndOfTurn => g.pumpPermanent o pw tw
    | _ =>
      (g.createEffect (.layered (.objects #[o.id]) (.ptModify pw tw) dur) (cause := some cause)).logMsg
        s!"{g.name o} gets {signedStat pw}/{signedStat tw}"
  | .setBasePT (some (.playerMetric .handSize .you)) none =>
    if dur == .untilEndOfTurn then
      (g.createEffect (.cardsInHandPowerUntilEot o.id) (cause := some cause)).logMsg
        s!"{g.name o}'s base power becomes equal to the number of cards in hand until end of turn"
    else
      let pw := EvalExpr.evalValue g env (.playerMetric .handSize .you)
      let tw := g.toughness o
      (g.createEffect (.layered (.objects #[o.id]) (.ptSet pw tw) dur) (cause := some cause)).logMsg
        s!"{g.name o} has base power and toughness {pw}/{tw}"
  | .setBasePT (some pwExpr) none =>
    let ops := { EvalExpr.fullOps with candidateView? := some (.live o) }
    let pw := EvalExpr.evalValueWith ops g env pwExpr
    (g.createEffect (.layered (.objects #[o.id]) (.powerSet pw) dur) (cause := some cause)).logMsg
      s!"{g.name o} has base power {pw}"
  | .setBasePT pw? tw? =>
    let ops := { EvalExpr.fullOps with candidateView? := some (.live o) }
    let pw := (pw?.map (EvalExpr.evalValueWith ops g env)).getD (g.power o)
    let tw := (tw?.map (EvalExpr.evalValueWith ops g env)).getD (g.toughness o)
    match dur with
    | .untilEndOfTurn =>
      let isDynamic :=
        match pw?, tw? with
        | some (.objectStat ..), some (.objectStat ..) => true
        | _, _ => false
      if isDynamic then
        (g.createEffect (.setBasePTUntilEot o.id (pw, tw)) (cause := some cause)).logMsg
          s!"{g.name o}'s base power and toughness become {pw}/{tw} until end of turn"
      else
        g.setBasePTUntilEotLogged o pw tw
    | _ =>
      (g.createEffect (.layered (.objects #[o.id]) (.ptSet pw tw) dur) (cause := some cause)).logMsg
        s!"{g.name o} has base power and toughness {pw}/{tw}"
  | .switchPT =>
    (g.createEffect (.layered (.objects #[o.id]) .ptSwitch dur) (cause := some cause)).logMsg
      s!"{g.name o}'s power and toughness are switched"
  | .doublePower =>
    let pw := g.power o
    match dur with
    | .untilEndOfTurn => g.pumpPermanent o pw 0
    | _ =>
      (g.createEffect (.layered (.objects #[o.id]) (.ptModify pw 0) dur) (cause := some cause)).logMsg
        s!"{g.name o}'s power is doubled ({signedStat pw}/+0)"
  | .doublePT =>
    let pw := g.power o
    let tw := g.toughness o
    match dur with
    | .untilEndOfTurn => g.pumpPermanent o pw tw
    | _ =>
      (g.createEffect (.layered (.objects #[o.id]) (.ptModify pw tw) dur) (cause := some cause)).logMsg
        s!"{g.name o}'s power and toughness are doubled ({signedStat pw}/{signedStat tw})"
  | .triplePT =>
    let pw := g.power o
    let tw := g.toughness o
    match dur with
    | .untilEndOfTurn => g.pumpPermanent o (2 * pw) (2 * tw)
    | _ =>
      (g.createEffect (.layered (.objects #[o.id]) (.ptModify (2 * pw) (2 * tw)) dur) (cause := some cause)).logMsg
        s!"{g.name o}'s power and toughness are tripled ({signedStat (2 * pw)}/{signedStat (2 * tw)})"
  | _ => g

@[noinline] private def applyContinuousModKeywords (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (o : GameObject) (dur : EffectDuration) (mod : ContinuousModification)
    (cause : EventCause) : Game :=
  match mod with
  | .grantEmbalmEqualManaCost =>
    let mc := o.printed.manaCost
    if mc.symbols.isEmpty then g
    else
      let kw := KeywordAbility.embalm (CostSpec.ofMana mc)
      (g.createEffect (.layered (.objects #[o.id]) (.abilities { keywords := #[kw] } .none) dur) (cause := some cause)).logMsg
        s!"{g.name o} gains {KeywordAbility.joinedAnd #[kw]}"
  | .grantScavengeEqualManaCost =>
    let mc := (g.copiableValues o).manaCost
    if mc.symbols.isEmpty then g
    else
      let scavengeMc :=
        if mc.containsX then
          let sub := mc.substituteX 0
          if sub.symbols.isEmpty then ManaCost.zero else sub
        else mc
      let kw := KeywordAbility.scavenge (CostSpec.ofMana scavengeMc)
      (g.createEffect (.layered (.objects #[o.id]) (.abilities { keywords := #[kw] } .none) dur) (cause := some cause)).logMsg
        s!"{g.name o} gains {KeywordAbility.joinedAnd #[kw]}"
  | .grantEncoreEqualManaValue =>
    let mv := g.objectManaValue o
    let kw := KeywordAbility.encore (CostSpec.ofMana (ManaCost.ofGeneric mv))
    (g.createEffect (.layered (.objects #[o.id]) (.abilities { keywords := #[kw] } .none) dur) (cause := some cause)).logMsg
      s!"{g.name o} gains {KeywordAbility.joinedAnd #[kw]}"
  | .grantEncoreEqualManaCost =>
    let mc := (g.copiableValues o).manaCost
    if mc.symbols.isEmpty then g
    else
      let kw := KeywordAbility.encore (CostSpec.ofMana mc)
      (g.createEffect (.layered (.objects #[o.id]) (.abilities { keywords := #[kw] } .none) dur) (cause := some cause)).logMsg
        s!"{g.name o} gains {KeywordAbility.joinedAnd #[kw]}"
  | .grantEscapeEqualManaCost extraCost =>
    let mc := (g.copiableValues o).manaCost
    if mc.symbols.isEmpty then g
    else
      let items := #[CostItem.mana mc] ++ extraCost.items
      let kw := KeywordAbility.escape { items }
      (g.createEffect (.layered (.objects #[o.id]) (.abilities { keywords := #[kw] } .none) dur) (cause := some cause)).logMsg
        s!"{g.name o} gains {KeywordAbility.joinedAnd #[kw]}"
  | .grantKeywords ks keepSourceAura =>
    let tr := resolveFromStepTransform env
    let ks := ks.foldl (fun acc k =>
      match k with
      | .protection (.eachColorOf objExpr) =>
        let views := EvalExpr.evalObjects g env objExpr
        let cols := views.foldl (fun cs v =>
          let vcs := match v with
            | .live fo => g.colors fo
            | .lki eo => eo.colors
          cs.union vcs) ColorSet.empty
        Color.all.foldl (fun a c =>
          if cols.contains c then a.push (.protection (.color (.literal c))) else a) acc
      | .protection q => acc.push (.protection (resolveFromStepProtectionQuality env q))
      | k => acc.push (tr.mapKeywordAbility k)) #[]
    let srcObj? : Option GameObject :=
      (ctx.sourceId.bind g.damageSourceById?).orElse (fun _ =>
        ctx.sourceSnapshot.map Game.damageSourceObjectFromLki)
    let effKs :=
      match srcObj? with
      | some src => Game.resolveProtectionKeywords src ks (dropUnchosen := true)
      | none =>
        ks.filter fun
          | .protection .chosenCardType
          | .protection (.color .chosenOnSource)
          | .protection (.subtype .chosenOnSource)
          | .hexproof (some (.color .chosenOnSource))
          | .hexproof (some (.subtype .chosenOnSource)) => false
          | _ => true
    if effKs.isEmpty then g
    else
      let keepSrc? : Option ObjectId := if keepSourceAura then ctx.sourceId else none
      match dur with
      | .untilEndOfTurn =>
        if keepSrc?.isSome then
          (g.createEffect (.layered (.objects #[o.id]) (.abilities { keywords := effKs, keepSourceAuraId? := keepSrc? } .none) dur) (cause := some cause)).logMsg
            s!"{g.name o} gains {KeywordAbility.joinedAnd effKs} until end of turn"
        else
          g.grantUntilEotLogged o effKs
      | .perpetual =>
        (g.createEffect (.layered (.objects #[o.id]) (.abilities { keywords := effKs, keepSourceAuraId? := keepSrc? } .none) dur) (cause := some cause)).logMsg
          s!"{g.name o} perpetually gains {KeywordAbility.joinedAnd effKs}"
      | _ =>
        (g.createEffect (.layered (.objects #[o.id]) (.abilities { keywords := effKs, keepSourceAuraId? := keepSrc? } .none) dur) (cause := some cause)).logMsg
          s!"{g.name o} gains {KeywordAbility.joinedAnd effKs}"
  | .loseKeywords ks =>
    if ks == #[Keyword.indestructible] && dur == .untilEndOfTurn then
      g.loseIndestructibleUntilEot o
    else if ks.isEmpty then g
    else
      let rem : AbilityRemoval :=
        if ks == #[Keyword.indestructible] then .loseIndestructible else .loseKeywords ks
      (g.createEffect (.layered (.objects #[o.id]) (.abilities {} rem) dur) (cause := some cause)).logMsg
        s!"{g.name o} loses {KeywordAbility.joinedAnd ks}"
  | .loseAllAbilities =>
    g.createEffect (.layered (.objects #[o.id]) (.abilities {} .all) dur) (cause := some cause)
      |>.logMsg s!"{g.name o} loses all abilities"
  | _ => g

@[noinline] private def applyContinuousModTypesColors (g : Game) (ctx : InterpCtx)
    (o : GameObject) (dur : EffectDuration) (mod : ContinuousModification)
    (cause : EventCause) : Game :=
  match mod with
  | .modifyTypes tm =>
    let g :=
      if tm.types.contains .creature && g.isEquipment o then
        match o.attachedTo with
        | some hostId =>
          let preUn := g
          let g := (g.record (GameEvent.unattached g.turnNumber (g.snapshot o) hostId (cause := cause)))
            |>.logMsg s!"{g.name o} becomes unattached"
          g.expireWhileAttachedEffects o.id none (cause := some cause) (preState? := some preUn)
        | none => g
      else g
    let g := g.createEffect (.layered (.objects #[o.id])
      (.types tm.mode tm.types tm.subtypes tm.supertypes
        tm.removeTypes tm.removeSubtypes tm.removeSupertypes tm.removeAllCreatureTypes tm.removeAllLandTypes) dur) (cause := some cause)
    if tm.types.contains .creature && !tm.subtypes.isEmpty then
      let subStr := String.intercalate " " (tm.subtypes.toList.map CardSubtype.englishName)
      let suffix := if o.printed.isToken && dur == .indefinite then " after it enters" else ""
      g.logMsg s!"{g.name o} becomes a {subStr} creature{suffix}"
    else g
  | .addAllCreatureTypes =>
    g.createEffect (.layered (.objects #[o.id])
      (.types .addDedup #[] CardSubtype.allCreatureSubtypes #[]) dur)
      (cause := some cause)
  | .addAllBasicLandTypes =>
    g.createEffect (.layered (.objects #[o.id])
      (.types .addDedup #[] CardSubtype.basicLandSubtypes #[]) dur)
      (cause := some cause)
  | .addAllLandTypes =>
    g.createEffect (.layered (.objects #[o.id])
      (.types .addDedup #[] CardSubtype.allLandSubtypes #[]) dur)
      (cause := some cause)
  | .addChosenCreatureType =>
    match (ctx.sourceId.bind g.findObject?).bind (·.status.chosenCreatureType) with
    | some sub =>
      g.createEffect (.layered (.objects #[o.id])
        (.types .addDedup #[] #[sub] #[]) dur)
        (cause := some cause)
    | none => g
  | .setChosenCreatureType =>
    match (ctx.sourceId.bind g.findObject?).bind (·.status.chosenCreatureType) with
    | some sub =>
      g.createEffect (.layered (.objects #[o.id])
        (.types .addDedup #[] #[sub] #[] #[] #[] #[] true false) dur)
        (cause := some cause)
    | none => g
  | .loseAllLandTypes =>
    g.createEffect (.layered (.objects #[o.id])
      (.types .add #[] #[] #[] #[] #[] #[] false true) dur)
      (cause := some cause)
  | .modifyColors cm =>
    let effColors? : Option ColorSet :=
      match cm.useStepColor? with
      | some vIdx =>
        (g.currentStepEnv.find? (·.1 == ⟨vIdx⟩)).bind (·.2.chosenColor?) |>.map ColorSet.singleton
      | none => some cm.colors
    match effColors? with
    | some cols =>
      g.createEffect (.layered (.objects #[o.id])
        (.colors cm.mode cols cm.removeColors) dur) (cause := some cause)
    | none => g
  | _ => g

@[noinline] private def applyContinuousModBecomeCopy (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (o : GameObject) (dur : EffectDuration) (srcExpr : ObjectExpr) (mods : Array CopyModification)
    (cause : EventCause) : Game :=
  let srcViews : Array ObjectView := EvalExpr.evalObjects g env srcExpr
  let liveChoiceIds : Array ObjectId :=
    if srcViews.size ≥ 2 then
      srcViews.filterMap fun
        | .live s => some s.id
        | .lki _ => none
    else #[]
  if liveChoiceIds.size ≥ 2 && g.stillInGame ctx.controller then
    let g := g.beginResolutionChoice ctx.controller
      (.chooseObjects {
        candidates := liveChoiceIds
        prompt := s!"choose an object for {g.name o} to become a copy of"
        policy := .range 1 1 false
        defaultPick := .first 1
        action := .resumeInterp
      })
      s!"{g.playerName ctx.controller} chooses an object for {g.name o} to become a copy of"
    g.pushTopInterpCont (.onObjectsChoice (.becomeCopyOfChosen o.id dur mods cause)) ctx.controller
  else
  let src? : Option GameObject :=
    match (srcViews[0]? : Option ObjectView) with
    | some (ObjectView.live src) => some src
    | some (ObjectView.lki eo) =>
      -- CR 608.2h: When the copied object left the battlefield earlier during resolution
      -- (e.g. `Niko, Light of Hope`), copy its last-known copiable values. Preserve
      -- `Absorbing Man`'s illegal-target log behavior.
      if mods.any (fun | .setName "Absorbing Man" => true | _ => false) then none
      else some (lkiEventObjectAsGameObject eo)
    | none => none
  match src? with
  | none =>
    if mods.any (fun | .setName "Absorbing Man" => true | _ => false) then
      match ctx.targets[0]? with
      | none => g.logMsg s!"{g.name o} doesn't become a copy"
      | some _ => g.logMsg "The target isn't an artifact, non-Aura enchantment, or land"
    else g
  | some src =>
    -- CR 707.8: A copy effect copies only the currently-up face, not `otherFace`.
    let base := { g.copiableValues src with isToken := o.printed.isToken, otherFace := none }
    let selfAbility? : Option GrantedAbility :=
      if !mods.contains .keepSelfAbility then none
      else
        let hasKeepSelfCopy : Instruction → Bool :=
          ({ onInstruction := fun i acc => acc || match i with
              | .installEffect (.applyContinuous _ _ (.becomeCopyOf _ ms)) =>
                ms.contains .keepSelfAbility
              | _ => false
           } : AstFold Bool).foldInstruction false
        match g.resolvingAbilityObject? with
        | some abObj =>
          match abObj.triggeredAbility with
          | some ta => some (.triggered ta)
          | none =>
            match abObj.abilityEffect with
            | some eff =>
              ((g.activatedAbilitiesOf o).find? fun aa =>
                aa.effect == eff && hasKeepSelfCopy aa.effect.body).map .activated
            | none =>
              ((g.activatedAbilitiesOf o).find? fun aa =>
                hasKeepSelfCopy aa.effect.body).map .activated
        | none =>
          ((g.triggeredAbilities o).find? fun ta => hasKeepSelfCopy ta.effect.body).map .triggered
            |>.orElse fun _ =>
              ((g.activatedAbilitiesOf o).find? fun aa => hasKeepSelfCopy aa.effect.body).map .activated
    let printed := mods.foldl (applyCopyModification (selfAbility? := selfAbility?)) base
    (g.createEffect (.layered (.objects #[o.id]) (.copy printed) dur) (cause := some cause)).logMsg
      s!"{g.name o} becomes a copy of {g.name src}"

@[noinline] private def applyContinuousModAbilitiesAndControl (g : Game) (env : EvalEnv)
    (o : GameObject) (dur : EffectDuration) (mod : ContinuousModification)
    (cause : EventCause) : Game :=
  match mod with
  | .grantActivated abs =>
    let grantor? := if env.sourceId != some o.id then env.sourceId else none
    if dur == .untilEndOfTurn && abs.any (fun a =>
        a.cost == CostSpec.tapOnly &&
          a.effect.body == Instruction.dealDamage (.targetSlot 0) (.objectStat .power .this)) then
      (g.createEffect (.layered (.objects #[o.id])
        (.abilities { activatedAbilities := abs, ironFistTapGrants := 1, grantorId? := grantor? } .none) .untilEndOfTurn)
        (cause := some cause)).logMsg
        s!"{g.name o} gains the tap damage ability until end of turn"
    else
      g.createEffect (.layered (.objects #[o.id])
        (.abilities { activatedAbilities := abs, grantorId? := grantor? } .none) dur)
        (cause := some cause)
  | .grantTriggered abs =>
    let grantor? := if env.sourceId != some o.id then env.sourceId else none
    let msg :=
      if abs.any (·.pattern == .landYouControlEnters) then s!"{g.name o} gains landfall"
      else s!"{g.name o} gains a triggered ability"
    (g.createEffect (.layered (.objects #[o.id])
      (.abilities { triggeredAbilities := abs, boundStepEnv := g.currentStepEnv, grantorId? := grantor? } .none) dur)
      (cause := some cause)).logMsg msg
  | .grantStatic abs =>
    g.createEffect (.layered (.objects #[o.id]) (.abilities { staticAbilities := abs } .none) dur)
      (cause := some cause)
  | .copyActivatedFrom filter includeTriggered _ _ spendAnyColor =>
    let srcs := resolveLiveObjects g env filter.toExpr
    let copiedAct0 : Array ActivatedAbility :=
      srcs.foldl (fun acc src => acc ++ (g.evalLayer6Fast src).activated) #[]
    let copiedAct : Array ActivatedAbility :=
      copiedAct0.map fun ab => { ab with spendManaAsAnyColor := spendAnyColor }
    let copiedTrig : Array TriggeredAbility :=
      if includeTriggered then
        srcs.foldl (fun acc src => acc ++ (g.evalLayer6Fast src).triggers) #[]
      else #[]
    if copiedAct.isEmpty && copiedTrig.isEmpty then g
    else
      (g.createEffect (.layered (.objects #[o.id])
        (.abilities { activatedAbilities := copiedAct, triggeredAbilities := copiedTrig } .none) dur) (cause := some cause)).logMsg
        s!"{g.name o} gains the abilities of {(srcs.map g.name).toList |> String.intercalate ", "}"
  | .copyActivatedFromExpr srcExpr onceEachTurn =>
    let cardDefActs (bc : CardDef) : Array ActivatedAbility :=
      let baseActs := bc.allActivatedAbilities
      let intrinsicLandMana : Array ActivatedAbility :=
        bc.subtypes.filterMap fun sub =>
          sub.basicLandManaColor?.map ActivatedAbility.intrinsicBasicLandMana
      baseActs ++ intrinsicLandMana.filter fun ab => !baseActs.contains ab
    let snapshotActs (eo : EventObject) : Array ActivatedAbility :=
      match eo.activatedAbilities with
      | some acts => acts
      | none =>
        match eo.copiable.orElse (fun _ => eo.printed) with
        | some bc => cardDefActs bc
        | none => #[]
    let liveActs (src : GameObject) : Array ActivatedAbility :=
      let l6 := g.evalLayer6Fast src
      if isFaceDownMasked src then l6.activated
      else g.finishActivatedAbilities src l6.activated l6.strippedAllAbilities
    -- CR 608.2h / Ruling 15127 (Havengul Lich): When copying activated abilities of a card
    -- cast from a graveyard (still on the stack or already countered/exiled), use the
    -- Layer-6 effective activated abilities snapshotted immediately before it left the graveyard.
    let castFromGyBefore? (oid : ObjectId) : Option EventObject :=
      g.events.findSomeRev? fun e =>
        match e.change with
        | .rules (.zone (.moved before after (.graveyard _) .stack .cast ..)) =>
          if after.id == some oid then some before else none
        | _ => none
    let views := EvalExpr.evalObjects g env srcExpr
    let srcEntries : Array (String × Array ActivatedAbility) :=
      views.map fun view =>
        match view.id?.bind castFromGyBefore? with
        | some gySnap => (gySnap.name, snapshotActs gySnap)
        | none =>
          match view with
          | .live src => (g.name src, liveActs src)
          | .lki eo => (eo.name, snapshotActs eo)
    let copiedAct : Array ActivatedAbility :=
      srcEntries.foldl (fun acc (_, rawActs) =>
        let acts := if onceEachTurn then rawActs.map fun ab => { ab with turnLimit? := some 1 } else rawActs
        acc ++ acts) #[]
    if copiedAct.isEmpty then g
    else
      (g.createEffect (.layered (.objects #[o.id])
        (.abilities { activatedAbilities := copiedAct } .none) dur) (cause := some cause)).logMsg
        s!"{g.name o} gains the activated abilities of {(srcEntries.map Prod.fst).toList |> String.intercalate ", "}"
  | .gainOtherAbilitiesOf srcExpr =>
    let srcCard? : Option CardDef :=
      match (EvalExpr.evalObjects g env srcExpr)[0]? with
      | some (ObjectView.live src) => some (g.copiableValues src)
      | some (ObjectView.lki eo) => eo.copiable.orElse (fun _ => eo.printed)
      | none => none
    match srcCard? with
    | none => g
    | some sc =>
      let hasGainOther : Instruction → Bool :=
        ({ onInstruction := fun i acc => acc || match i with
            | .installEffect (.applyContinuous _ _ (.gainOtherAbilitiesOf _)) => true
            | _ => false
         } : AstFold Bool).foldInstruction false
      let otherAct := sc.activatedAbilities.filter fun a => !hasGainOther a.effect.body
      let abSet : AbilitySet := {
        keywords := sc.keywords
        staticAbilities := sc.staticAbilities
        triggeredAbilities := sc.triggeredAbilities
        activatedAbilities := otherAct
      }
      if abSet.keywords.isEmpty && abSet.staticAbilities.isEmpty &&
          abSet.triggeredAbilities.isEmpty && abSet.activatedAbilities.isEmpty then g
      else
        (g.createEffect (.layered (.objects #[o.id]) (.abilities abSet .none) dur) (cause := some cause)).logMsg
          s!"{g.name o} gains {sc.name}'s other abilities"
  | .setName nm =>
    (g.createEffect (.layered (.objects #[o.id]) (.setName nm) dur) (cause := some cause)).logMsg
      s!"{g.name o} is named {nm}"
  | .setChosenCardName =>
    match env.sourceId.bind g.findObject? |>.bind (·.status.chosenName) with
    | some nm =>
      if nm.isEmpty then g
      else
        (g.createEffect (.layered (.objects #[o.id]) (.setName nm) dur) (cause := some cause)).logMsg
          s!"{g.name o} is named {nm}"
    | none => g
  | .setEnchantRestriction slot =>
    g.createEffect (.layered (.objects #[o.id])
      (.abilities { enchantRestrictionOverride? := some slot } .none) dur) (cause := some cause)
  | .gainControl newCtrlExpr =>
    match (EvalExpr.evalPlayer g env newCtrlExpr)[0]? with
    | none => g
    | some newCtrl =>
      if !g.stillInGame newCtrl then g
      else
        (g.createEffect (.layered (.objects #[o.id]) (.control newCtrl) dur) (cause := some cause)).logMsg
          s!"{g.playerName newCtrl} gains control of {g.name o}"
  | .exchangeControl otherExpr =>
    match (resolveLiveObjects g env otherExpr)[0]? with
    | none => g
    | some other => applyExchangeControl g o other dur cause
  | _ => g

@[noinline] private def applyContinuousModRuleLeaf (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (o : GameObject) (dur : EffectDuration) (rule : RuleModification) (cause : EventCause) : Game :=
  match rule with
  | .combat (.cantBeBlocked _) =>
    if dur == .untilEndOfTurn then g.grantCantBeBlockedThisTurn o
    else g.createEffect (.layered (.objects #[o.id]) (.abilities { staticAbilities := #[.cantBeBlocked] } .none) dur) (cause := some cause)
  | .combat (.cantAttack _) =>
    g.createEffect (.gameRule (.cantAttack o.id) dur) (cause := some cause)
      |>.logMsg s!"{g.name o} can't attack"
  | .combat (.cantBlock _) =>
    g.createEffect (.gameRule (.cantBlock o.id) dur) (cause := some cause)
      |>.logMsg s!"{g.name o} can't block"
  | .combat (.mustBlockIfAble _) =>
    g.createEffect (.gameRule (.mustBlockIfAble o.id) dur) (cause := some cause)
      |>.logMsg s!"{g.name o} blocks if able"
  | .combat (.mustAttackOrBlockIfAble _) =>
    g.createEffect (.gameRule (.mustAttackOrBlockIfAble o.id) dur) (cause := some cause)
      |>.logMsg s!"{g.name o} attacks or blocks if able"
  | .game (.cantBecomeSuspected _) =>
    g.createEffect (.gameRule (.cantBecomeSuspected o.id) dur) (cause := some cause)
      |>.logMsg s!"{g.name o} can't become suspected"
  | .game (.cantBecomeTappedExceptAttacking _) =>
    g.createEffect (.gameRule (.cantBecomeTappedExceptAttacking o.id) dur) (cause := some cause)
      |>.logMsg s!"{g.name o} can't become tapped unless it's being declared as an attacker"
  | .combat (.cantBeBlockedUnlessAttackingOwner _) =>
    g.createEffect (.gameRule (.cantBeBlockedUnlessAttackingOwner o.id) dur) (cause := some cause)
      |>.logMsg s!"{g.name o} can't be blocked unless it's attacking its owner or a permanent its owner controls"
  | .combat (.mustBeBlockedByMatching _ pred) =>
    g.createEffect (.gameRule (.mustBeBlockedByMatching o.id ctx.controller pred) dur) (cause := some cause)
      |>.logMsg s!"{g.name o} must be blocked by a matching creature if able"
  | .combat (.mustBlockObject _ atkExpr) =>
    (resolveLiveObjects g env atkExpr).foldl (fun g atk =>
      (g.createEffect (.gameRule (.mustBlockObject o.id atk.id) dur) (cause := some cause)).logMsg
        s!"{g.name o} blocks {g.name atk} if able") g
  | .combat (.cantBeBlockedBy _ blockerPred) =>
    match blockerPred with
    | .controlledBy { pred := .matchesExpr pe, .. } =>
      (EvalExpr.evalPlayer g env pe).foldl (fun g p =>
        g.createEffect (.cantBeBlockedByPlayerUntilEot o.id p) (cause := some cause)) g
    | .not (.hasKeyword (.simple .haste)) =>
      g.createEffect (.cantBeBlockedExceptByHasteUntilEot o.id) (cause := some cause)
    | _ =>
      let resolvedRule := (resolveFromStepTransform env).mapRuleModification rule
      g.createEffect (.layered (.objects #[o.id]) (.abilities { staticAbilities := #[.ruleModifying none resolvedRule] } .none) dur)
        (cause := some cause)
  | .combat (.goaded _) =>
    g.createEffect (.gameRule (.goaded o.id ctx.controller) dur) (cause := some cause)
      |>.logMsg s!"{g.name o} is goaded"
  | .combat (.cantAttackPlayer _ defFilter pw? incl) =>
    (EvalExpr.evalPlayerFilter g env defFilter).foldl (fun g defP =>
      g.createEffect (.gameRule (.cantAttackPlayer o.id defP pw?.isSome incl pw?) dur) (cause := some cause)) g
  | .combat (.cantBlockMatching _ attackerPred) =>
    g.createEffect (.gameRule (.cantBlockMatching o.id ctx.controller attackerPred) dur) (cause := some cause)
  | .combat (.attacksEachCombatIfAble _ (some tgtP) none _ none) =>
    (EvalExpr.evalPlayer g env tgtP).foldl (fun g p =>
      g.createEffect (.gameRule (.mustAttackPlayer o.id p) dur) (cause := some cause)) g
  | .game (.cantBecomeUntapped .self) =>
    match dur with
    | .whileSourceOnBattlefield sid =>
      g.createEffect (.cantUntapWhileSource o.id sid) (cause := some cause)
    | _ =>
      g.createEffect (.layered (.objects #[o.id]) (.abilities { staticAbilities := #[.ruleModifying none rule] } .none) dur)
        (cause := some cause)
  | .game (.doesntUntapDuringUntapStep .self none) =>
    match dur with
    | .untilControllersNextUntap _ =>
      (g.createEffect (.gameRule (.cantUntap o.id (ctx.sourceId.getD o.id)) (.untilControllersNextUntap o.id)) (cause := some cause)).logMsg
        s!"{g.name o} doesn't untap during its controller's next untap step"
    | _ =>
      g.createEffect (.layered (.objects #[o.id]) (.abilities { staticAbilities := #[.ruleModifying none rule] } .none) dur)
        (cause := some cause)
  | .game (.cantBeRegenerated _) =>
    (g.createEffect (.gameRule (.cantBeRegenerated o.id) dur) (cause := some cause)).logMsg
      s!"{g.name o} can't be regenerated"
  | .game (.cantActivateAbilitiesOf _ unlessMana _) =>
    g.createEffect (.gameRule (.cantActivateAbilitiesOf o.id unlessMana) dur) (cause := some cause)
  | .combat (.assignsNoCombatDamage _) =>
    (g.createEffect (.gameRule (.assignsNoCombatDamage o.id) dur) (cause := some cause)).logMsg
      s!"{g.name o} assigns no combat damage"
  | .game (.damageCantBePrevented combatOnly none) =>
    (g.createEffect (.gameRule (.damageCantBePrevented combatOnly none none) dur) (cause := some cause)).logMsg
      (if combatOnly then "Combat damage can't be prevented" else "Damage can't be prevented")
  | .game (.damageCantBePrevented combatOnly (some (.sameAs .this))) =>
    (g.createEffect (.gameRule (.damageCantBePrevented combatOnly (some o.id) none) dur) (cause := some cause)).logMsg
      (if combatOnly then "Combat damage can't be prevented" else "Damage can't be prevented")
  | _ =>
    g.createEffect (.layered (.objects #[o.id]) (.abilities { staticAbilities := #[.ruleModifying none rule] } .none) dur)
      (cause := some cause)

@[noinline] private def applyContinuousModRule (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (o : GameObject) (dur : EffectDuration) (rule : RuleModification) (cause : EventCause) : Game :=
  rule.flatten.foldl (fun acc r => applyContinuousModRuleLeaf acc env ctx o dur r cause) g

@[noinline] private def applyContinuousModToObjLeaf (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (o : GameObject) (dur : EffectDuration) (mod : ContinuousModification)
    (cause : EventCause) : Game :=
  match mod with
  | .all _ => g
  | .modifyPT .. | .setBasePT .. | .switchPT | .doublePower | .doublePT | .triplePT =>
    applyContinuousModPT g env o dur mod cause
  | .grantKeywords .. | .grantEmbalmEqualManaCost | .grantScavengeEqualManaCost | .grantEncoreEqualManaValue | .grantEncoreEqualManaCost | .grantEscapeEqualManaCost .. | .loseKeywords .. | .loseAllAbilities =>
    applyContinuousModKeywords g env ctx o dur mod cause
  | .modifyTypes .. | .addAllCreatureTypes | .addAllBasicLandTypes | .addAllLandTypes | .addChosenCreatureType | .setChosenCreatureType | .setChosenBasicLandType | .loseAllLandTypes | .modifyColors .. | .copyLinkedCreatureStatsAndTypes .. =>
    applyContinuousModTypesColors g ctx o dur mod cause
  | .setCreatureTypeFromStep sv =>
    match (env.stepOutcome? sv).bind (·.chosenSubtype?) with
    | some sub =>
      applyContinuousModTypesColors g ctx o dur
        (.modifyTypes { mode := .set, subtypes := #[sub], removeAllCreatureTypes := true }) cause
    | none => g
  | .setBasicLandTypeFromStep sv =>
    match (env.stepOutcome? sv).bind (·.chosenSubtype?) with
    | some sub =>
      applyContinuousModTypesColors g ctx o dur
        (.modifyTypes { mode := .set, subtypes := #[sub] }) cause
    | none => g
  | .replaceSubtypeText fromRef toRef =>
    let resolveSub (sr : SubtypeRef) : Option CardSubtype :=
      match sr with
      | .literal s => some s
      | .fromStep sv => (env.stepOutcome? sv).bind (·.chosenSubtype?)
      | .anyFromStep _ => none
      | .chosenOnSource => ctx.sourceId.bind g.findObject? |>.bind (·.status.chosenCreatureType)
    match resolveSub fromRef, resolveSub toRef with
    | some fromS, some toS =>
      (g.createEffect (.layered (.objects #[o.id]) (.text (.replaceCreatureType fromS toS)) dur)
        (cause := some cause)).logMsg
        s!"{g.name o}'s text changes all instances of {fromS.englishName} to {toS.englishName}"
    | _, _ => g
  | .shareKeywordsFrom .. | .copyChosenCraftCard => g
  | .becomeCopyOf srcExpr mods =>
    applyContinuousModBecomeCopy g env ctx o dur srcExpr mods cause
  | .grantActivated .. | .grantTriggered .. | .grantStatic ..
  | .copyActivatedFrom .. | .copyActivatedFromExpr .. | .gainOtherAbilitiesOf .. | .setName .. | .setChosenCardName | .setEnchantRestriction ..
  | .gainControl .. | .exchangeControl .. =>
    applyContinuousModAbilitiesAndControl g env o dur mod cause
  | .applyRule rule =>
    applyContinuousModRule g env ctx o dur rule cause

private def freezeContinuousModForBatch (g : Game) (env : EvalEnv)
    : ContinuousModification → ContinuousModification
  | .modifyPT pwExpr twExpr =>
    .modifyPT (.const (EvalExpr.evalValue g env pwExpr))
      (.const (EvalExpr.evalValue g env twExpr))
  | .all mods =>
    .all (mods.attach.map fun ⟨m, _⟩ => freezeContinuousModForBatch g env m)
  | m => m
termination_by m => sizeOf m

private def applyContinuousModToObj (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (o : GameObject) (dur : EffectDuration) (mod : ContinuousModification)
    (cause : EventCause) : Game :=
  match mod with
  | .all mods =>
    mods.attach.foldl (fun g ⟨m, _⟩ => applyContinuousModToObj g env ctx o dur m cause) g
  | _ => applyContinuousModToObjLeaf g env ctx o dur mod cause
termination_by sizeOf mod

private def resolveSubPred (chosenSub? : Option CardSubtype) : ObjectPred → Option ObjectPred
  | .hasSubtype .chosenOnSource => chosenSub?.map (fun s => .hasSubtype (.literal s))
  | .all ps =>
    let mapped := ps.attach.filterMap fun ⟨p, _⟩ => resolveSubPred chosenSub? p
    if mapped.size == ps.size then some (.all mapped) else none
  | .any ps =>
    let mapped := ps.attach.filterMap fun ⟨p, _⟩ => resolveSubPred chosenSub? p
    if mapped.size == ps.size then some (.any mapped) else none
  | .not p => (resolveSubPred chosenSub? p).map .not
  | p => some p
termination_by p => sizeOf p

@[noinline] private def applyRuleModLeaf (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (dur : EffectDuration) (rule : RuleModification) (cause : EventCause) : Game :=
  match rule with
  | .all _ => g
  | .player pr =>
    match pr with
    | .additionalLands who n =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        let msg :=
          if n == 1 then s!"{g.playerName p} may play an additional land this turn"
          else s!"{g.playerName p} may play {n} additional lands this turn"
        (g.createEffect (.playerRule p (.additionalLands n) dur) (cause := some cause)).logMsg msg) g
    | .gainLifeFromRadiation who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p .gainLifeFromRadiation dur) (cause := some cause)).logMsg
          s!"{g.playerName p} gains life rather than loses life from radiation") g
    | .drawFromBottom who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p .drawFromBottom dur) (cause := some cause)).logMsg
          s!"{g.playerName p} draws cards from the bottom of their library instead of the top") g
    | .extraVote who extra optional =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        g.createEffect (.playerRule p (.extraVote extra optional) dur) (cause := some cause)) g
    | .cantSacrificeOrExileFromOwnTriggers who pred =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        g.createEffect (.playerRule p (.cantSacrificeOrExileFromOwnTriggers pred) dur) (cause := some cause)) g
    | .cantCastSpells who spellPred onlyOutsideZone? =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        match onlyOutsideZone? with
        | some z =>
          let zName := match z with | .hand => "their hand" | .graveyard => "their graveyard" | .library => "their library" | .exile => "exile" | _ => "that zone"
          (g.createEffect (.playerRule p (.cantCastOutsideZone z) dur) (cause := some cause)).logMsg
            s!"{g.playerName p} can't cast spells from anywhere other than {zName}"
        | none =>
          if spellPred == .anyObject || spellPred == .isKind .spell then
            (g.createEffect (.playerRule p .cantCastSpells dur) (cause := some cause)).logMsg
              s!"{g.playerName p} can't cast spells this turn"
          else
            (g.createEffect (.playerRule p (.cantCastMatchingSpells spellPred ctx.controller env.sourceId) dur) (cause := some cause)).logMsg
              s!"{g.playerName p} can't cast matching spells this turn") g
    | .cantPlayLands who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p .cantPlayLands dur) (cause := some cause)).logMsg
          s!"{g.playerName p} can't play lands") g
    | .cantPlayFromZone who z cardPred =>
      let zName := match z with | .hand => "their hand" | .graveyard => "their graveyard" | .library => "their library" | .exile => "exile" | _ => "that zone"
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p (.cantPlayFromZone z cardPred) dur) (cause := some cause)).logMsg
          s!"{g.playerName p} can't play cards from {zName}") g
    | .spendManaAsAnyColor who fromCol? forThis spellPred? anyType abSrcPred? =>
      let forSrc? := if forThis then env.sourceId else none
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        g.createEffect (.playerRule p (.spendManaAsAnyColor fromCol? forSrc? spellPred? anyType abSrcPred?) dur) (cause := some cause)) g
    | .lifeTotalCantChange who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        let r : PlayerRule := match dur with | .untilEndOfTurn => .lifeLocked | _ => .lifeCantChange
        (g.createEffect (.playerRule p r dur) (cause := some cause)).logMsg
          s!"{g.playerName p}'s life total can't change") g
    | .cantGainLife who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p .cantGainLife dur) (cause := some cause)).logMsg
          s!"{g.playerName p} can't gain life") g
    | .cantLoseLife who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p .cantLoseLife dur) (cause := some cause)).logMsg
          s!"{g.playerName p} can't lose life") g
    | .protectionFrom who q =>
      let resolvedQ := resolveFromStepProtectionQuality env q
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        let eff :=
          if resolvedQ == .everything then
            ContinuousEffectSpec.playerRule p .protectionFromEverything dur
          else
            ContinuousEffectSpec.playerRule p (.protectionFrom resolvedQ env.sourceId (some ctx.controller)) dur
        let durText :=
          match dur with
          | .untilEndOfTurn => " until end of turn"
          | .untilNextTurnOf q' =>
            if q' == p then " until their next turn" else " until that player's next turn"
          | _ => ""
        (g.createEffect eff (cause := some cause)).logMsg
          s!"{g.playerName p} has protection from {resolvedQ.toOraclePhrase {}}{durText}") g
    | .hexproof who q? =>
      let resolvedQ? := q?.map (resolveFromStepQualityFilter env)
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        let eff :=
          ContinuousEffectSpec.playerRule p (.hexproof resolvedQ? env.sourceId (some ctx.controller)) dur
        let qualText :=
          match resolvedQ? with
          | none => ""
          | some q => s!" from {q.toOraclePhrase {}}"
        let durText :=
          match dur with
          | .untilEndOfTurn => " until end of turn"
          | .untilNextTurnOf q' =>
            if q' == p then " until their next turn" else " until that player's next turn"
          | _ => ""
        (g.createEffect eff (cause := some cause)).logMsg
          s!"{g.playerName p} has hexproof{qualText}{durText}") g
    | .forbidAbilityActivation _ .powerUp =>
      g.createEffect (.gameRule .powerUpsForbidden dur) (cause := some cause)
    | .forbidAbilityActivation _ .loyalty =>
      g.createEffect (.gameRule .cantActivateLoyaltyAbilities dur) (cause := some cause)
    | .controlPlayer who combatOnly extraTurnAfter =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        g.setPlayerControl ctx.controller p (onNextTurn := true) (combatOnly := combatOnly)
          (extraTurnAfter := extraTurnAfter)) g
    | .dontLoseUnspentMana who col? =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        let desc := match col? with | some c => s!"unspent {c.englishName.toLower} mana" | none => "unspent mana"
        (g.createEffect (.playerRule p (.dontLoseUnspentMana col?) dur) (cause := some cause)).logMsg
          s!"{g.playerName p} doesn't lose {desc} as steps and phases end") g
    | .cantAttack who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p (.cantAttackPlayer none) dur) (cause := some cause)).logMsg
          s!"{g.playerName p} can't attack") g
    | .maxHandSize who limit? =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        let msg :=
          match limit? with
          | none => s!"{g.playerName p} has no maximum hand size"
          | some n => s!"{g.playerName p}'s maximum hand size is {n}"
        (g.createEffect (.playerRule p (.maxHandSize limit?) dur) (cause := some cause)).logMsg msg) g
    | .maxLifeTotal who limit =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p (.maxLifeTotal limit) dur) (cause := some cause)).logMsg
          s!"{g.playerName p}'s life total can't be greater than {limit}") g
    | .maxDrawsPerTurn who limit =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p (.maxDrawsPerTurn limit) dur) (cause := some cause)).logMsg
          s!"{g.playerName p} can't draw more than {limit} card(s) each turn") g
    | .cantActivateAbilities who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p .cantActivateAbilities dur) (cause := some cause)).logMsg
          s!"{g.playerName p} can't activate abilities this turn") g
    | .playWithHandRevealed who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        let g := g.createEffect (.playerRule p .handRevealed dur) (cause := some cause)
        (g.revealHand p).logMsg s!"{g.playerName p} plays with their hand revealed this turn") g
    | .payLifeForColorlessAsManaAbility who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p .payLifeForColorlessAsManaAbility dur) (cause := some cause)).logMsg
          s!"{g.playerName p} may pay 1 life to add \{C} this turn") g
    | .cantLoseGame who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p .cantLoseGame dur) (cause := some cause)).logMsg
          s!"{g.playerName p} can't lose the game") g
    | .cantWinGame who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p .cantWinGame dur) (cause := some cause)).logMsg
          s!"{g.playerName p} can't win the game") g
    | .damageReducesLifeToAtLeastOne who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p .damageReducesLifeToAtLeastOne dur) (cause := some cause)).logMsg
          s!"Damage that would reduce {g.playerName p}'s life total to less than 1 reduces it to 1 instead") g
    | .cantDrawCards who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p .cantDrawCards dur) (cause := some cause)).logMsg
          s!"{g.playerName p} can't draw cards") g
    | .cantGetCounters who kind? =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p (.cantGetCounters kind?) dur) (cause := some cause)).logMsg
          s!"{g.playerName p} can't get counters") g
    | .cantSacrifice who pred _ =>
      let ids : Array ObjectId :=
        match pred with
        | .sameAs (.stepVar v) =>
          (env.stepOutcome? v).map (·.objects) |>.getD #[]
        | _ =>
          (resolveLiveObjects g env (.inZones .battlefield pred)).map (·.id)
      if ids.isEmpty then g
      else
        (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
          (g.createEffect (.playerRule p (.cantSacrificeObjects ids) dur) (cause := some cause)).logMsg
            s!"{g.playerName p} can't sacrifice those permanent(s)") g
    | .extraAbilityActivation tag sc n setMax =>
      (g.createEffect (.playerRule ctx.controller (.extraAbilityActivation tag sc n setMax ctx.sourceId) dur) (cause := some cause)).logMsg
        s!"{g.playerName ctx.controller} may activate additional abilities"
    | _ => g
  | .play pr =>
    match pr with
    | .spellCantBeCountered pred? _ =>
      let pred := pred?.getD .anyObject
      (g.createEffect (.playerRule ctx.controller (.spellsCantBeCountered pred) dur) (cause := some cause)).logMsg
        s!"Spells {g.playerName ctx.controller} controls can't be countered"
    | .nextSpellCantBeCountered who _ =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.nextSpellCantBeCounteredThisTurn p) (cause := some cause)).logMsg
          s!"The next spell {g.playerName p} casts this turn can't be countered") g
    | .activateLoyaltyAsInstant who _ =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.jaceLoyaltyAtInstantSpeedThisTurn p) (cause := some cause)).logMsg
          s!"Until end of turn, {g.playerName p} may activate loyalty abilities of planeswalkers they control any time they could cast an instant") g
    | .grantKeywordToSpells who spellPred kw true _ _ _ _ _ _ _ count =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (List.range (max 1 count)).foldl (fun g _ =>
          g.createEffect (.playerRule p (.nextSpellHasKeyword spellPred kw) dur) (cause := some cause)) g) g
    | .grantForetell who cardPred red =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        g.createEffect (.playerRule p (.grantForetell cardPred red) dur) (cause := some cause)) g
    | .castAsThoughFlash who spellPred false _ true _ _ =>
      let chosenSub? : Option CardSubtype :=
        ctx.sourceId.bind g.findObject? |>.bind (·.status.chosenCreatureType)
      match resolveSubPred chosenSub? spellPred with
      | none => g
      | some resolvedPred =>
        (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
          g.createEffect (.playerRule p (.nextSpellHasFlash resolvedPred) dur) (cause := some cause)) g
    | .mayPlayFrom (who := who) (fromZone := .hand) (landsAllowed := landsAllowed)
        (zoneOwner? := some ownerFilter) .. =>
      let owners := EvalExpr.evalPlayerFilter g env ownerFilter
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        owners.foldl (fun g owner =>
          (g.createEffect (.playerRule p (.mayPlayFromHandOf owner landsAllowed) dur) (cause := some cause)).logMsg
            s!"{g.playerName p} may play lands and cast spells from {g.playerName owner}'s hand this turn") g) g
    | .lookAtTopOfLibrary who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p .lookAtTopOfLibrary dur) (cause := some cause)).logMsg
          s!"{g.playerName p} may look at the top card of their library any time") g
    | .mayPlayFrom (who := who) (fromZone := .library) (landsAllowed := landsAllowed)
        (payLifeInsteadOfMana := payLife) .. =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p (.mayPlayFromTopLibrary landsAllowed payLife) dur) (cause := some cause)).logMsg
          s!"{g.playerName p} may play cards from the top of their library") g
    | .mayPlayFrom (who := who) (fromZone := .graveyard) (pred := pred) (landsAllowed := landsAllowed)
        (onceEachTurn := onceEachTurn) (extraCost? := extraCost?)
        (enterCounter? := enterCtr?) (enterAddSubtype? := enterSub?) .. =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p (.mayPlayFromGraveyard landsAllowed pred extraCost? enterCtr? onceEachTurn enterSub?) dur) (cause := some cause)).logMsg
          s!"{g.playerName p} may play cards from their graveyard") g
    | _ => g
  | .combat cr =>
    match cr with
    | .cantBlock _ =>
      g.createEffect (.gameRule .creaturesWithoutFlyingCantBlock dur) (cause := some cause)
        |>.logMsg "Creatures without flying can't block this turn"
    | .assignCombatDamageByToughness _ _ =>
      g.createEffect (.assignCombatDamageEqualToughnessUntilEot ctx.controller) (cause := some cause)
        |>.logMsg s!"Creatures {g.playerName ctx.controller} controls assign combat damage equal to their toughness this turn"
    | .cantAttackPlayer atkPred defFilter pwPred? incl =>
      let isJacePlaneswalkerPred (pwPred : ObjectPred) : Bool :=
        let parts : Array ObjectPred :=
          match pwPred with
          | .all ps => ps
          | p => #[p]
        parts.contains (.hasSubtype (.literal .jace)) &&
        parts.all fun
          | .hasSubtype (.literal s) => s == .jace
          | .hasType .planeswalker
          | .controlledBy { relation := .you, pred := .any } => true
          | _ => false
      let splitControlledBy : ObjectPred → ObjectPred × Option PlayerFilter
        | .controlledBy pf => (.anyObject, some pf)
        | .all ps =>
          match ps.findSome? (fun | .controlledBy pf => some pf | _ => none) with
          | none => (.all ps, none)
          | some pf =>
            let rest := ps.filter fun | .controlledBy _ => false | _ => true
            let cleaned :=
              if rest.isEmpty then .anyObject
              else if h1 : rest.size = 1 then rest[0]'(by omega)
              else .all rest
            (cleaned, some pf)
        | p => (p, none)
      let installMatching (protPw incl : Bool) (pw? : Option ObjectPred) : Game :=
        let defs := (EvalExpr.evalPlayerFilter g env defFilter).filter g.stillInGame
        let (cleanedAtk, atkPf?) := splitControlledBy atkPred
        match atkPf? with
        | some pf =>
          let atkPlayers := (EvalExpr.evalPlayerFilter g env pf).filter g.stillInGame
          defs.foldl (fun g defP =>
            atkPlayers.foldl (fun g atkP =>
              g.createEffect (.gameRule (.cantAttackPlayerMatching ctx.controller cleanedAtk defP protPw incl pw? (some atkP)) dur)
                (cause := some cause)) g) g
        | none =>
          defs.foldl (fun g defP =>
            g.createEffect (.gameRule (.cantAttackPlayerMatching ctx.controller cleanedAtk defP protPw incl pw? none) dur)
              (cause := some cause)) g
      match pwPred?, incl with
      | some pwPred, false =>
        if isJacePlaneswalkerPred pwPred && dur == .untilEndOfTurn && defFilter == .you then
          let attackers : Array PlayerId :=
            match ctx.targets[0]? with
            | some (Target.player pid) => if g.stillInGame pid then #[pid] else #[]
            | _ =>
              match (splitControlledBy atkPred).2 with
              | some pf => (EvalExpr.evalPlayerFilter g env pf).filter g.stillInGame
              | none => (g.livingOpponents ctx.controller).map (·.id)
          attackers.foldl (fun g pid =>
            (g.createEffect (.cantAttackJacesThisTurn pid ctx.controller) (cause := some cause)).logMsg
              s!"{g.playerName pid}'s creatures can't attack Jaces {g.playerName ctx.controller} controls this turn") g
        else
          installMatching true false (some pwPred)
      | some pwPred, true =>
        installMatching true true (some pwPred)
      | none, _ =>
        let (cleanedAtk, atkPf?) := splitControlledBy atkPred
        if (cleanedAtk == .anyObject || cleanedAtk == .hasType .creature) && atkPf?.isNone then
          let defs := (EvalExpr.evalPlayerFilter g env defFilter).filter g.stillInGame
          defs.foldl (fun g defP =>
            let opps := (g.livingOpponents defP).map (·.id)
            opps.foldl (fun g opp =>
              (g.createEffect (.playerRule opp (.cantAttackPlayer (some defP)) dur) (cause := some cause)).logMsg
                s!"Creatures can't attack {g.playerName defP}") g) g
        else
          installMatching false true none
    | .maxBlockersPerPlayer who maxBlockers =>
      let pids := (EvalExpr.evalPlayerFilter g env who).filter g.stillInGame
      pids.foldl (fun g p =>
        (g.createEffect (.playerRule p (.maxBlockersPerPlayer maxBlockers) dur) (cause := some cause)).logMsg
          s!"{g.playerName p} can't block with more than {maxBlockers} creature(s)") g
    | .assignsNoCombatDamage subj =>
      let live : Array GameObject :=
        match subj with
        | .self =>
          let selfLive := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
          if !selfLive.isEmpty then selfLive
          else (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
        | .matching filter =>
          (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
      live.foldl (fun g o =>
        (g.createEffect (.gameRule (.assignsNoCombatDamage o.id) dur) (cause := some cause)).logMsg
          s!"{g.name o} assigns no combat damage") g
    | .mustBeBlockedByAll subj =>
      let live : Array GameObject :=
        match subj with
        | .self =>
          let selfLive := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
          if !selfLive.isEmpty then selfLive
          else (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
        | .matching filter =>
          (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
      live.foldl (fun g o =>
        (g.createEffect (.gameRule (.mustBeBlockedByAll o.id) dur) (cause := some cause)).logMsg
          s!"{g.name o} must be blocked by all creatures able to block it") g
    | .mustBeBlockedByMatching subj pred =>
      let live : Array GameObject :=
        match subj with
        | .self =>
          let selfLive := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
          if !selfLive.isEmpty then selfLive
          else (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
        | .matching filter =>
          (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
      live.foldl (fun g o =>
        (g.createEffect (.gameRule (.mustBeBlockedByMatching o.id ctx.controller pred) dur) (cause := some cause)).logMsg
          s!"{g.name o} must be blocked by a matching creature if able") g
    | .cantBeBlockedUnlessAttackingOwner subj =>
      let live : Array GameObject :=
        match subj with
        | .self =>
          let selfLive := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
          if !selfLive.isEmpty then selfLive
          else (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
        | .matching filter =>
          (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
      live.foldl (fun g o =>
        (g.createEffect (.gameRule (.cantBeBlockedUnlessAttackingOwner o.id) dur) (cause := some cause)).logMsg
          s!"{g.name o} can't be blocked unless it's attacking its owner or a permanent its owner controls") g
    | .mustBlockIfAble subj =>
      let live : Array GameObject :=
        match subj with
        | .self =>
          let selfLive := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
          if !selfLive.isEmpty then selfLive
          else (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
        | .matching filter =>
          (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
      live.foldl (fun g o =>
        (g.createEffect (.gameRule (.mustBlockIfAble o.id) dur) (cause := some cause)).logMsg
          s!"{g.name o} blocks if able") g
    | .mustAttackOrBlockIfAble subj =>
      let live : Array GameObject :=
        match subj with
        | .self =>
          let selfLive := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
          if !selfLive.isEmpty then selfLive
          else (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
        | .matching filter =>
          (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
      live.foldl (fun g o =>
        (g.createEffect (.gameRule (.mustAttackOrBlockIfAble o.id) dur) (cause := some cause)).logMsg
          s!"{g.name o} attacks or blocks if able") g
    | .mustBlockObject subj atkExpr =>
      let live : Array GameObject :=
        match subj with
        | .self =>
          let selfLive := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
          if !selfLive.isEmpty then selfLive
          else (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
        | .matching filter =>
          (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
      let atks := (resolveLiveObjects g env atkExpr).filter (·.isOnBattlefield)
      live.foldl (fun g o =>
        atks.foldl (fun g atk =>
          (g.createEffect (.gameRule (.mustBlockObject o.id atk.id) dur) (cause := some cause)).logMsg
            s!"{g.name o} blocks {g.name atk} if able") g) g
    | .attacksEachCombatIfAble subj none none (some otherThanExpr) none =>
      let filter : ObjectFilter :=
        match subj with
        | .matching f => f
        | .self => { zones := .battlefield, pred := .hasType .creature }
      let excluded := (EvalExpr.evalPlayer g env otherThanExpr).filter g.stillInGame
      excluded.foldl (fun g excl =>
        (g.createEffect (.gameRule (.mustAttackOtherThan ctx.controller filter excl) dur)
          (cause := some cause)).logMsg
          s!"Each creature attacks each combat if able and attacks a player other than {g.playerName excl} if able") g
    | .attacksEachCombatIfAble subj none _ _ (some tgtObjExpr) =>
      let rawFilter : ObjectFilter :=
        match subj with
        | .matching f => f
        | .self => { zones := .battlefield, pred := .hasType .creature }
      -- Resolve target-player references (e.g. Gideon Jura +2: "During target opponent's next turn,
      -- creatures that player controls attack Gideon Jura if able") into a durable `.isSeat` filter
      -- so it still matches on that opponent's next turn when `env.targetSlots` is no longer present.
      let resolveTargetSeats : ObjectPred → ObjectPred := fun p =>
        match dur with
        | .duringNextTurnOf oppId _ =>
          let tr : AstTransform := {
            expr := {
              onPlayerPred := fun
                | .matchesExpr (.target _) | .thatPlayer => .isSeat oppId.idx
                | pp => pp
            }
          }
          tr.expr.mapObjectPred p
        | _ => p
      let filter : ObjectFilter := { rawFilter with pred := resolveTargetSeats rawFilter.pred }
      let tgts := (resolveLiveObjects g env tgtObjExpr).filter (·.isOnBattlefield)
      tgts.foldl (fun g tgt =>
        (g.createEffect (.gameRule (.mustAttackObject ctx.controller filter tgt.id) dur) (cause := some cause)).logMsg
          s!"Matching creatures attack {g.name tgt} if able") g
    | .youChooseBlockers =>
      (g.createEffect (.gameRule (.youChooseBlockers ctx.controller) dur) (cause := some cause)).logMsg
        s!"{g.playerName ctx.controller} chooses which creatures block this combat and how those creatures block"
    | .attackNearestOpponent dirStep =>
      let dirRight := ((env.stepOutcome? dirStep).bind (·.chosenDirectionRight?)).getD false
      (g.createEffect (.gameRule (.attackNearestOpponent dirRight) dur) (cause := some cause)).logMsg
        s!"Each player may attack only the nearest opponent to the {if dirRight then "right" else "left"} and planeswalkers controlled by that opponent"
    | _ => g
  | .game gr =>
    match gr with
    | .legendRuleDisabled who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.legendRuleOffThisTurn p) (cause := some cause)).logMsg
          s!"The legend rule doesn't apply to permanents {g.playerName p} controls this turn") g
    | .cantBeRegenerated subj =>
      let live : Array GameObject :=
        match subj with
        | .self =>
          let selfLive := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
          if !selfLive.isEmpty then selfLive
          else (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
        | .matching filter =>
          (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
      live.foldl (fun g o =>
        (g.createEffect (.gameRule (.cantBeRegenerated o.id) dur) (cause := some cause)).logMsg
          s!"{g.name o} can't be regenerated") g
    | .cantActivateAbilitiesOf subj unlessMana _ =>
      let live : Array GameObject :=
        match subj with
        | .self =>
          let selfLive := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
          if !selfLive.isEmpty then selfLive
          else (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
        | .matching filter =>
          (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
      live.foldl (fun g o =>
        let suffix := if unlessMana then " unless they're mana abilities" else ""
        (g.createEffect (.gameRule (.cantActivateAbilitiesOf o.id unlessMana) dur) (cause := some cause)).logMsg
          s!"{g.name o}'s activated abilities can't be activated{suffix}") g
    | .damageCantBePrevented combatOnly sourcePred? =>
      let (srcId?, sp?) : Option ObjectId × Option (PlayerId × ObjectPred) :=
        match sourcePred? with
        | none => (none, none)
        | some (.sameAs .this) => (ctx.sourceId, none)
        | some (.sameAs (.target idx)) =>
          match ctx.targets[idx]? with
          | some (.permanent tid) | some (.card tid) => (some tid, none)
          | _ => (none, some (ctx.controller, .sameAs (.target idx)))
        | some pred => (none, some (ctx.controller, pred))
      (g.createEffect (.gameRule (.damageCantBePrevented combatOnly srcId? sp?) dur) (cause := some cause)).logMsg
        (if combatOnly then "Combat damage can't be prevented" else "Damage can't be prevented")
    | .cantHaveKeywords sc kws =>
      (g.createEffect (.gameRule (.cantHaveKeywords ctx.controller sc kws) dur) (cause := some cause)).logMsg
        s!"Matching permanents can't have {KeywordAbility.joinedAnd kws}"
    | .cantTransform subj =>
      let live : Array GameObject :=
        match subj with
        | .self =>
          let selfLive := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
          if !selfLive.isEmpty then selfLive
          else (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
        | .matching filter =>
          (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
      live.foldl (fun g o =>
        (g.createEffect (.gameRule (.cantTransform o.id) dur) (cause := some cause)).logMsg
          s!"{g.name o} can't transform") g
    | .cantPhaseIn sc =>
      -- Include phased-out battlefield permanents (e.g., *The Doctor's Childhood Barn*
      -- phases targets out before installing `"They can't phase in for as long as ..."`).
      let ids : Array ObjectId :=
        match sc.pred with
        | .sameAs (.target slot) =>
          let slotTs := ctx.targetSlots[slot]?.getD #[]
          let ts := if !slotTs.isEmpty then slotTs else if slot == 0 then ctx.targets else #[]
          ts.filterMap fun
            | .permanent oid =>
              (g.findObject? oid).bind fun o =>
                if o.zone == .battlefield then some o.id else none
            | _ => none
        | .sameAs (.stepVar v) =>
          ((env.stepOutcome? v).map (·.objects) |>.getD #[]).filter fun oid =>
            (g.findObject? oid).any (·.zone == .battlefield)
        | .sameAs .this =>
          (ctx.sourceId.bind g.findObject?).toArray.filterMap fun o =>
            if o.zone == .battlefield then some o.id else none
        | _ =>
          (g.objects.filter fun o =>
            o.zone == .battlefield &&
              EvalExpr.evalObjectPred g env (.live o) sc.pred).map (·.id)
      ids.foldl (fun g oid =>
        let nm := ((g.findObject? oid).map g.name).getD "permanent"
        (g.createEffect (.gameRule (.cantPhaseIn oid) dur) (cause := some cause)).logMsg
          s!"{nm} can't phase in") g
    | .blankPlanarDieIsChaos =>
      (g.createEffect (.gameRule .blankPlanarDieIsChaos dur) (cause := some cause)).logMsg
        "Whenever a player rolls the planar die and gets a blank roll, treat it as though they rolled chaos"
    | _ => g
  | .costMod target mod nextOnly =>
    match target, mod with
    | .spells who pred _ _ _, .reduceGeneric amtExpr =>
      let n := (EvalExpr.evalValue g env amtExpr).toNat
      let pids := EvalExpr.evalPlayerFilter g env who
      if nextOnly then
        if n == 0 then g
        else
          pids.foldl (fun g p =>
            g.createEffect (.playerRule p (.nextSpellCostLess pred n) dur) (cause := some cause)) g
      else
        match pred with
        | .hasType ty => pids.foldl (fun g p => g.grantTypeCostLessThisTurn p ty n) g
        | .hasSupertype sup => pids.foldl (fun g p => g.grantSupertypeCostLessThisTurn p sup n) g
        | _ =>
          if n == 0 then g
          else
            pids.foldl (fun g p =>
              g.createEffect (.playerRule p (.spellsCostLess pred n) dur) (cause := some cause)) g
    | .spells who pred _ _ _, .alternativeFree =>
      let chosenTy? :=
        (ctx.sourceId.bind g.findObject? |>.bind (·.status.chosenCardType))
          <|> (ctx.sourceId.bind g.lastKnownBefore? |>.bind (·.chosenCardType))
          <|> (ctx.sourceSnapshot.bind (·.chosenCardType))
      let resolvedPred? : Option ObjectPred :=
        match pred with
        | .isKind .ofChosenCardType => chosenTy?.map ObjectPred.hasType
        | _ => some pred
      match resolvedPred? with
      | none => g
      | some rpred =>
        if pred == .all #[.hasType .creature, .any #[.hasColor (.literal .red), .hasColor (.literal .green)]] then
          (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
            g.createEffect (.pendingFreeRGCreatureThisTurn p) (cause := some cause)) g
        else
          (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
            g.createEffect (.playerRule p (.nextSpellFree rpred) dur) (cause := some cause)) g
    | .spells who pred _ _ _, .alternativeCost cs _ =>
      if nextOnly && cs.items.any (fun | .payLife (.objectStat .manaValue .this) => true | _ => false) then
        (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
          g.createEffect (.playerRule p (.nextSpellPayLifeEqualManaValue pred) dur) (cause := some cause)) g
      else g
    | .spells who .anyObject none none _ none false false none false, .increaseGeneric amtExpr =>
      let n := (EvalExpr.evalValue g env amtExpr).toNat
      if n == 0 then g
      else
        (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
          (g.createEffect (.playerRule p (.spellCostMore n) dur) (cause := some cause)).logMsg
            s!"Spells {g.playerName p} casts cost \{{n}} more to cast") g
    | _, _ => g
  | .trigger tr =>
    match tr with
    | .extraTrigger sc extra none =>
      let live := (resolveLiveObjects g env sc.toExpr).filter (·.isOnBattlefield)
      live.foldl (fun g o =>
        g.createEffect (.gameRule (.extraTrigger o.id extra) dur) (cause := some cause)) g
    | _ => g
  | .playtest pm =>
    match pm with
    | .winnerWinsMatch => g.logMsg "The player who wins this game also wins the match"
    | .allCreaturesAreTokens => g.logMsg "All creatures are tokens"
    | .drawFromAnywhereInLibrary _ => g.logMsg "You may draw cards from anywhere in your library"
    | .toughnessIsLoyalty _ => g.logMsg "Permanents' toughness is their loyalty"
    | .mayFindWhileSearching => g.logMsg "May find this card while searching"
    | .eurogameProductionRule => g.logMsg "Eurogame production rule active"
    | .castAsNamedCard _ _ _ asCard => g.logMsg s!"May cast matching cards as {asCard.name}"
    | .makeAllChoicesFor _ => g.logMsg "You make all choices for matching permanents"
    | .cantBeChosen _ => g.logMsg "Matching permanents can't be chosen"
    | .nameCantBeChosen => g.logMsg "This card's name can't be chosen"
    | .monoAndContinuousArtifacts _ => g.logMsg "Matching artifacts are mono and continuous"
    | .sequentialPhases => g.logMsg "Players take their phases sequentially"

private def applyRuleMod (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (dur : EffectDuration) (rule : RuleModification) (cause : EventCause) : Game :=
  match rule with
  | .all rules =>
    rules.attach.foldl (fun g ⟨r, _⟩ => applyRuleMod g env ctx dur r cause) g
  | _ => applyRuleModLeaf g env ctx dur rule cause
termination_by sizeOf rule

private def domainAllowsExile : TargetDomain → Bool
  | .object zs _ => zs.zones.contains .exile
  | .anyOf ds => ds.attach.any fun ⟨d, _⟩ => domainAllowsExile d
  | _ => false
termination_by d => sizeOf d

private def modAllowsExile : ContinuousModification → Bool
  | .grantActivated abs => abs.any (·.isFromExile)
  | .all ms => ms.attach.any fun ⟨m, _⟩ => modAllowsExile m
  | _ => false
termination_by m => sizeOf m

private def modNonBattlefieldGrant : ContinuousModification → Bool
  | .grantActivated abs => abs.any (·.isFromExile)
  | .grantTriggered _ | .grantStatic _ | .grantKeywords _ => true
  | .all ms => ms.attach.any fun ⟨m, _⟩ => modNonBattlefieldGrant m
  | _ => false
termination_by m => sizeOf m

private def modValidInGraveyard : ContinuousModification → Bool
  | .grantEmbalmEqualManaCost | .grantScavengeEqualManaCost | .grantEncoreEqualManaValue | .grantEncoreEqualManaCost | .grantEscapeEqualManaCost _ => true
  | .grantKeywords ks _ => ks.any (keywordFunctionsInZone .graveyard)
  | .all ms => ms.attach.any fun ⟨m, _⟩ => modValidInGraveyard m
  | _ => false
termination_by m => sizeOf m

private def objExprExileScoped (targetSpec : TargetSpec) : ObjectExpr → Bool
  | .stepObjects _ | .linkedExile _ => true
  | .inZones zs _ => zs.zones.contains .exile
  | .target idx => (targetSpec.slots[idx]?).any (fun s => domainAllowsExile s.domain)
  | .allTargets => targetSpec.slots.any (fun s => domainAllowsExile s.domain)
  | .filter inner _ | .extremum _ _ inner | .diff inner _ => objExprExileScoped targetSpec inner
  | .union es => es.attach.any fun ⟨e, _⟩ => objExprExileScoped targetSpec e
  | _ => false
termination_by e => sizeOf e

def effectDurationStillValid (g : Game) (dur : EffectDuration) : Bool :=
  match dur with
  | .whileSourceOnBattlefield sid | .untilSourceLeaves sid =>
    (g.findObject? sid).any (·.isOnBattlefield)
  | .whileTapped sid =>
    (g.findObject? sid).any (fun o => o.isOnBattlefield && o.status.tapped)
  | .whileAttached att host =>
    (g.findObject? att).any (fun a => a.isOnBattlefield && a.attachedTo == some host) &&
      (g.findObject? host).any (·.isOnBattlefield)
  | .whileControlledBy sid p =>
    g.stillInGame p &&
      (g.findObject? sid).any (fun o =>
        (o.isOnBattlefield && g.controlledBy o p) ||
          (o.zone == .stack && o.controller == some p))
  | .whileSourceHasCounter sid k =>
    (g.findObject? sid).any (fun o => o.isOnBattlefield && o.status.counterCount k > 0)
  | .whilePlayerHasCounter q k =>
    g.stillInGame q && (g.findPlayer? q).any (fun pl => pl.counterCount k > 0)
  | .whilePlayerIsMonarch q =>
    g.stillInGame q && (g.findPlayer? q).any (·.isMonarch)
  | .whileInZone oid z =>
    (g.findObject? oid).any (·.zone == z)
  | .whileEncoded exId crId =>
    (g.findObject? exId).any (fun o => o.zone == .exile && o.encodedOn? == some crId) &&
      (g.findObject? crId).any (·.isOnBattlefield)
  | .whileFaceUp sid =>
    (g.findObject? sid).any (fun o => (o.zone == .command || o.zone == .battlefield) && !o.status.faceDown)
  | _ => true

@[noinline] private def execInstallOneReplacement (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (cause : EventCause) (dur : EffectDuration) (sp : StaticReplacementSpec) : Game :=
  match sp with
  | .exileOnLeaveStack =>
    -- CR 608.2c: A spell exiling itself as part of its resolution (e.g. Teferi's Protection,
    -- Time Stretch) is a one-shot effect that moves it directly from the stack to exile before
    -- CR 608.2n, so graveyard-replacement effects like Buyback (CR 702.27a) and Rebound
    -- (CR 702.88a) never apply.
    match g.resolvingSpell.bind g.findObject? <|> ctx.sourceId.bind g.findObject? with
    | some spell =>
      if spell.zone == .stack then
        if spell.isCopy then
          (g.ceaseToExist spell.id (cause := some (.stateBased .copyOutsideStackOrBf))).logMsg
            s!"The copy of {g.name spell} ceases to exist (CR 704.5e)"
        else
          (g.move spell.id .exile none (verb := some .exile) (actor := some ctx.controller)
            (cause := some cause)).1
            |>.logMsg s!"{g.name spell} is exiled"
      else g.teferiExileSpell
    | none => g.teferiExileSpell
  | .exileInsteadOfDying scope .. =>
    let live := (resolveLiveObjects g env scope.toExpr).filter (·.isOnBattlefield)
    live.foldl (fun g o =>
      (g.createEffect (.exileIfDiesUntilEot o.id) (cause := some cause)).logMsg
        s!"If {g.name o} would die this turn, exile it instead") g
  | .exileInsteadOfGraveyard ownerFilter includeTokens withCtr? _ _ =>
    let owners := (EvalExpr.evalPlayerFilter g env ownerFilter).filter g.stillInGame
    owners.foldl (fun g p =>
      let rspec : ReplacementSpec := {
        id := {
          kind := .exileAllGraveyard
          object := ctx.sourceId
          player := some p
          counterKind := withCtr?
        }
        source := ctx.sourceId
        controller := some ctx.controller
        affectedPlayer := p
        kind := .exileInsteadOfGraveyard none false withCtr? (some p) includeTokens
      }
      (g.createEffect (.replacement rspec dur) (cause := some cause)).logMsg
        s!"If a card would be put into {g.playerName p}'s graveyard from anywhere, exile it instead") g
  | .exileSpellOnResolve spellExpr withCtr? becomesPlotted ctrCount grantSuspend linkToSource =>
    let objs := resolveLiveObjects g env spellExpr
    let linkSrc? :=
      if linkToSource || (!becomesPlotted && withCtr?.isNone && !grantSuspend) then ctx.sourceId else none
    objs.foldl (fun g o =>
      let rspec : ReplacementSpec := {
        id := {
          kind := .exileSpellOnResolve
          object := some o.id
          grantor := ctx.sourceId
          counterKind := withCtr?
        }
        source := ctx.sourceId
        controller := some ctx.controller
        affectedPlayer := o.owner
        kind := .exileSpellOnResolve o.id withCtr? becomesPlotted linkSrc? ctrCount grantSuspend
      }
      g.createEffect (.replacement rspec dur) (cause := some cause)) g
  | .shuffleInsteadOfEnteringFromExile scope =>
    g.createEffect (.gameRule (.shuffleInsteadOfEnteringFromExile ctx.controller scope) dur) (cause := some cause)
  | .planeswalkBecomesChaos =>
    g.createEffect (.gameRule .planeswalkBecomesChaos dur) (cause := some cause)
  | .preventDamageFrom srcPred combatOnly gainLifeCtrl =>
    let isLockedRef : Bool :=
      match srcPred with
      | .sameAs (.target _) | .sameAs (.stepVar _) | .sameAs .this => true
      | _ => false
    if isLockedRef && !gainLifeCtrl then
      let live := resolveLiveObjects g env (.inZones { zones := #[.battlefield, .stack], owner := .any } srcPred)
      live.foldl (fun g o =>
        let pspec : PreventionSpec := {
          id := {
            kind := .preventDamageGrantedBy
            object := some o.id
            grantor := ctx.sourceId
          }
          source := ctx.sourceId
          controller := some ctx.controller
          kind := .preventAllDamageFromSource o.id combatOnly
        }
        g.createEffect (.prevention pspec dur) (cause := some cause)) g
    else
      let pspec : PreventionSpec := {
        id := {
          kind := .preventDamageGrantedBy
          grantor := ctx.sourceId
        }
        source := ctx.sourceId
        controller := some ctx.controller
        kind := .preventAllDamageFromPred srcPred combatOnly ctx.controller gainLifeCtrl
      }
      g.createEffect (.prevention pspec dur) (cause := some cause)
  | .preventDividedDamage slotIdx => Id.run do
    let slotTgts : Array Target :=
      if h : slotIdx < ctx.targetSlots.size then ctx.targetSlots[slotIdx]
      else if slotIdx == 0 then ctx.targets else #[]
    let div := g.resolvingDivision
    let slotSpec? := ctx.targetSpec.slots[slotIdx]?
    let stackSelf := g.resolvingAbility.orElse (fun _ => g.resolvingSpell)
    let mut g := g
    for h : i in [0 : slotTgts.size] do
      let tgt := slotTgts[i]'h.upper
      let share := div[i]?.getD 0
      if share > 0 then
        let legal : Bool :=
          match slotSpec? with
          | some sl => (g.legalTargetsForSlot ctx.controller sl ctx.sourceId stackSelf).contains tgt
          | none =>
            match tgt with
            | .player pid => g.stillInGame pid
            | .permanent tid => (g.findObject? tid).any (·.isOnBattlefield)
            | .card _ => false
        if legal then
          match tgt with
          | .permanent tid =>
            let pspec : PreventionSpec := {
              id := { kind := .preventAllDamageToPermanent, object := some tid, grantor := ctx.sourceId }
              source := ctx.sourceId
              controller := some ctx.controller
              kind := .preventNextDamageToPermanent tid share
            }
            let nm := (g.findObject? tid).map g.name |>.getD "that permanent"
            g := (g.createEffect (.prevention pspec dur) (cause := some cause)).logMsg
              s!"Prevent the next {share} damage that would be dealt to {nm}"
          | .player pid =>
            let pspec : PreventionSpec := {
              id := { kind := .preventAllDamageToPlayer, player := some pid, grantor := ctx.sourceId }
              source := ctx.sourceId
              controller := some ctx.controller
              affectedPlayer := pid
              kind := .preventNextDamageToPlayer pid share
            }
            g := (g.createEffect (.prevention pspec dur) (cause := some cause)).logMsg
              s!"Prevent the next {share} damage that would be dealt to {g.playerName pid}"
          | .card _ => pure ()
    return g
  | .preventDamage _ none _ true _ _ _ false _ _ _ _ | .preventDamageToPlayer _ none true .. => g
  | .preventDamage (.matching filter) none srcPred? false none none true _ _ false _ _ =>
    let pspec : PreventionSpec := {
      id := { kind := .preventDamageDealBack, grantor := ctx.sourceId }
      source := ctx.sourceId
      controller := some ctx.controller
      kind := .preventDamageToMatchingDealBack filter srcPred? ctx.controller true
    }
    g.createEffect (.prevention pspec dur) (cause := some cause)
  | .preventDamage subj none srcPred? combatOnly none none false true none false none false =>
    match subj with
    | .matching filter =>
      let isLockedRef : Bool :=
        match filter.pred with
        | .sameAs (.target _) | .sameAs (.stepVar _) => true
        | _ => false
      if isLockedRef && srcPred?.isNone then
        let live := (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
        live.foldl (fun g o =>
          let pspec : PreventionSpec := {
            id := { kind := .preventAllDamageToPermanent, object := some o.id, grantor := ctx.sourceId }
            source := ctx.sourceId
            controller := some ctx.controller
            kind := .preventAllDamageToPermanent o.id combatOnly
          }
          g.createEffect (.prevention pspec dur) (cause := some cause)) g
      else
        let pspec : PreventionSpec := {
          id := { kind := .preventAllDamageToPermanent, grantor := ctx.sourceId }
          source := ctx.sourceId
          controller := some ctx.controller
          kind := .preventDamageToMatchingDealBack filter srcPred? ctx.controller false combatOnly
        }
        g.createEffect (.prevention pspec dur) (cause := some cause)
    | .self =>
      let live :=
        let selfLive := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
        if !selfLive.isEmpty then selfLive
        else (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
      live.foldl (fun g o =>
        let pspec : PreventionSpec := {
          id := { kind := .preventAllDamageToPermanent, object := some o.id, grantor := ctx.sourceId }
          source := ctx.sourceId
          controller := some ctx.controller
          kind := .preventAllDamageToPermanent o.id combatOnly
        }
        g.createEffect (.prevention pspec dur) (cause := some cause)) g
  | .preventDamage subj none _ false none (some ctrKind) false true none false none false =>
    let live : Array GameObject :=
      match subj with
      | .self =>
        let selfLive := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
        if !selfLive.isEmpty then selfLive
        else (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
      | .matching filter =>
        (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
    live.foldl (fun g o =>
      let pspec : PreventionSpec := {
        id := {
          kind := .preventDamagePutCounters
          object := some o.id
          grantor := ctx.sourceId
          counterKind := some ctrKind
        }
        source := ctx.sourceId
        controller := some ctx.controller
        kind := .preventDamagePutCounters o.id ctrKind
      }
      g.createEffect (.prevention pspec dur) (cause := some cause)) g
  | .preventDamage subj amount? _ combatOnly _ _ _ toPermanentEffect .. =>
    let live : Array GameObject :=
      match subj with
      | .self =>
        let selfLive := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
        if !selfLive.isEmpty then selfLive
        else (resolveLiveObjects g env (.target 0)).filter (·.isOnBattlefield)
      | .matching filter =>
        (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
    match amount? with
    | none =>
      live.foldl (fun g o =>
        if toPermanentEffect then
          let pspec : PreventionSpec := {
            id := {
              kind := .preventAllDamageToPermanent
              object := some o.id
              grantor := ctx.sourceId
            }
            source := ctx.sourceId
            controller := some ctx.controller
            kind := .preventAllDamageToPermanent o.id combatOnly
          }
          g.createEffect (.prevention pspec dur) (cause := some cause)
        else
          match dur with
          | .whileSourceOnBattlefield sid =>
            g.createEffect (.preventDamageWhileSource o.id sid) (cause := some cause)
          | _ =>
            let pspec : PreventionSpec := {
              id := {
                kind := .preventDamageGrantedBy
                object := some o.id
                grantor := ctx.sourceId
              }
              source := ctx.sourceId
              controller := some ctx.controller
              kind := .preventAllDamageFromSource o.id combatOnly
            }
            g.createEffect (.prevention pspec dur) (cause := some cause)) g
    | some amtExpr =>
      let amt := (EvalExpr.evalValue g env amtExpr).toNat
      if amt == 0 then g
      else
        live.foldl (fun g o =>
          let pspec : PreventionSpec := {
            id := {
              kind := .preventAllDamageToPermanent
              object := some o.id
              grantor := ctx.sourceId
            }
            source := ctx.sourceId
            controller := some ctx.controller
            kind := .preventNextDamageToPermanent o.id amt
          }
          g.createEffect (.prevention pspec dur) (cause := some cause)) g
  | .preventDamageToPlayer who amount? _ srcPred? _ dealBack putSrcCtr? nextTimeOnly dealBackToController millEachOpponent noncombatOnly =>
    let chosenSrcId? : Option ObjectId :=
      match srcPred? with
      | some (.sameAs (.stepVar v)) => (resolveObjectIds g env (.stepObjects v))[0]?
      | _ => none
    let effSrcPred? := if chosenSrcId?.isSome then none else srcPred?
    let hasDealBack := dealBack || dealBackToController
    match amount? with
    | none =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        let spec : PreventionSpec :=
          if millEachOpponent then
            { id := { kind := .preventDamageMillEachOpponent, player := some p, grantor := ctx.sourceId }
              source := ctx.sourceId
              controller := some ctx.controller
              affectedPlayer := p
              kind := .preventDamageMillEachOpponent p ctx.controller }
          else if effSrcPred?.isSome || chosenSrcId?.isSome || hasDealBack || putSrcCtr?.isSome || nextTimeOnly then
            { id := {
                kind := if hasDealBack then .preventDamageDealBack else if putSrcCtr?.isSome then .preventDamagePutCounterOnSource else .preventAllDamageToPlayer
                object := chosenSrcId?
                player := some p
                grantor := ctx.sourceId
                counterKind := putSrcCtr? }
              source := ctx.sourceId
              controller := some ctx.controller
              affectedPlayer := p
              kind := .preventDamageToPlayerWith p effSrcPred? hasDealBack putSrcCtr? chosenSrcId? nextTimeOnly dealBackToController noncombatOnly }
          else
            { id := { kind := .preventAllDamageToPlayer, player := some p }
              source := ctx.sourceId
              controller := some ctx.controller
              affectedPlayer := p
              kind := .preventAllDamageToPlayer p noncombatOnly }
        (g.createEffect (.prevention spec dur) (cause := some cause)).logMsg
          s!"Prevent {if nextTimeOnly then "the next" else "all"} damage that would be dealt to {g.playerName p}") g
    | some amtExpr =>
      let amt := (EvalExpr.evalValue g env amtExpr).toNat
      if amt == 0 then g
      else
        (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
          let spec : PreventionSpec := {
            id := { kind := .preventAllDamageToPlayer, player := some p, grantor := ctx.sourceId }
            source := ctx.sourceId
            controller := some ctx.controller
            affectedPlayer := p
            kind := .preventNextDamageToPlayer p amt
          }
          (g.createEffect (.prevention spec dur) (cause := some cause)).logMsg
            s!"Prevent the next {amt} damage that would be dealt to {g.playerName p}") g
  | .redirectDamage fromRec toObj amt? =>
    let rem? : Option Nat := amt?.map fun a => (EvalExpr.evalValue g env a).toNat
    if rem? == some 0 then g
    else
      match (resolveLiveObjects g env toObj).find? (·.isOnBattlefield) with
      | none => g
      | some tgt =>
        let fromId? : Option ObjectId × Bool :=
          match fromRec with
          | .object { pred := .sameAs (.target idx), .. } =>
            match (resolveLiveObjects g env (.target idx)).find? (·.isOnBattlefield) with
            | some srcPerm => (some srcPerm.id, true)
            | none => (none, false)
          | _ => (none, true)
        if !fromId?.2 then g
        else
          let rspec : ReplacementSpec := {
            id := { kind := .redirectDamage, object := some tgt.id, grantor := ctx.sourceId }
            source := ctx.sourceId
            controller := some ctx.controller
            affectedPlayer := ctx.controller
            kind := .redirectDamageToPermanent fromRec tgt.id ctx.controller fromId?.1 rem?
          }
          g.createEffect (.replacement rspec dur) (cause := some cause)
  | .redirectDamageFromSource srcExpr toPlayerExpr combatOnly nextTimeOnly =>
    match (resolveLiveObjects g env srcExpr)[0]?, (EvalExpr.evalPlayer g env toPlayerExpr).find? g.stillInGame with
    | some srcObj, some toP =>
      let rspec : ReplacementSpec := {
        id := { kind := .redirectDamage, object := some srcObj.id, player := some toP, grantor := ctx.sourceId }
        source := ctx.sourceId
        controller := some ctx.controller
        affectedPlayer := toP
        kind := .redirectDamageFromSource srcObj.id toP combatOnly nextTimeOnly
      }
      g.createEffect (.replacement rspec dur) (cause := some cause)
    | _, _ => g
  | .modifyCountersPut scope kind? byPl? addCnt multFactor effOnly _divFactor incPlayers =>
    if addCnt == 0 && multFactor <= 1 then g
    else
      let eid : EffectId := ⟨g.nextEffectId⟩
      let rspec : ReplacementSpec := {
        id := {
          kind := .extraCounterOnPermanents
          object := ctx.sourceId
          player := some ctx.controller
          counterKind := kind?
          effectId := some eid
        }
        source := ctx.sourceId
        controller := some ctx.controller
        affectedPlayer := ctx.controller
        kind := .modifyCountersPut none kind? addCnt multFactor (some scope) byPl? effOnly incPlayers
      }
      g.createEffect (.replacement rspec dur) (cause := some cause)
  | .entersWithCounters subj kind amtExpr _ =>
    let cnt := (EvalExpr.evalValue g env amtExpr).toNat
    if cnt == 0 then g
    else
      let targetId? : Option ObjectId :=
        match subj with
        | .self => ctx.triggerSubjectId.orElse (fun _ => ctx.sourceId)
        | .matching _ => ctx.triggerSubjectId
      let eid : EffectId := ⟨g.nextEffectId⟩
      let rspec : ReplacementSpec := {
        id := {
          kind := .entersWithPlusOneCounters
          object := targetId?
          grantor := ctx.sourceId
          counterKind := some kind
          effectId := some eid
        }
        source := ctx.sourceId
        controller := some ctx.controller
        affectedPlayer := ctx.controller
        kind := .entersWithExtraCounters targetId? kind cnt
      }
      g.createEffect (.replacement rspec dur) (cause := some cause)
  | .preventDamageCreateTokens who combatOnly tokSpec srcObj? nextTimeOnly =>
    let tokCard? := g.resolveTokenPrinted? tokSpec ctx.chosenX env.toStored
      (controller := ctx.controller)
    match tokCard? with
    | none => g
    | some tokCard =>
      match srcObj? with
      | some sExpr =>
        let srcIds := resolveObjectIds g env sExpr
        srcIds.foldl (fun g sid =>
          let pspec : PreventionSpec := {
            id := { kind := .preventDamageCreateTokens, object := some sid, grantor := ctx.sourceId }
            source := ctx.sourceId
            controller := some ctx.controller
            affectedPlayer := ctx.controller
            kind := .preventDamageToPlayerCreateTokens none combatOnly ctx.controller tokCard (some sid) nextTimeOnly
          }
          (g.createEffect (.prevention pspec dur) (cause := some cause)).logMsg
            s!"Prevent {if nextTimeOnly then "the next" else "all"} {if combatOnly then "combat " else ""}damage that creature would deal to one or more players and create tokens for each 1 damage prevented") g
      | none =>
        (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
          let pspec : PreventionSpec := {
            id := { kind := .preventDamageCreateTokens, player := some p, grantor := ctx.sourceId }
            source := ctx.sourceId
            controller := some ctx.controller
            affectedPlayer := p
            kind := .preventDamageToPlayerCreateTokens (some p) combatOnly ctx.controller tokCard none nextTimeOnly
          }
          (g.createEffect (.prevention pspec dur) (cause := some cause)).logMsg
            s!"Prevent all {if combatOnly then "combat " else ""}damage that would be dealt to {g.playerName p} and create tokens for each 1 damage prevented") g
  | .preventDamageToPlayerReflexive who _ combatOnly srcPred? nextTimeOnly reflEff =>
    let chosenSrcId? : Option ObjectId :=
      match srcPred? with
      | some (.sameAs (.stepVar v)) => (resolveObjectIds g env (.stepObjects v))[0]?
      | _ => none
    let effSrcPred? := if chosenSrcId?.isSome then none else srcPred?
    (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
      let pspec : PreventionSpec := {
        id := { kind := .preventDamageToPlayerReflexive, object := chosenSrcId?, player := some p, grantor := ctx.sourceId }
        source := ctx.sourceId
        controller := some ctx.controller
        affectedPlayer := p
        kind := .preventDamageToPlayerReflexive p effSrcPred? combatOnly nextTimeOnly ctx.controller reflEff chosenSrcId?
      }
      (g.createEffect (.prevention pspec dur) (cause := some cause)).logMsg
        s!"Prevent {if nextTimeOnly then "the next" else "all"} {if combatOnly then "combat " else ""}damage that would be dealt to {g.playerName p}") g
  | .setSchemeMultiple n =>
    let eid : EffectId := ⟨g.nextEffectId⟩
    let rspec : ReplacementSpec := {
      id := { kind := .setSchemeMultiple, player := some ctx.controller, grantor := ctx.sourceId, effectId := some eid }
      source := ctx.sourceId
      controller := some ctx.controller
      affectedPlayer := ctx.controller
      kind := .setSchemeMultiple ctx.controller n
    }
    (g.createEffect (.replacement rspec dur) (cause := some cause)).logMsg
      s!"The next time {g.playerName ctx.controller} would set a scheme in motion, they set {n} schemes in motion instead"
  | _ => g

@[noinline] private def execInstallApplyReplacement (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (cause : EventCause) (durExpr : DurationExpr) (spec : StaticReplacementSpec) : Game :=
  match EvalExpr.evalDuration g env durExpr with
  | none => g
  | some dur =>
    let flat := spec.flatten
    let hasCombatAll := flat.any fun
      | .preventDamage _ none _ true _ _ _ false _ _ _ _ | .preventDamageToPlayer _ none true .. => true
      | _ => false
    let combatSrcPred? : Option ObjectPred :=
      flat.findSome? fun
        | .preventDamage _ none srcPred? true _ _ _ false _ _ _ _ => srcPred?
        | .preventDamageToPlayer _ none true srcPred? .. => srcPred?
        | _ => none
    let g :=
      if hasCombatAll then
        let isLockedSrc : Bool :=
          match combatSrcPred? with
          | some (.sameAs (.target _)) | some (.sameAs (.stepVar _)) | some (.sameAs .this)
          | some (.sameAs .triggerSubject) | some (.sameAs .attachedHost) => true
          | _ => false
        match combatSrcPred? with
        | some sp =>
          if isLockedSrc then
            let live := resolveLiveObjects g env (.inZones { zones := #[.battlefield, .stack], owner := .any } sp)
            live.foldl (fun g o =>
              let pspec : PreventionSpec := {
                id := { kind := .preventDamageGrantedBy, object := some o.id, grantor := ctx.sourceId }
                source := ctx.sourceId
                controller := some ctx.controller
                kind := .preventAllDamageFromSource o.id true
              }
              (g.createEffect (.prevention pspec dur) (cause := some cause)).logMsg
                s!"Prevent all combat damage that would be dealt by {g.name o}") g
          else
            let pspec : PreventionSpec := {
              id := { kind := .preventAllCombatDamage, grantor := ctx.sourceId }
              source := ctx.sourceId
              controller := some ctx.controller
              kind := .preventAllCombatDamage (some sp) (some ctx.controller)
            }
            (g.createEffect (.prevention pspec dur) (cause := some cause)).logMsg
              "Prevent all combat damage that would be dealt"
        | none =>
          let pspec : PreventionSpec := {
            id := { kind := .preventAllCombatDamage, grantor := ctx.sourceId }
            source := ctx.sourceId
            controller := some ctx.controller
            kind := .preventAllCombatDamage none (some ctx.controller)
          }
          (g.createEffect (.prevention pspec dur) (cause := some cause)).logMsg
            "Prevent all combat damage that would be dealt"
      else g
    flat.foldl (fun g sp => execInstallOneReplacement g env ctx cause dur sp) g

@[noinline] private def registerGenericDelayedTrigger (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (cause : EventCause) (src : Option GameObject) (stepEnv : Array (VarId × StepOutcome))
    (spec : DelayedTriggerSpec) (eff : Effect := spec.effect) : Game :=
  let resolvedDur? := EvalExpr.evalDuration g env spec.duration
  -- CR 513.2 / 603.7b: one-shot "at the beginning of [the/your] next end step"
  -- delayed triggers wait for that next matching end step even across turn boundaries
  -- (e.g. Will Riker on an opponent's turn, or Dr. McCoy's inner return trigger when
  -- the creature died during an end step).
  let isEndStepOneShot : Bool :=
    spec.oneShot && match spec.pattern with | .stepBegins .end _ => true | _ => false
  let expiry : DelayedTriggerExpiry :=
    if isEndStepOneShot then .indefinite
    else
      match resolvedDur? with
      | some .untilEndOfTurn => .untilEndOfTurn
      | some (.untilNextTurnOf q) => .untilNextTurnOf q
      | some (.whilePlayerHasCounter q k) => .whilePlayerHasCounter q k
      | some (.whilePlayerIsMonarch q) => .whilePlayerIsMonarch q
      | _ =>
        match spec.duration with
        | .untilEndOfTurn => .untilEndOfTurn
        | .untilNextTurnOf pe =>
          match (EvalExpr.evalPlayer g env pe)[0]? with
          | some q => .untilNextTurnOf q
          | none => .indefinite
        | .whilePlayerHasCounter pe k =>
          match (EvalExpr.evalPlayer g env pe)[0]? with
          | some q => .whilePlayerHasCounter q k
          | none => .indefinite
        | .whilePlayerIsMonarch pe =>
          match (EvalExpr.evalPlayer g env pe)[0]? with
          | some q => .whilePlayerIsMonarch q
          | none => .indefinite
        | _ => .indefinite
  let isWhilePlayerCond : Bool :=
    match spec.duration with
    | .whilePlayerHasCounter _ _ | .whilePlayerIsMonarch _ => true
    | _ => false
  let activeNow : Bool :=
    match expiry with
    | .whilePlayerHasCounter q k => g.stillInGame q && (g.findPlayer? q).any (fun pl => pl.counterCount k > 0)
    | .whilePlayerIsMonarch q => g.stillInGame q && (g.findPlayer? q).any (·.isMonarch)
    | _ => !isWhilePlayerCond
  if !activeNow then g
  else
  let resolveOuterPlayerPred : PlayerPred → PlayerPred
    | .matchesExpr (pe@(.triggerPlayer _)) =>
      match (EvalExpr.evalPlayer g env pe)[0]? with
      | some q => .isSeat q.idx
      | none => .matchesExpr pe
    | .matchesExpr (pe@(.stepPlayers _)) =>
      match (EvalExpr.evalPlayer g env pe)[0]? with
      | some q => .isSeat q.idx
      | none => .matchesExpr pe
    | other => other
  let boundPat := ({ expr := { onPlayerPred := resolveOuterPlayerPred } } : AstTransform).mapTriggerPattern spec.pattern
  -- Step-begins delayed triggers have no `triggerSubject` of their own when they fire;
  -- capture the outer trigger's subject (following CR 400.7 zone change to graveyard/exile
  -- when applicable) into a fresh `stepEnv` binding so references like `"return that card"`
  -- resolve to that exact object at the step and fail if it changed zones again.
  let (eff, stepEnv) : Effect × Array (VarId × StepOutcome) :=
    match boundPat, ctx.triggerSubjectId with
    | .stepBegins _ _, some tid =>
      let isCopyTriggerSubj : Bool :=
        match eff.body with
        | .create (.tokens _ _ (.copyOf .triggerSubject _) _) => true
        | _ => false
      let resolvedIds : Array ObjectId :=
        let base := if !ctx.triggerSubjectIds.isEmpty then ctx.triggerSubjectIds else #[tid]
        if isCopyTriggerSubj then
          base
        else
          base.foldl (fun acc id =>
            match g.findObject? id with
            | some o => acc.push o.id
            | none =>
              acc ++ (g.followMovedAllToZone id (fun | .graveyard _ | .exile => true | _ => false)).map (·.id)) #[]
      let freshVar : VarId := ⟨stepEnv.foldl (fun acc (v, _) => max acc (v.idx + 1)) 100⟩
      let tr : AstTransform := {
        expr := {
          onObjectExpr := fun | .triggerSubject => .stepObjects freshVar | o => o
          onObjectRef := fun | .triggerSubject => .stepVar freshVar | r => r
        }
      }
      let eff' := tr.mapEffect eff
      if eff' == eff then (eff, stepEnv)
      else (eff', stepEnv.push (freshVar, { objects := resolvedIds, succeeded := !resolvedIds.isEmpty }))
    | _, _ => (eff, stepEnv)
  -- Capture outer-scope target references (`ObjectExpr.outerTarget s`) into fresh `stepEnv`
  -- variables so delayed triggers that define their own inner target slots (e.g. Swooping
  -- Pteranodon: inner `target land` deals 3 damage to the outer targeted creature) resolve
  -- both their inner target and the previously targeted permanent accurately (CR 603.7 / 400.7).
  let (eff, stepEnv) : Effect × Array (VarId × StepOutcome) := Id.run do
    let mut curEff := eff
    let mut curEnv := stepEnv
    let mut nextIdx : Nat := curEnv.foldl (fun acc (v, _) => max acc (v.idx + 1)) 100
    let maxSlots := max ctx.targetSlots.size (if ctx.targets.isEmpty then 0 else 1)
    for s in [0:maxSlots] do
      let slotTgts : Array Target :=
        if h : s < ctx.targetSlots.size then ctx.targetSlots[s]
        else if s == 0 then ctx.targets else #[]
      let objIds : Array ObjectId := slotTgts.filterMap fun
        | .permanent oid | .card oid => some oid
        | .player _ => none
      let freshVar : VarId := ⟨nextIdx⟩
      let tr : AstTransform := {
        expr := {
          onObjectExpr := fun
            | .outerTarget slot => if slot == s then .stepObjects freshVar else .outerTarget slot
            | o => o
        }
      }
      let mapped := tr.mapEffect curEff
      if mapped != curEff then
        curEff := mapped
        curEnv := curEnv.push (freshVar, { objects := objIds, succeeded := !objIds.isEmpty })
        nextIdx := nextIdx + 1
    return (curEff, curEnv)
  -- Freeze stack/resolution-time stat references in delayed mana-adding triggers
  -- (e.g. Mana Drain: "At the beginning of your next main phase, add an amount of {C}
  -- equal to that spell's mana value", CR 608.2h).
  let eff : Effect :=
    if !eff.targets.isEmpty then eff
    else
      match eff.body with
      | .player (.addMana who mspec) =>
        match mspec.spec with
        | .sequence items =>
          let items' := items.map fun (mt, vExpr) =>
            match vExpr with
            | .objectStat _ (.target _) | .objectBaseStat _ (.target _) | .chosenX =>
              let n := EvalExpr.evalValue g env vExpr
              (mt, ValueExpr.const (if n > 0 then n else 0))
            | _ => (mt, vExpr)
          { eff with body := .player (.addMana who { mspec with spec := .sequence items' }) }
        | _ => eff
      | _ => eff
  g.registerDelayedTrigger {
    controller := ctx.controller
    source := src
    kind := .generic boundPat spec.grouping spec.interveningIf? eff spec.oneShot
      expiry ctx.targets ctx.targetSlots
    cause
    stepEnv
    instruction? := some eff.body
    minTriggerTurn := if spec.afterCurrentTurn then some (g.turnNumber + 1) else none
  }

@[noinline] private def tryInstallCastOrActivateDelayedTrigger (g : Game) (ctx : InterpCtx)
    (cause : EventCause) (src : Option GameObject) (stepEnv : Array (VarId × StepOutcome))
    (spec : DelayedTriggerSpec) : Option Game :=
  match spec.pattern with
  | .youCastInstantOrSorcery =>
    if spec.oneShot && spec.duration == .untilEndOfTurn && spec.interveningIf?.isNone &&
        spec.effect.body == .stack (.copyStackObject .triggerSubject (.const 1) true) then
      some <| g.registerDelayedTrigger {
        controller := ctx.controller, source := src, kind := .copyNextInstantSorceryThisTurn none,
        cause, stepEnv, instruction? := some spec.effect.body }
        |>.logMsg s!"When {g.playerName ctx.controller} next casts an instant or sorcery spell this turn, it is copied"
    else none
  | .castSpell .you pred =>
    if pred == .all #[.any #[.hasType .instant, .hasType .sorcery], .stat .manaValue .le (.objectStat .power .this)] &&
        spec.oneShot && spec.duration == .untilEndOfTurn && spec.interveningIf?.isNone &&
        spec.effect.body == .stack (.copyStackObject .triggerSubject (.const 1) true) then
      let pw := g.sourcePowerAtResolution ctx.sourceId ctx.lastKnownPower
      some <| g.registerDelayedTrigger {
        controller := ctx.controller, source := src,
        kind := .copyNextInstantSorceryThisTurn (some (ctx.sourceId, pw)),
        cause, stepEnv, instruction? := some spec.effect.body }
        |>.logMsg s!"The next instant or sorcery with mana value {pw} or less will be copied"
    else none
  | .activateAbility .you pred .manaAbility _ _ _ _ _ _ =>
    if pred == .all #[.hasSubtype (.literal .mountain), .controlledBy .you] &&
        !spec.oneShot && spec.duration == .untilEndOfTurn &&
        spec.interveningIf?.isNone &&
        spec.effect.body == .player (.addMana .you { spec := .sequence #[(.colored .red, .const 1)] }) then
      some <| g.createEffect (.mountainExtraRedThisTurn ctx.controller 1) (cause := some cause)
        |>.logMsg s!"Until end of turn, whenever {g.playerName ctx.controller} taps a Mountain for mana, add an additional \{R}"
    else none
  | _ => none

@[noinline] private def execInstallCreateDelayedTrigger (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (cause : EventCause) (spec : DelayedTriggerSpec) : Game :=
  let src := ctx.sourceId.bind g.damageSourceById?
  let stepEnv := g.currentStepEnv
  let fallback (g : Game) (eff : Effect := spec.effect) : Game :=
    registerGenericDelayedTrigger g env ctx cause src stepEnv spec eff
  match tryInstallCastOrActivateDelayedTrigger g ctx cause src stepEnv spec with
  | some g' => g'
  | none =>
  match spec.pattern with
  | .stepEachUpkeep =>
    match spec.effect.body with
    | .create (.tokens who cntExpr tokSpec mods) =>
      if tokSpec == .birdSoldier && spec.interveningIf?.isNone && spec.oneShot && who == .you then
        let count := (EvalExpr.evalValue g env cntExpr).toNat
        let eff := { spec.effect with body := .create (.tokens who (.const (Int.ofNat count)) .birdSoldier mods) }
        if count == 0 then g
        else
          g.registerDelayedTrigger {
            controller := ctx.controller, source := src, kind := .atNextStep .upkeep eff,
            cause, stepEnv, instruction? := some eff.body }
            |>.logMsg s!"At the beginning of the next upkeep, {count} Bird Soldier token(s) will be created"
      else fallback g
    | _ => fallback g
  | .stepEachEndStep =>
    let (eff, stepEnv') : Effect × Array (VarId × StepOutcome) :=
      match spec.effect.body with
      | .player (.inspectLibrary ispec) =>
        match ispec.source with
        | .revealUntil who pred cntExpr exileWhile =>
          let count := (EvalExpr.evalValue g env cntExpr).toNat
          ({ spec.effect with
            body := .player (.inspectLibrary {
              ispec with source := .revealUntil who pred (.const (Int.ofNat count)) exileWhile }) }, stepEnv)
        | _ => (spec.effect, stepEnv)
      | .moveZone obj dest verb mods =>
        let mods' :=
          if mods.enterCounters.isEmpty then mods
          else
            let frozen := mods.enterCounters.map fun (k, vExpr) =>
              let v := EvalExpr.evalValue g env vExpr
              (k, ValueExpr.const (if v > 0 then v else 0))
            { mods with enterCounters := frozen }
        let (obj', stepEnv1) :=
          if obj == .this then
            match ctx.sourceId with
            | some sid =>
              if (g.findObject? sid).isNone then
                let followed := (g.followMovedAllToZone sid (fun | .graveyard _ | .exile => true | _ => false)).map (·.id)
                let freshVar : VarId := ⟨stepEnv.foldl (fun acc (v, _) => max acc (v.idx + 1)) 100⟩
                (.stepObjects freshVar, stepEnv.push (freshVar, { objects := followed, succeeded := !followed.isEmpty }))
              else (obj, stepEnv)
            | none => (obj, stepEnv)
          else (obj, stepEnv)
        ({ spec.effect with body := .moveZone obj' dest verb mods' }, stepEnv1)
      | _ => (spec.effect, stepEnv)
    registerGenericDelayedTrigger g env ctx cause src stepEnv' spec eff
  | .youAttack =>
    if spec.interveningIf?.isNone && !spec.oneShot && spec.duration == .untilEndOfTurn &&
        ctx.targets.isEmpty then
      g.registerDelayedTrigger {
        controller := ctx.controller, source := src, kind := .onAttackThisTurn spec.effect,
        cause, stepEnv, instruction? := some spec.effect.body }
    else fallback g
  | .damageDealt (.sameAs .this) .. =>
    match ctx.sourceId with
    | some sid =>
      let trigAb : TriggeredAbility := {
        word := .whenever
        pattern := spec.pattern
        grouping := spec.grouping
        interveningIf? := spec.interveningIf?
        effect := spec.effect
      }
      let dur := (EvalExpr.evalDuration g env spec.duration).getD .untilEndOfTurn
      (g.createEffect (.layered (.objects #[sid]) (.abilities { triggeredAbilities := #[trigAb] } .none) dur)
        (cause := some cause)).logMsg s!"{g.effectSourceName ctx.sourceId} gains a triggered ability"
    | none => fallback g
  | .stepBegins .endOfCombat (.player .any) =>
    if spec.oneShot && spec.interveningIf?.isNone then
      match spec.effect.body with
      | .moveZone objsExpr .graveyard .sacrifice mods =>
        if mods.choice?.isNone then
          let ids := resolveObjectIds g env objsExpr
          ids.foldl (fun acc oid =>
            let obj? := acc.findObject? oid
            acc.registerDelayedTrigger {
              controller := ctx.controller, source := obj?.orElse (fun _ => src),
              kind := .endOfCombatSacrifice oid, cause, stepEnv,
              instruction? := some spec.effect.body }) g
        else fallback g
      | .moveZone objsExpr .exile .exile mods =>
        if mods.choice?.isNone then
          let ids := resolveObjectIds g env objsExpr
          ids.foldl (fun acc oid =>
            let obj? := acc.findObject? oid
            acc.registerDelayedTrigger {
              controller := ctx.controller, source := obj?.orElse (fun _ => src),
              kind := .endOfCombatExile oid, cause, stepEnv,
              instruction? := some spec.effect.body }) g
        else fallback g
      | _ => fallback g
    else fallback g
  | _ =>
    fallback g

@[noinline] private def execInstallEffectNonContinuous (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (cause : EventCause) (op : InstallEffectOp) : Game :=
  match op with
  | .applyContinuous .. => g
  | .applyRule durExpr rule =>
    match EvalExpr.evalDuration g env durExpr with
    | none => g
    | some dur =>
      if !effectDurationStillValid g dur then g
      else applyRuleMod g env ctx dur rule cause
  | .applyReplacement durExpr spec =>
    execInstallApplyReplacement g env ctx cause durExpr spec
  | .createDelayedTrigger spec =>
    execInstallCreateDelayedTrigger g env ctx cause spec

private def twoChosenMutualAttackSlot? (aff : ObjectExpr) (mod : ContinuousModification) :
    Option Nat :=
  match mod with
  | .applyRule (.combat (.attacksEachCombatIfAble .self (some .otherChosenPlayer) none none none false)) =>
    match aff with
    | .inZones zs (.all ps) =>
      if zs == .battlefield then
        match ps.toList with
        | [.hasType .creature, .controlledBy pf] =>
          match pf with
          | { relation := .anyPlayer, pred := .matchesExpr (.target tIdx) } => some tIdx
          | _ => none
        | _ => none
      else none
    | _ => none
  | _ => none

def execInstallEffect (g : Game) (ctx : InterpCtx) (op : InstallEffectOp) :
    Game × Option StepOutcome :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .applyContinuous durExpr affectedExpr mod =>
    let isGainControl := match mod with | .gainControl _ => true | _ => false
    let isPerObjNextUntap := durExpr == .untilControllersNextUntap
    let resolvedDur? :=
      if isPerObjNextUntap then some .indefinite
      else EvalExpr.evalDuration g env durExpr
    match resolvedDur? with
    | none =>
      match mod with
      | .gainControl _ =>
        (g.logMsg s!"{g.effectSourceName ctx.sourceId} has left the battlefield. You won't gain control.",
         some {})
      | _ => (g, none)
    | some dur =>
      if !isPerObjNextUntap && !effectDurationStillValid g dur then
        match mod with
        | .gainControl _ =>
          (g.logMsg s!"{g.effectSourceName ctx.sourceId} has left the battlefield. You won't gain control.",
           some {})
        | _ => (g, none)
      else
        match twoChosenMutualAttackSlot? affectedExpr mod with
        | some tIdx =>
          -- CR 611.2c / 508.1d (The Brothers' War Ch II): dynamic mutual-attack requirement
          -- between the two chosen target players (applies to creatures they later control too;
          -- does nothing if fewer than two legal target players remain).
          let chosenPs := (EvalExpr.evalPlayer g env (.target tIdx)).foldl (fun acc pid =>
            if g.stillInGame pid && !acc.contains pid then acc.push pid else acc) #[]
          if h2 : chosenPs.size = 2 then
            let p1 := chosenPs[0]'(by omega)
            let p2 := chosenPs[1]'(by omega)
            let sc1 : ObjectFilter := {
              zones := .battlefield
              pred := .all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .isSeat p1.idx }]
            }
            let sc2 : ObjectFilter := {
              zones := .battlefield
              pred := .all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .isSeat p2.idx }]
            }
            let g1 := g.createEffect (.gameRule (.mustAttackPlayerScope ctx.controller sc1 p2) dur) (cause := some cause)
            let g2 := g1.createEffect (.gameRule (.mustAttackPlayerScope ctx.controller sc2 p1) dur) (cause := some cause)
            (g2.logMsg s!"Until {g.playerName ctx.controller}'s next turn, each creature {g.playerName p1} and {g.playerName p2} control attacks the other each combat if able",
             some { players := chosenPs, succeeded := true })
          else
            (g, some { players := chosenPs, succeeded := false })
        | none =>
        let exileValid : Bool :=
          modAllowsExile mod ||
            (objExprExileScoped ctx.targetSpec affectedExpr && modNonBattlefieldGrant mod)
        let stackValid : Bool :=
          match mod with
          | .gainControl _ => true
          | .grantKeywords ks _ =>
            ks.any (fun k =>
              k == .simple .sunburst || k == .simple .deathtouch || k == .simple .lifelink ||
              k == .simple (.mechanic .wither) || k == .simple (.mechanic .infect) ||
              k == .simple (.mechanic .rebound) ||
              KeywordAbility.isStackTransferableEtbKeyword k)
          | _ => false
        let graveyardValid : Bool := modValidInGraveyard mod
        let objEligible (o : GameObject) : Bool :=
          o.isOnBattlefield || (exileValid && o.zone == .exile) || (stackValid && o.zone == .stack) ||
            (graveyardValid && o.zone.kind == .graveyard)
        let live :=
          let raw := (resolveLiveObjects g env affectedExpr).filter objEligible
          if !raw.isEmpty then raw
          else if (match affectedExpr with | .triggerSubject => true | _ => false) && ctx.triggerSubjectId.isNone then
            match ctx.sourceId.bind g.findObject? with
            | some o => if objEligible o then #[o] else #[]
            | none => #[]
          else #[]
        if live.isEmpty then
          let g' :=
            if (match affectedExpr with | .this => true | _ => false) then
              if (match mod with | .modifyPT (.const 2) (.const 1) => true | _ => false) &&
                  g.effectSourceName ctx.sourceId == "Daredevil, Man Without Fear" then
                g.logMsg "Daredevil is no longer on the battlefield"
              else g.logMsg "The source is no longer in play"
            else if (match affectedExpr with | .target 0 => true | _ => false) && ctx.targets.isEmpty &&
                (match mod with | .setBasePT (some (.objectStat ..)) _ => true | _ => false) then
              g.logMsg "No target was chosen"
            else g
          (g', if isGainControl then some {} else none)
        else
          match mod with
          | .gainControl newCtrlExpr =>
            let newCtrl? := (EvalExpr.evalPlayer g env newCtrlExpr)[0]?.filter g.stillInGame
            match newCtrl? with
            | none => (g, some {})
            | some _ =>
              let priorCtrls : Array PlayerId :=
                live.foldl (fun acc o =>
                  match g.controllerOf o with
                  | some c => if acc.contains c then acc else acc.push c
                  | none => acc) #[]
              let g' := g.withBatch (some cause) fun g =>
                live.foldl (fun g o =>
                  match g.findObject? o.id with
                  | some cur =>
                    if objEligible cur then applyContinuousModToObj g env ctx cur dur mod cause else g
                  | none => g) g
              (g', some { objects := live.map (·.id), players := priorCtrls, succeeded := true })
          | .exchangeControl otherExpr =>
            let others := (resolveLiveObjects g env otherExpr).filter (·.isOnBattlefield)
            match live[0]?, others[0]?.orElse (fun _ => live[1]?) with
            | some a, some b => (applyExchangeControl g a b dur cause, none)
            | _, _ => (g, none)
          | _ =>
            let batchMod := if live.size > 1 then freezeContinuousModForBatch g env mod else mod
            let g' := g.withBatch (some cause) fun g =>
              live.foldl (fun g o =>
                match g.findObject? o.id with
                | some cur =>
                  let objDur := if isPerObjNextUntap then .untilControllersNextUntap cur.id else dur
                  if objEligible cur then applyContinuousModToObj g env ctx cur objDur batchMod cause else g
                | none => g) g
            (g', some { objects := live.map (·.id), movedCount := live.size, succeeded := !live.isEmpty })
  | other => (execInstallEffectNonContinuous g env ctx cause other, none)

private theorem twoChosenMutualAttackSlot?_modifyPT (aff : ObjectExpr) (pw tw : ValueExpr) :
    twoChosenMutualAttackSlot? aff (.modifyPT pw tw) = none := rfl

private theorem modAllowsExile_modifyPT (pw tw : ValueExpr) :
    modAllowsExile (.modifyPT pw tw) = false := by
  rw [modAllowsExile.eq_def]

private theorem modNonBattlefieldGrant_modifyPT (pw tw : ValueExpr) :
    modNonBattlefieldGrant (.modifyPT pw tw) = false := by
  rw [modNonBattlefieldGrant.eq_def]

private theorem modValidInGraveyard_modifyPT (pw tw : ValueExpr) :
    modValidInGraveyard (.modifyPT pw tw) = false := by
  rw [modValidInGraveyard.eq_def]

private theorem freezeContinuousModForBatch_modifyPT_const (g : Game) (env : EvalEnv)
    (pw tw : Int) :
    freezeContinuousModForBatch g env (.modifyPT (.const pw) (.const tw)) =
      .modifyPT (.const pw) (.const tw) := by
  rw [freezeContinuousModForBatch.eq_def]
  rfl

private theorem applyContinuousModToObj_modifyPT_const_untilEndOfTurn (g : Game) (env : EvalEnv)
    (ctx : InterpCtx) (cur : GameObject) (pw tw : Int) (cause : EventCause) :
    applyContinuousModToObj g env ctx cur .untilEndOfTurn (.modifyPT (.const pw) (.const tw)) cause =
      g.pumpPermanent cur pw tw := by
  rw [applyContinuousModToObj.eq_def]
  rfl

/-- Tier-A contract for `execInstallEffect` on an until-end-of-turn constant P/T modification
targeting `.this` with `(pw, tw) ≠ (2, 1)` (e.g. CR 702.68a Frenzy `+N/+0` or CR 702.108a Prowess
`+1/+1`): resolves `.this` to live phased-in battlefield objects and applies `pumpPermanent cur pw tw`
in a single batch without re-checking the source's abilities (CR 113.7a), or logs
`"The source is no longer in play"` and installs no effect when the source is no longer phased in on
the battlefield (CR 400.7 / 702.26b). -/
theorem execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_this_ne (g : Game)
    (ctx : InterpCtx) (pw tw : Int) (hnotDd : pw ≠ 2 ∨ tw ≠ 1) :
    let live := (resolveLiveObjects g (interpEnv g ctx) .this).filter (·.isOnBattlefield)
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const pw) (.const tw))) =
      if live.isEmpty then
        (g.logMsg "The source is no longer in play", none)
      else
        let g' := g.withBatch (some (interpCause g ctx)) fun g' =>
          live.foldl (fun g' o =>
            match g'.findObject? o.id with
            | some cur => if cur.isOnBattlefield then g'.pumpPermanent cur pw tw else g'
            | none => g') g'
        (g', some { objects := live.map (·.id), movedCount := live.size, succeeded := !live.isEmpty }) := by
  have hne :
      (match ContinuousModification.modifyPT (.const pw) (.const tw) with
       | .modifyPT (.const 2) (.const 1) => true
       | _ => false) = false := by
    split
    next h =>
      injection h with h1 h2
      injection h1 with hpw2
      injection h2 with htw1
      rcases hnotDd with hpw | htw
      · exact absurd hpw2 hpw
      · exact absurd htw1 htw
    next => rfl
  have hnotUntap : (DurationExpr.untilEndOfTurn == DurationExpr.untilControllersNextUntap) = false :=
    by decide
  have hdur : EvalExpr.evalDuration g (interpEnv g ctx) .untilEndOfTurn = some .untilEndOfTurn := rfl
  have hvalid : effectDurationStillValid g .untilEndOfTurn = true := rfl
  have hraw :
      ∀ (xs : Array GameObject), (if !xs.isEmpty then xs else #[]) = xs := by
    intro xs
    by_cases hemp : xs.isEmpty = true
    · simp [Array.isEmpty_iff.mp hemp]
    · simp [hemp]
  unfold execInstallEffect
  simp only [hnotUntap, hdur, hvalid, twoChosenMutualAttackSlot?_modifyPT, modAllowsExile_modifyPT, modNonBattlefieldGrant_modifyPT,
    modValidInGraveyard_modifyPT, freezeContinuousModForBatch_modifyPT_const, hne,
    Bool.and_false, Bool.or_false, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, hraw, ite_self,
    applyContinuousModToObj_modifyPT_const_untilEndOfTurn]

/-- Tier-A contract for `execInstallEffect` on an until-end-of-turn constant P/T modification
targeting `.this` with `tw ≠ 1` (e.g. CR 702.68a Frenzy `+N/+0`). -/
theorem execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_this (g : Game)
    (ctx : InterpCtx) (pw tw : Int) (htw : tw ≠ 1) :
    let live := (resolveLiveObjects g (interpEnv g ctx) .this).filter (·.isOnBattlefield)
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const pw) (.const tw))) =
      if live.isEmpty then
        (g.logMsg "The source is no longer in play", none)
      else
        let g' := g.withBatch (some (interpCause g ctx)) fun g' =>
          live.foldl (fun g' o =>
            match g'.findObject? o.id with
            | some cur => if cur.isOnBattlefield then g'.pumpPermanent cur pw tw else g'
            | none => g') g'
        (g', some { objects := live.map (·.id), movedCount := live.size, succeeded := !live.isEmpty }) :=
  execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_this_ne g ctx pw tw (Or.inr htw)

/-- Tier-A contract for `execInstallEffect` on an until-end-of-turn constant P/T modification
targeting `.triggerSubject` when `ctx.triggerSubjectId.isSome = true` (e.g. CR 702.25a Flanking
`-1 / -1`): resolves `.triggerSubject` to live phased-in battlefield objects and applies
`pumpPermanent cur pw tw` in a single batch without re-checking source or subject abilities
(CR 113.7a / 611.2a,c), or returns `(g, none)` cleanly without falling back to `ctx.sourceId`
when the subject permanent is no longer phased in on the battlefield (CR 400.7 / 702.26b). -/
theorem execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_triggerSubject (g : Game)
    (ctx : InterpCtx) (pw tw : Int) (hsubj : ctx.triggerSubjectId.isSome = true) :
    let live := (resolveLiveObjects g (interpEnv g ctx) .triggerSubject).filter (·.isOnBattlefield)
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .triggerSubject (.modifyPT (.const pw) (.const tw))) =
      if live.isEmpty then
        (g, none)
      else
        let g' := g.withBatch (some (interpCause g ctx)) fun g' =>
          live.foldl (fun g' o =>
            match g'.findObject? o.id with
            | some cur => if cur.isOnBattlefield then g'.pumpPermanent cur pw tw else g'
            | none => g') g'
        (g', some { objects := live.map (·.id), movedCount := live.size, succeeded := !live.isEmpty }) := by
  have hnotUntap : (DurationExpr.untilEndOfTurn == DurationExpr.untilControllersNextUntap) = false :=
    by decide
  have hdur : EvalExpr.evalDuration g (interpEnv g ctx) .untilEndOfTurn = some .untilEndOfTurn := rfl
  have hvalid : effectDurationStillValid g .untilEndOfTurn = true := rfl
  have hnoneFalse : ctx.triggerSubjectId.isNone = false := by
    cases h : ctx.triggerSubjectId with
    | none => simp [h] at hsubj
    | some _ => rfl
  have hraw :
      ∀ (xs : Array GameObject), (if !xs.isEmpty then xs else #[]) = xs := by
    intro xs
    by_cases hemp : xs.isEmpty = true
    · simp [Array.isEmpty_iff.mp hemp]
    · simp [hemp]
  unfold execInstallEffect
  simp only [hnotUntap, hdur, hvalid, hnoneFalse, twoChosenMutualAttackSlot?_modifyPT, modAllowsExile_modifyPT,
    modNonBattlefieldGrant_modifyPT, modValidInGraveyard_modifyPT,
    freezeContinuousModForBatch_modifyPT_const,
    Bool.and_false, Bool.or_false, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, hraw, ite_self,
    applyContinuousModToObj_modifyPT_const_untilEndOfTurn]

private theorem applyContinuousModToObj_modifyPT_untilEndOfTurn (g : Game) (env : EvalEnv)
    (ctx : InterpCtx) (cur : GameObject) (pwExpr twExpr : ValueExpr) (cause : EventCause) :
    applyContinuousModToObj g env ctx cur .untilEndOfTurn (.modifyPT pwExpr twExpr) cause =
      let ops := { EvalExpr.fullOps with candidateView? := some (.live cur) }
      g.pumpPermanent cur (EvalExpr.evalValueWith ops g env pwExpr) (EvalExpr.evalValueWith ops g env twExpr) := by
  rw [applyContinuousModToObj.eq_def]
  rfl

private theorem freezeContinuousModForBatch_modifyPT (g : Game) (env : EvalEnv)
    (pwExpr twExpr : ValueExpr) :
    freezeContinuousModForBatch g env (.modifyPT pwExpr twExpr) =
      .modifyPT (.const (EvalExpr.evalValue g env pwExpr))
        (.const (EvalExpr.evalValue g env twExpr)) := by
  rw [freezeContinuousModForBatch.eq_def]

/-- Tier-A contract for `execInstallEffect` on an until-end-of-turn dynamic P/T modification
targeting `.this` with `(pwExpr, twExpr) ≠ (.const 2, .const 1)` (e.g. CR 702.23a–b Rampage
`+N/+N` per blocker beyond the first): resolves `.this` to live phased-in battlefield objects and
evaluates `pwExpr`/`twExpr` on resolution to apply `pumpPermanent`, or logs
`"The source is no longer in play"` and installs no effect when the source is no longer phased in on
the battlefield (CR 400.7 / 702.26b). -/
theorem execInstallEffect_applyContinuous_modifyPT_untilEndOfTurn_this_expr (g : Game)
    (ctx : InterpCtx) (pwExpr twExpr : ValueExpr)
    (hnotDd : pwExpr ≠ .const 2 ∨ twExpr ≠ .const 1) :
    let env := interpEnv g ctx
    let live := (resolveLiveObjects g env .this).filter (·.isOnBattlefield)
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this (.modifyPT pwExpr twExpr)) =
      if live.isEmpty then
        (g.logMsg "The source is no longer in play", none)
      else
        let g' := g.withBatch (some (interpCause g ctx)) fun g' =>
          live.foldl (fun g' o =>
            match g'.findObject? o.id with
            | some cur =>
              if cur.isOnBattlefield then
                let ops := { EvalExpr.fullOps with candidateView? := some (.live cur) }
                let pw := if live.size > 1 then EvalExpr.evalValue g env pwExpr else EvalExpr.evalValueWith ops g' env pwExpr
                let tw := if live.size > 1 then EvalExpr.evalValue g env twExpr else EvalExpr.evalValueWith ops g' env twExpr
                g'.pumpPermanent cur pw tw
              else g'
            | none => g') g'
        (g', some { objects := live.map (·.id), movedCount := live.size, succeeded := !live.isEmpty }) := by
  have hne :
      (match ContinuousModification.modifyPT pwExpr twExpr with
       | .modifyPT (.const 2) (.const 1) => true
       | _ => false) = false := by
    split
    next h =>
      injection h with h1 h2
      rcases hnotDd with hpw | htw
      · exact absurd h1 hpw
      · exact absurd h2 htw
    next => rfl
  have hnotUntap : (DurationExpr.untilEndOfTurn == DurationExpr.untilControllersNextUntap) = false :=
    by decide
  have hdur : EvalExpr.evalDuration g (interpEnv g ctx) .untilEndOfTurn = some .untilEndOfTurn := rfl
  have hvalid : effectDurationStillValid g .untilEndOfTurn = true := rfl
  have hraw :
      ∀ (xs : Array GameObject), (if !xs.isEmpty then xs else #[]) = xs := by
    intro xs
    by_cases hemp : xs.isEmpty = true
    · simp [Array.isEmpty_iff.mp hemp]
    · simp [hemp]
  unfold execInstallEffect
  simp only [hnotUntap, hdur, hvalid, twoChosenMutualAttackSlot?_modifyPT, modAllowsExile_modifyPT, modNonBattlefieldGrant_modifyPT,
    modValidInGraveyard_modifyPT, freezeContinuousModForBatch_modifyPT, hne,
    Bool.and_false, Bool.or_false, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, hraw]
  by_cases hemp : ((resolveLiveObjects g (interpEnv g ctx) .this).filter (·.isOnBattlefield)).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : ((resolveLiveObjects g (interpEnv g ctx) .this).filter (·.isOnBattlefield)).size > 1
    · simp only [hgt, ↓reduceIte, applyContinuousModToObj_modifyPT_const_untilEndOfTurn]
    · simp only [hgt, ↓reduceIte, applyContinuousModToObj_modifyPT_untilEndOfTurn]

/-- Tier-A contract for `execInstallEffect` on an until-end-of-turn constant P/T modification
targeting a zone-filtered object expression `.inZones zf pred` (e.g. CR 702.91a Battle cry `+1/+0`
to each other attacking creature): resolves `.inZones zf pred` to live phased-in battlefield objects
and applies `pumpPermanent cur pw tw` to each in a single batch (CR 611.2a,c), or cleanly returns
`(g, none)` without installing any continuous effect when no matching permanent exists. -/
theorem execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_inZones (g : Game)
    (ctx : InterpCtx) (zf : ZoneSetSpec) (pred : ObjectPred) (pw tw : Int) :
    let live := (resolveLiveObjects g (interpEnv g ctx) (.inZones zf pred)).filter (·.isOnBattlefield)
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn (.inZones zf pred) (.modifyPT (.const pw) (.const tw))) =
      if live.isEmpty then
        (g, none)
      else
        let g' := g.withBatch (some (interpCause g ctx)) fun g' =>
          live.foldl (fun g' o =>
            match g'.findObject? o.id with
            | some cur => if cur.isOnBattlefield then g'.pumpPermanent cur pw tw else g'
            | none => g') g'
        (g', some { objects := live.map (·.id), movedCount := live.size, succeeded := !live.isEmpty }) := by
  have hnotUntap : (DurationExpr.untilEndOfTurn == DurationExpr.untilControllersNextUntap) = false :=
    by decide
  have hdur : EvalExpr.evalDuration g (interpEnv g ctx) .untilEndOfTurn = some .untilEndOfTurn := rfl
  have hvalid : effectDurationStillValid g .untilEndOfTurn = true := rfl
  have hraw :
      ∀ (xs : Array GameObject), (if !xs.isEmpty then xs else #[]) = xs := by
    intro xs
    by_cases hemp : xs.isEmpty = true
    · simp [Array.isEmpty_iff.mp hemp]
    · simp [hemp]
  unfold execInstallEffect
  simp only [hnotUntap, hdur, hvalid, twoChosenMutualAttackSlot?_modifyPT, modAllowsExile_modifyPT,
    modNonBattlefieldGrant_modifyPT, modValidInGraveyard_modifyPT,
    freezeContinuousModForBatch_modifyPT_const,
    Bool.and_false, Bool.or_false, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, hraw, ite_self,
    applyContinuousModToObj_modifyPT_const_untilEndOfTurn]

end Game
end Mtg.Engine
