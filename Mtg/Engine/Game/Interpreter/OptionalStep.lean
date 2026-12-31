import Mtg.Engine.Game.Interpreter.MoveZone
import Mtg.Engine.Game.Interpreter.Player

/-!
# Interpreter Optional & Unless-Pays Execution (`Game.Interpreter.OptionalStep`)

Executes `.optional` and `.unlessPays` `Instruction` combinators against the
resumable continuation-stack interpreter, keeping `.optional`/`.unlessPays`
handlers off `Mtg.Engine.Card.PrintOracle` (`CostSpec.toNotation` comes from
`Mtg.Engine.Card.CostManaPrint`, reached through `Pumps` on the
`Interpreter.Player` import chain).
-/

namespace Mtg.Engine
namespace Game

@[noinline] private def openOptionalBoolPrompt (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (whoExpr : PlayerExpr) (chooser : PlayerId) (prompt logMsg : String)
    (yesInstr noInstr : Instruction) (costOpt : Option CostSpec := none)
    (maxT : Nat := 1) (defAns : BoolDefault := .decline)
    (guard : BoolChoiceGuard := {}) (useAfterCost : Bool := false)
    (thenIf? : Option Instruction := none) : Game × InterpState :=
  let st1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
  let st2 :=
    match costOpt with
    | some c =>
      if useAfterCost then
        st1.push (.afterOptionalCost whoExpr c yesInstr noInstr g.events.size (maxT - 1))
      else
        st1.push (.onBoolChoice yesInstr noInstr none 1 thenIf?)
    | none => st1.push (.onBoolChoice yesInstr noInstr none 1 thenIf?)
  let isOptOnce := g.resolvingAbilityObject?.any (fun o => o.triggeredAbility.any (·.optionalOnceEachTurn))
  let guard' :=
    if isOptOnce && guard.optionalOnceSource?.isNone then
      { guard with optionalOnceSource? := ctx.sourceId }
    else guard
  let g1 := g.beginResolutionChoice chooser
    (.chooseBool prompt (cost? := costOpt) (maxTimes := maxT)
      (defaultAns := defAns) (sourceId := ctx.sourceId) (guard := guard'))
    logMsg
  (g1, { ctx, queue := #[], pc := 0, stack := st2 })

@[noinline] private def stepInterpOptionalNonManaPicks (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (whoExpr : PlayerExpr) (chooser : PlayerId) (cost : CostSpec)
    (onYes onNo : Instruction) (maxTimes : Nat) (picks : Array CostPick) :
    Game × InterpState :=
  match picks[0]? with
  | none => (g, { ctx, queue, pc, stack })
  | some pick =>
    let restPicks := picks.extract 1 picks.size
    let need := pick.count
    let isSingleDiscardDraw :=
      picks.size == 1 && need == 1 && onNo == .noop && maxTimes == 1 && cost.bindVar?.isNone &&
        chooser == ctx.controller &&
        (match pick with | .custom (.discard _ .hand) => true | _ => false) &&
        (match onYes with | .player (.drawCards .you (.const _)) => true | _ => false)
    if isSingleDiscardDraw then
      let n := match onYes with | .player (.drawCards _ (.const k)) => k.toNat | _ => 1
      (g.beginMayDiscardDraw chooser n, { ctx, queue, pc, stack })
    else
      let cands := g.costPickCandidates chooser ctx.sourceId pick
      if cands.size ≥ need && g.costPicksPayable chooser ctx.sourceId picks then
        let isSacArtOrDisc := cost == CostSpec.sacrificeArtifactOrDiscardCard
        let isOrPick := match pick with | .custom (.or _) => true | _ => false
        let isDiscPick := match pick with | .custom (.discard ..) => true | _ => false
        let stack1 := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
          (.afterOptionalCost whoExpr cost onYes onNo g.events.size (maxTimes - 1))
        let g1 := g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := cands
            prompt := s!"may {pick.phrase}, or decline"
            policy := .costPick pick ctx.sourceId (canDecline := true)
            defaultPick := if isSacArtOrDisc then .agentArtifactOrLastHand else .decline
            action := .payPickThen pick .noop ctx.sourceId restPicks 1
            acceptSacrificeAlias := pick.isBfSacRemoval || isOrPick
            acceptDiscardAlias := isDiscPick || isOrPick
            liveZone? := if pick.isBfSacRemoval && !isOrPick then some .battlefield else none
          })
          s!"{g.playerName chooser} may {pick.phrase}"
        (g1, { ctx, queue := #[], pc := 0, stack := stack1 })
      else if onNo != .noop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else
        (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpOptionalBehold (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (chooser : PlayerId) (sub : CardSubtype) (onYes onNo : Instruction) :
    Game × InterpState :=
  if !g.stillInGame chooser then (g, { ctx, queue, pc, stack })
  else
    let bfMatches := ((g.permanentsOf chooser).filter (fun o => g.hasSubtype o sub)).map (·.id)
    let handMatches := (((g.findPlayer? chooser).map (·.hand)).getD #[]).filter fun id =>
      (g.findObject? id).any fun o => isDiscardableCard o && g.hasSubtype o sub
    let cands := bfMatches ++ handMatches
    if cands.isEmpty then
      let g1 := g.logMsg s!"{g.playerName chooser} does not behold a {sub}"
      if onNo != .noop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g1, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else (g1, { ctx, queue, pc, stack })
    else
      let beholdCause := interpCause g ctx
      let stack1 := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
        (.onObjectsChoice (.beholdQuality chooser sub onYes onNo beholdCause))
      let g1 := g.beginResolutionChoice chooser
        (.chooseObjects {
          candidates := cands
          prompt := s!"may behold a {sub} (choose a {sub} you control or reveal one from your hand), or decline"
          policy := .range 0 1 true
          defaultPick := .first 1
          action := .resumeInterp
        })
        s!"{g.playerName chooser} may behold a {sub}"
      (g1, { ctx, queue := #[], pc := 0, stack := stack1 })

@[noinline] private def stepInterpOptionalForage (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (whoExpr : PlayerExpr) (chooser : PlayerId)
    (onYes onNo : Instruction) (maxTimes : Nat) :
    Game × InterpState :=
  if !g.stillInGame chooser then (g, { ctx, queue, pc, stack })
  else
    let forageCost : CostSpec := CostSpec.ofItem .forage
    let exileForageCost : CostSpec :=
      { items := #[.forage, .exile (.exact 3) .yourGraveyard (.filter .anyObject)] }
    let sacFoodForageCost : CostSpec :=
      { items := #[.forage, .sacrifice (.exact 1) (.filter (.hasSubtype (.literal .food)))] }
    let exilePick : CostPick := .custom (.exile (.exact 3) .yourGraveyard (.filter .anyObject))
    let sacFoodPick : CostPick := .custom (.sacrifice (.exact 1) (.filter (.hasSubtype (.literal .food))))
    let canExile := (g.costPickCandidates chooser ctx.sourceId exilePick).size ≥ 3
    let canSacFood := (g.costPickCandidates chooser ctx.sourceId sacFoodPick).size ≥ 1
    if !canExile && !canSacFood then
      let g1 := g.logMsg s!"{g.playerName chooser} can't forage"
      if onNo != .noop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g1, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else (g1, { ctx, queue, pc, stack })
    else if canExile && !canSacFood then
      stepInterpOptionalNonManaPicks g ctx queue pc stack whoExpr chooser forageCost onYes onNo maxTimes #[exilePick]
    else if !canExile && canSacFood then
      stepInterpOptionalNonManaPicks g ctx queue pc stack whoExpr chooser forageCost onYes onNo maxTimes #[sacFoodPick]
    else
      let branches : Array Instruction := #[
        .optional whoExpr (some exileForageCost) onYes onNo maxTimes,
        .optional whoExpr (some sacFoodForageCost) onYes onNo maxTimes,
        onNo
      ]
      let stack1 := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
        (.chooseBranch branches false)
      let prompt := "may forage: exile three cards from your graveyard (mode 1), sacrifice a Food (mode 2), or decline (mode 3)"
      let g1 := g.beginResolutionChoice chooser
        (.chooseOption (.mode (.interp false "forage" none false 2) #[0, 1, 2] prompt))
        s!"{g.playerName chooser} may forage"
      (g1, { ctx, queue := #[], pc := 0, stack := stack1 })

@[noinline] private def stepInterpOptionalManaCost (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (whoExpr : PlayerExpr) (chooser : PlayerId) (cost : CostSpec) (mc : ManaCost)
    (onYes onNo : Instruction) (maxTimes : Nat) :
    Game × InterpState :=
  if mc.containsX then
    if !g.stillInGame chooser then
      if onNo != .noop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else (g, { ctx, queue, pc, stack })
    else
      let cause := interpCause g ctx
      let stack1 := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
        (.payManaXStep chooser mc onYes onNo cause)
      let g1 := g.beginResolutionChoice chooser
        (.chooseOption (.payManaX mc s!"may pay {mc} (chooseX/mode, or decline)"))
        s!"{g.playerName chooser} may pay {mc}"
      (g1, { ctx, queue := #[], pc := 0, stack := stack1 })
  else
  let isUltron := match onYes with
    | .bind _ (.create (.tokens _ (.const 1) (.copyOf .triggerSubject _) _)) _ => true
    | _ => false
  let ctx :=
    if isUltron && ctx.triggerSubjectId.isNone then
      match ctx.targets[0]? with
      | some (Target.permanent artId) => { ctx with triggerSubjectId := some artId }
      | _ => ctx
    else ctx
  let pureGen := mc.symbols.all fun | .generic _ => true | _ => false
  let isDraw1Gen := pureGen && onYes == .player (.drawCards .you (.const 1))
  let isExtort := mc == { symbols := #[.hybrid .white .black] }
  let isRefl := match onYes with | .queueReflexiveTrigger _ => true | _ => false
  let unlimited := maxTimes == 0
  let effMaxTimes := if unlimited then 999 else maxTimes
  let timesStr :=
    if unlimited then " any number of times"
    else if maxTimes > 1 then s!" up to {maxTimes} times"
    else ""
  let shown := toString mc
  let defAns : BoolDefault :=
    if isUltron then .decline
    else if isDraw1Gen then .payManaForAgent
    else .acceptIfPayable
  let declLog? : Option String :=
    if isRefl then some "The cost isn't paid. The reflexive ability doesn't trigger."
    else if isExtort then some "Extort is not paid"
    else if isUltron then some s!"{g.playerName chooser} doesn't pay {mc}"
    else none
  let prompt :=
    if isExtort then "may pay {W/B} (extort)"
    else if isDraw1Gen then s!"may pay {shown} to draw a card"
    else s!"may pay {shown}{timesStr}"
  let logMsg :=
    if isExtort then s!"{g.playerName chooser} may pay \{W/B} (extort)"
    else if isDraw1Gen then s!"{g.playerName chooser} may pay {shown} to draw a card"
    else s!"{g.playerName chooser} may pay {shown}{timesStr}"
  openOptionalBoolPrompt g ctx queue pc stack whoExpr chooser prompt logMsg onYes onNo
    (some cost) effMaxTimes defAns { declineLog? := declLog? } (useAfterCost := true)

@[noinline] private def stepInterpOptionalLifeCost (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (env : EvalEnv) (whoExpr : PlayerExpr) (chooser : PlayerId)
    (cost : CostSpec) (amtExpr? : Option ValueExpr) (onYes onNo : Instruction)
    (maxTimes : Nat) : Game × InterpState :=
  match amtExpr? with
  | none =>
    if !g.stillInGame chooser then
      if onNo != .noop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else (g, { ctx, queue, pc, stack })
    else
      let maxLife : Nat :=
        if g.playerCantLoseLife chooser then 0
        else
          let life := ((g.findPlayer? chooser).map (·.life)).getD 0
          if life > 0 then life.toNat else 0
      let cause := interpCause g ctx
      let stack1 := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
        (.payAnyLifeStep chooser onYes onNo cause)
      let g1 := g.beginResolutionChoice chooser
        (.chooseOption (.payLifeAmount maxLife s!"may pay any amount of life (0 to {maxLife})"))
        s!"{g.playerName chooser} may pay any amount of life"
      (g1, { ctx, queue := #[], pc := 0, stack := stack1 })
  | some amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    let isKingpin :=
      match onYes with
      | .installEffect (.applyRule .untilEndOfTurn (.combat (.assignCombatDamageByToughness ..))) => true
      | _ => false
    if g.canPayLife chooser n then
      let frozenCost : CostSpec := { cost with items := #[.payLife (.const (Int.ofNat n))] }
      let declLog? : Option String :=
        if isKingpin then some "The Kingpin's cost wasn't paid"
        else some s!"{g.playerName chooser} declines to pay {n} life"
      let logMsg :=
        if isKingpin then s!"You may pay {n} life"
        else s!"{g.playerName chooser} may pay {n} life"
      openOptionalBoolPrompt g ctx queue pc stack whoExpr chooser
        s!"may pay {n} life (accept), or decline" logMsg onYes onNo
        (some frozenCost) maxTimes .decline { declineLog? := declLog? } (useAfterCost := true)
    else
      let g1 := g.logMsg (if isKingpin then "The Kingpin's cost wasn't paid"
        else s!"{g.playerName chooser} declines to pay {n} life")
      if onNo != .noop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g1, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else (g1, { ctx, queue, pc, stack })

@[noinline] private def stepInterpOptionalGeneralCost (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (whoExpr : PlayerExpr) (chooser : PlayerId) (cost : CostSpec)
    (onYes onNo : Instruction) (maxTimes : Nat) : Game × InterpState :=
  let fallbackNo : Game × InterpState :=
    match onNo with
    | .noop => (g, { ctx, queue, pc, stack })
    | _ =>
      let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
      (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
  match cost.items.toList with
  | [.tapSelf] =>
    match ctx.sourceId with
    | some sid =>
      if (g.findObject? sid).any (fun o => o.isOnBattlefield && !o.status.tapped) then
        let srcName := g.effectSourceName (some sid)
        openOptionalBoolPrompt g ctx queue pc stack whoExpr chooser
          s!"may tap {srcName} (accept), or decline"
          s!"{g.playerName chooser} may tap {srcName}" onYes onNo
          (some cost) 1 .decline
          { liveOnBattlefield := #[sid], untappedSource? := some sid } (useAfterCost := true)
      else fallbackNo
    | none => fallbackNo
  | [.untapSelf] =>
    match ctx.sourceId with
    | some sid =>
      if (g.findObject? sid).any g.canUntapSelfForCost then
        let srcName := g.effectSourceName (some sid)
        openOptionalBoolPrompt g ctx queue pc stack whoExpr chooser
          s!"may untap {srcName} (accept), or decline"
          s!"{g.playerName chooser} may untap {srcName}" onYes onNo
          (some cost) 1 .decline
          { liveOnBattlefield := #[sid] } (useAfterCost := true)
      else fallbackNo
    | none => fallbackNo
  | [.exertSelf] =>
    match ctx.sourceId with
    | some sid =>
      if (g.findObject? sid).any (·.isOnBattlefield) then
        let srcName := g.effectSourceName (some sid)
        openOptionalBoolPrompt g ctx queue pc stack whoExpr chooser
          s!"may exert {srcName} (accept), or decline"
          s!"{g.playerName chooser} may exert {srcName}" onYes onNo
          (some cost) 1 .decline
          { liveOnBattlefield := #[sid] } (useAfterCost := true)
      else fallbackNo
    | none => fallbackNo
  | [.removeCounters cnt (some .plusOnePlusOne) .self _ _] =>
    match ctx.sourceId.bind g.findObject? with
    | some src =>
      let need : Nat :=
        match cnt with
        | .count v => max 1 (EvalExpr.evalValue g { controller := chooser, sourceId := ctx.sourceId } v).toNat
        | _ => 1
      if src.isOnBattlefield && src.status.plusOnePlusOne ≥ need then
        let phr := CounterKind.plusOnePlusOne.countersPhrase need
        openOptionalBoolPrompt g ctx queue pc stack whoExpr chooser
          s!"may remove {phr} from {g.name src} (accept), or decline"
          s!"{g.playerName chooser} may remove {phr} from {g.name src}" onYes onNo
          (some cost) 1 .decline
          { liveOnBattlefield := #[src.id], counterOnSource? := some (src.id, .plusOnePlusOne) }
          (useAfterCost := true)
      else fallbackNo
    | none => fallbackNo
  | .exile _ .stack .self :: _ =>
    match g.resolvingSpell.bind g.findObject? with
    | some spell =>
      if spell.zone == .stack && !spell.isCopy &&
          (g.graveyardCardsNamed chooser "Sphinx's Approach").size ≥ 4 then
        openOptionalBoolPrompt g ctx queue pc stack whoExpr chooser
          "may exile Sphinx's Approach and four cards named Sphinx's Approach from your graveyard (accept), or decline"
          s!"{g.playerName chooser} may exile Sphinx's Approach and four cards named Sphinx's Approach"
          onYes onNo (some cost) 1 .accept {} (useAfterCost := true)
      else fallbackNo
    | none => fallbackNo
  | _ =>
    let nonManaPicks? : Option (Array CostPick) :=
      if cost.hasMana then none
      else
        match splitResolutionNonManaCost cost with
        | some (direct, picks) => if direct.isEmpty && !picks.isEmpty then some picks else none
        | none => none
    match nonManaPicks? with
    | some picks =>
      stepInterpOptionalNonManaPicks g ctx queue pc stack whoExpr chooser cost onYes onNo maxTimes picks
    | none =>
      if (!cost.hasMana || onNo != .noop) && !g.canPayResolutionNonManaCost chooser cost ctx.sourceId then
        fallbackNo
      else
        openOptionalBoolPrompt g ctx queue pc stack whoExpr chooser
          s!"may pay {cost.toNotation} (accept), or decline"
          s!"{g.playerName chooser} may pay {cost.toNotation}" onYes onNo
          (some cost) maxTimes .decline {} (useAfterCost := true)

@[noinline] private def stepInterpOptionalPlayerCounterCost (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (env : EvalEnv) (whoExpr : PlayerExpr) (chooser : PlayerId)
    (cost : CostSpec) (cnt : CostCountSpec) (kind : CounterKind)
    (onYes onNo : Instruction) (maxTimes : Nat) : Game × InterpState :=
  let fallbackNo (g0 : Game) : Game × InterpState :=
    if onNo != .noop then
      let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
      (g0, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
    else (g0, { ctx, queue, pc, stack })
  match cnt with
  | .count amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    if g.canPayPlayerCounters chooser kind n then
      let frozenCost : CostSpec := { cost with items := #[.payPlayerCounters (.exact n) kind] }
      let phr := if n == 0 then s!"0 {kind.oracleName} counters" else kind.countersPhrase n
      let declLog? := some s!"{g.playerName chooser} declines to pay {phr}"
      openOptionalBoolPrompt g ctx queue pc stack whoExpr chooser
        s!"may pay {phr} (accept), or decline"
        s!"{g.playerName chooser} may pay {phr}" onYes onNo
        (some frozenCost) maxTimes .decline { declineLog? := declLog? } (useAfterCost := true)
    else
      let phr := kind.countersPhrase n
      fallbackNo (g.logMsg s!"{g.playerName chooser} cannot pay {phr}")
  | .oneOrMore | .anyNumber =>
    if !g.stillInGame chooser then fallbackNo g
    else
      let minAmt : Nat := if cnt == .oneOrMore then 1 else 0
      let maxAmt : Nat := ((g.findPlayer? chooser).map (·.counterCount kind)).getD 0
      if maxAmt < minAmt then
        fallbackNo (g.logMsg s!"{g.playerName chooser} has no {kind.oracleName} counters to pay")
      else
        let cause := interpCause g ctx
        let stack1 := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
          (.payPlayerCountersStep chooser kind minAmt onYes onNo cause)
        let g1 := g.beginResolutionChoice chooser
          (.chooseOption (.payPlayerCounters kind minAmt maxAmt
            s!"may pay {if minAmt == 1 then "one or more" else "any number of"} {kind.oracleName} counters ({minAmt} to {maxAmt}), or decline"))
          s!"{g.playerName chooser} may pay {if minAmt == 1 then "one or more" else "any number of"} {kind.oracleName} counters"
        (g1, { ctx, queue := #[], pc := 0, stack := stack1 })
  | _ =>
    stepInterpOptionalGeneralCost g ctx queue pc stack whoExpr chooser cost onYes onNo maxTimes

@[noinline] private def stepInterpOptionalWithCost (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (env : EvalEnv) (whoExpr : PlayerExpr) (chooser : PlayerId)
    (cost : CostSpec) (onYes onNo : Instruction) (maxTimes : Nat) :
    Game × InterpState :=
  match cost.items.toList with
  | [.behold sub] =>
    stepInterpOptionalBehold g ctx queue pc stack chooser sub onYes onNo
  | [.forage] =>
    stepInterpOptionalForage g ctx queue pc stack whoExpr chooser onYes onNo maxTimes
  | [.forage, subItem] =>
    match optionalCostPickOfItem? subItem with
    | some pick =>
      stepInterpOptionalNonManaPicks g ctx queue pc stack whoExpr chooser (CostSpec.ofItem .forage) onYes onNo maxTimes #[pick]
    | none => (g, { ctx, queue, pc, stack })
  | [.mana mc] =>
    stepInterpOptionalManaCost g ctx queue pc stack whoExpr chooser cost mc onYes onNo maxTimes
  | [.manaBoundedX mc maxExpr] =>
    let maxX : Nat :=
      let v := EvalExpr.evalValue g env maxExpr
      if v < 0 then 0 else v.toNat
    if !g.stillInGame chooser then
      if onNo != .noop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else (g, { ctx, queue, pc, stack })
    else
      let cause := interpCause g ctx
      let stack1 := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
        (.payManaXStep chooser mc onYes onNo cause)
      let g1 := g.beginResolutionChoice chooser
        (.chooseOption (.payManaX mc s!"may pay {mc}, where X ≤ {maxX} (chooseX/mode, or decline)" (maxX? := some maxX)))
        s!"{g.playerName chooser} may pay {mc}, where X ≤ {maxX}"
      (g1, { ctx, queue := #[], pc := 0, stack := stack1 })
  | [.payGenericValue amtExpr] =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    let mc := ManaCost.ofGeneric n
    let resolvedCost : CostSpec := { cost with items := #[.mana mc] }
    stepInterpOptionalManaCost g ctx queue pc stack whoExpr chooser resolvedCost mc onYes onNo maxTimes
  | [.payAnyMana col] =>
    if !g.stillInGame chooser then
      if onNo != .noop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else (g, { ctx, queue, pc, stack })
    else
      let cause := interpCause g ctx
      let sym := ManaSymbol.colored col
      let stack1 := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
        (.payManaXStep chooser ManaCost.empty onYes onNo cause)
      let g1 := g.beginResolutionChoice chooser
        (.chooseOption (.payManaX ManaCost.empty s!"may pay any amount of {sym} (chooseX/mode, or decline)" (anyManaColor? := some col)))
        s!"{g.playerName chooser} may pay any amount of {sym}"
      (g1, { ctx, queue := #[], pc := 0, stack := stack1 })
  | [.tapObjects .anyNumber pred] =>
    let cands :=
      if !g.stillInGame chooser then #[]
      else
        let evalEnv := { env with controller := chooser }
        ((g.permanentsOf chooser).filter fun o =>
          !o.status.tapped && EvalExpr.evalObjectPred g evalEnv (.live o) pred).map (·.id)
    if cands.isEmpty then
      if onNo != .noop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else (g, { ctx, queue, pc, stack })
    else
      let tapCause := interpCause g ctx
      let stack1 := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
        (.onObjectsChoice (.tapAnyNumberForOptional chooser onYes onNo tapCause))
      let g1 := g.beginResolutionChoice chooser
        (.chooseObjects {
          candidates := cands
          prompt := s!"may tap any number of untapped matching permanents (0 to {cands.size}), or decline"
          policy := .range 0 cands.size true
          defaultPick := .first cands.size
          action := .resumeInterp
          liveZone? := some .battlefield
          requireUntapped := true
        })
        s!"{g.playerName chooser} may tap any number of untapped matching permanents"
      (g1, { ctx, queue := #[], pc := 0, stack := stack1 })
  | [.payAnyLife] =>
    stepInterpOptionalLifeCost g ctx queue pc stack env whoExpr chooser cost none onYes onNo maxTimes
  | [.payLife amtExpr] =>
    stepInterpOptionalLifeCost g ctx queue pc stack env whoExpr chooser cost (some amtExpr) onYes onNo maxTimes
  | [.payPlayerCounters cnt kind] =>
    stepInterpOptionalPlayerCounterCost g ctx queue pc stack env whoExpr chooser cost cnt kind onYes onNo maxTimes
  | [.exile (.totalManaValueAtLeast .chosenX) _ _ true] =>
    if !g.stillInGame chooser then
      if onNo != .noop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else (g, { ctx, queue, pc, stack })
    else
      let maxMv : Nat := (((g.findPlayer? chooser).map (·.graveyard)).getD #[]).foldl (fun acc id =>
        match g.findObject? id with
        | some o => if isDiscardableCard o then acc + g.objectManaValue o else acc
        | none => acc) 0
      let cause := interpCause g ctx
      let stack1 := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
        (.ext (.collectEvidenceXStep chooser onYes onNo cause none none))
      let g1 := g.beginResolutionChoice chooser
        (.chooseOption (.collectEvidenceX maxMv s!"may collect evidence X (choose 0 to {maxMv}, or decline)"))
        s!"{g.playerName chooser} may collect evidence X"
      (g1, { ctx, queue := #[], pc := 0, stack := stack1 })
  | [.waterbend amtExpr] =>
    let wbN := (EvalExpr.evalValue g env amtExpr).toNat
    let wbMc := ManaCost.ofGeneric wbN
    let cands := ((g.permanentsOf chooser).filter fun o =>
      !o.status.tapped && (g.isArtifact o || g.isCreature o)).map (·.id)
    let maxTaps := min wbN cands.size
    let wbCause := interpCause g ctx
    let st1 := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
      (.afterOptionalCost whoExpr cost onYes onNo g.events.size (maxTimes - 1))
    let g1 := g.beginResolutionChoice chooser
      (.chooseObjects {
        candidates := cands
        prompt := s!"may waterbend {wbMc} (choose 0 to {maxTaps} untapped artifact(s)/creature(s) to tap and pay remaining mana, or decline)"
        policy := .range 0 maxTaps true
        defaultPick := .decline
        action := .waterbendResolutionTap chooser wbMc maxTaps .noop onNo wbCause
        liveZone? := some .battlefield
        requireUntapped := true
      })
      s!"{g.playerName chooser} may waterbend {wbMc}"
    (g1, { ctx, queue := #[], pc := 0, stack := st1 })
  | _ =>
    stepInterpOptionalGeneralCost g ctx queue pc stack whoExpr chooser cost onYes onNo maxTimes

private def pushHandPutBindCont (g : Game) (ctx : InterpCtx) (stack : Array InterpCont)
    (bindBody? : Option (VarId × Instruction)) (onNo : Instruction) :
    Game × InterpCtx × Array InterpCont :=
  match bindBody?, onNo != .noop with
  | some (v, body), false =>
    let id : EffectId := ⟨max 1 g.nextEffectId⟩
    (g.change (.nextEffectId (id.raw + 1)), { ctx with oneShotEffectId := id },
      stack.push (.bindClose v g.events.size id body none))
  | some (v, body), true =>
    let id : EffectId := ⟨max 1 g.nextEffectId⟩
    (g.change (.nextEffectId (id.raw + 1)), { ctx with oneShotEffectId := id },
      stack.push (.ifStepSucceeded g.events.size id body onNo (some v)))
  | none, true =>
    let id : EffectId := ⟨max 1 g.nextEffectId⟩
    (g.change (.nextEffectId (id.raw + 1)), { ctx with oneShotEffectId := id },
      stack.push (.ifStepSucceeded g.events.size id .noop onNo none))
  | none, false => (g, ctx, stack)

@[noinline] private def stepInterpOptionalHandPut (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (env : EvalEnv) (chooser : PlayerId) (onNo : Instruction)
    (bindBody? : Option (VarId × Instruction)) (pred : ObjectPred) (mods : MoveMods) :
    Game × InterpState :=
  let isArt := pred == .hasType .artifact
  let isLand := pred == .hasType .land
  let isPlainSingleHandPut : Bool :=
    !moveModsHasExtraEnterMods mods &&
      match mods.choice? with
      | none => true
      | some ch =>
        let (lo, hi) := evalInterpCountRange g env ch.count
        lo ≤ 1 && hi == 1 && ch.filter?.isNone && ch.extremeMetric?.isNone &&
          !ch.revealFirst && !ch.invertSelection && !ch.atRandom
  if isPlainSingleHandPut then
    let eligible := (((g.findPlayer? chooser).map (·.hand)).getD #[]).filter fun id =>
      (g.findObject? id).any fun o => isDiscardableCard o && EvalExpr.evalObjectPred g env (.live o) pred
    if eligible.isEmpty then
      if onNo != .noop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else (g, { ctx, queue, pc, stack })
    else
      let stack0 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
      let (g, ctx, stack1) := pushHandPutBindCont g ctx stack0 bindBody? onNo
      let prompt :=
        if isLand && mods.tapped then "may put a land card from your hand onto the battlefield tapped, or decline"
        else if isArt then "may put an artifact card from your hand onto the battlefield, or decline"
        else "may put a matching card from your hand onto the battlefield, or decline"
      let logMsg :=
        if isLand && mods.tapped then s!"{g.playerName chooser} may put a land card from their hand onto the battlefield tapped"
        else if isArt then s!"{g.playerName chooser} may put an artifact card from their hand onto the battlefield"
        else s!"{g.playerName chooser} may put a card from their hand onto the battlefield"
      let g1 := g.beginResolutionChoice chooser
        (.chooseObjects {
          candidates := eligible
          prompt
          policy := .range 0 1 true
          defaultPick := if isArt || (isLand && mods.tapped) then .agentFirst 1 else .decline
          action := .putFromHand (tapped := mods.tapped) (isArtifact := isArt)
          acceptCastAlias := isArt || isLand
          liveZone? := some .hand
        })
        logMsg
      (g1, { ctx, queue := #[], pc := 0, stack := stack1 })
  else
    let handObjs0 := (((g.findPlayer? chooser).map (·.hand)).getD #[]).filterMap fun id =>
      (g.findObject? id).filter fun o => isDiscardableCard o && EvalExpr.evalObjectPred g env (.live o) pred
    let handObjs1 :=
      match mods.choice?.bind (·.filter?) with
      | some fp => handObjs0.filter fun o => EvalExpr.evalObjectPred g env (.live o) fp
      | none => handObjs0
    let handObjs :=
      match mods.choice?.bind (·.extremeMetric?) with
      | some (wantMax, metric) => filterExtremeMetric g handObjs1 wantMax metric
      | none => handObjs1
    let (loRaw, hiRaw) :=
      match mods.choice? with
      | some ch => evalInterpCountRange g env ch.count
      | none => (0, 1)
    let hiEff := min hiRaw handObjs.size
    if handObjs.isEmpty || hiEff == 0 || loRaw > handObjs.size then
      if onNo != .noop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else (g, { ctx, queue, pc, stack })
    else
      let loEff := if loRaw ≤ 1 then 0 else loRaw
      let stack0 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
      let (g, ctx, stack1) := pushHandPutBindCont g ctx stack0 bindBody? onNo
      let moveCause := interpCause g ctx
      let tappedTxt := if mods.tapped then " tapped" else ""
      let cardLabel :=
        if isLand then "land card"
        else if isArt then "artifact card"
        else "matching card"
      let prompt :=
        if hiEff == 1 then
          s!"may put a {cardLabel} from your hand onto the battlefield{tappedTxt}, or decline"
        else if loEff > 0 && loEff == hiEff then
          s!"may put {loEff} {cardLabel}s from your hand onto the battlefield{tappedTxt}, or decline"
        else
          s!"may put up to {hiEff} {cardLabel}(s) from your hand onto the battlefield{tappedTxt}, or decline"
      let logMsg :=
        if hiEff == 1 then
          s!"{g.playerName chooser} may put a {cardLabel} from their hand onto the battlefield{tappedTxt}"
        else
          s!"{g.playerName chooser} may put up to {hiEff} {cardLabel}(s) from their hand onto the battlefield{tappedTxt}"
      let stack2 := stack1.push (.onObjectsChoice
        (.moveObjects (.battlefield .controller) .put { mods with choice? := none } #[] moveCause))
      let g1 := g.beginResolutionChoice chooser
        (.chooseObjects {
          candidates := handObjs.map (·.id)
          prompt
          policy := .range loEff hiEff true
          defaultPick := if loEff == 0 && hiEff == 1 && (isArt || (isLand && mods.tapped)) then .agentFirst 1 else .decline
          action := .resumeInterp
          acceptCastAlias := (isArt || isLand) && hiEff == 1
          liveZone? := some .hand
        })
        logMsg
      (g1, { ctx, queue := #[], pc := 0, stack := stack2 })

@[noinline] private def optionalFallbackSkipMsg? (g : Game) (env : EvalEnv)
    (ctx : InterpCtx) (chooser : PlayerId) (onYes onNo : Instruction) : Option String :=
  match onNo with
  | .noop =>
    match onYes with
    | .seq xs =>
      match xs.toList with
      | [.player (.drawCards .you amtExpr), .player (.drawCards .opponents (.const 1))] =>
        if (EvalExpr.evalValue g env amtExpr).toNat == 0 then
          some s!"{g.playerName chooser} controls no artifacts"
        else none
      | [.player (.drawCards .you (.manaSpent .triggerSubject)), _] =>
        if (EvalExpr.evalValue g env (.manaSpent .triggerSubject)).toNat == 0 then
          some "No mana was spent to cast that spell"
        else none
      | _ => none
    | .moveZone .triggerSubject .exile .exile m
    | .moveZone (.filter .triggerSubject (.inZone .graveyard)) .exile .exile m =>
      if chooser == ctx.controller &&
          m == { grantPlayPerm? := some { duration := .untilEndOfNextTurnOf .you, landsAllowed := true } } then
        let card? := ctx.triggerSubjectId.bind fun id =>
          (g.followMovedToZone? id (fun | .graveyard q => q == chooser | _ => false)).filter isDiscardableCard
        if card?.isNone then
          some (if ctx.triggerSubjectId.isSome then "The discarded card is no longer in your graveyard"
                else "No discarded card is in the graveyard")
        else none
      else none
    | .bind v1 (.moveZone .triggerSubject .exile .exile m) (.stack (.mayCastOrPlay (.stepObjects v2) gp))
    | .bind v1 (.moveZone (.filter .triggerSubject (.inZone .graveyard)) .exile .exile m) (.stack (.mayCastOrPlay (.stepObjects v2) gp)) =>
      if chooser == ctx.controller && v1 == v2 && m == {} &&
          gp == { duration := .untilEndOfNextTurnOf .you, landsAllowed := true } then
        let card? := ctx.triggerSubjectId.bind fun id =>
          (g.followMovedToZone? id (fun | .graveyard q => q == chooser | _ => false)).filter isDiscardableCard
        if card?.isNone then
          some (if ctx.triggerSubjectId.isSome then "The discarded card is no longer in your graveyard"
                else "No discarded card is in the graveyard")
        else none
      else none
    | _ => none
  | _ => none

@[noinline] private def optionalNoCostSkipSilent (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (noIsNoop : Bool) (onYes : Instruction) : Bool :=
  if !noIsNoop then false
  else
    match onYes with
    | .create (.tokens .you cntExpr _ _) =>
      (EvalExpr.evalValue g env cntExpr).toNat == 0
    | .installEffect (.applyContinuous .untilEndOfTurn aff (.setBasePT (some _) (some _))) =>
      !((resolveLiveObjects g env aff)[0]?.any (·.isOnBattlefield))
    | .permanent (.modifyCounters (.moveAll .this none) (.target 0) _) =>
      match ctx.sourceId.bind g.findObject?, (resolveLiveObjects g env (.target 0))[0]? with
      | some src, some tgt => !(src.isOnBattlefield && src.status.hasCounters && tgt.isOnBattlefield)
      | _, _ => true
    | .player (.collectEvidence ceWho (some amtExpr) _) =>
      match (EvalExpr.evalPlayer g env ceWho).find? g.stillInGame with
      | none => true
      | some actor =>
        let minMv := (EvalExpr.evalValue g env amtExpr).toNat
        let pick : CostPick :=
          .custom (.exile (.totalManaValueAtLeast (.const (Int.ofNat minMv)))
            .yourGraveyard (.filter (.isKind .card)) true)
        !g.costPicksPayable actor ctx.sourceId #[pick]
    | .moveZone .this .exile .exile m
    | .bind _ (.moveZone .this .exile .exile m) _ =>
      !hasDirectMoveZoneTargets g env ctx .this .exile .exile m
    | _ => false

@[noinline] private def optionalNoCostDefaultAndGuard (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (chooser : PlayerId) (noIsNoop isDiscardHandSeq isDrawManaSpentSeq hasDrawOppPair : Bool)
    (onYes : Instruction) : BoolDefault × BoolChoiceGuard :=
  let defAns : BoolDefault :=
    if isDrawManaSpentSeq then .accept
    else if isDiscardHandSeq || hasDrawOppPair then .decline
    else
      match onYes with
      | .create (.tokens .you _ _ _)
      | .installEffect (.applyContinuous .untilEndOfTurn _ (.setBasePT (some _) (some _)))
      | .permanent (.modifyCounters (.moveAll .this none) (.target 0) _) =>
        if noIsNoop then .accept else .acceptForAgentUnlessBad
      | .moveZone .triggerSubject .exile .exile _
      | .moveZone (.filter .triggerSubject (.inZone .graveyard)) .exile .exile _
      | .bind _ (.moveZone .triggerSubject .exile .exile _) (.stack (.mayCastOrPlay ..))
      | .bind _ (.moveZone (.filter .triggerSubject (.inZone .graveyard)) .exile .exile _) (.stack (.mayCastOrPlay ..)) =>
        if noIsNoop then .decline else .acceptForAgentUnlessBad
      | .permanent (.modifyCounters (.put ..) .this _) =>
        if !noIsNoop then .decline else .acceptForAgentUnlessBad
      | _ => .acceptForAgentUnlessBad
  let guard : BoolChoiceGuard :=
    if isDiscardHandSeq then
      { declineLog? := some s!"{g.playerName chooser} does not discard their hand" }
    else if !noIsNoop then {}
    else
      match onYes with
      | .installEffect (.applyContinuous .untilEndOfTurn aff (.setBasePT (some _) (some _))) =>
        match (resolveLiveObjects g env aff)[0]? with
        | some o => { liveOnBattlefield := #[o.id] }
        | none => {}
      | .permanent (.modifyCounters (.moveAll .this none) (.target 0) _) =>
        match ctx.sourceId, (resolveLiveObjects g env (.target 0))[0]? with
        | some sid, some tgt => { liveOnBattlefield := #[sid, tgt.id] }
        | _, _ => {}
      | _ => {}
  (defAns, guard)

@[noinline] private def optionalNoCostEffectAndLog (g : Game) (ctx : InterpCtx)
    (chooser : PlayerId) (noIsNoop : Bool) (drawOppPair? : Option (ValueExpr × ValueExpr))
    (onYes onNo : Instruction) : Instruction × Option Instruction × String :=
  let (effYes, effThenIf?) : Instruction × Option Instruction :=
    match drawOppPair? with
    | some (amtExpr, oppAmt) =>
      (.player (.drawCards .you amtExpr), some (.player (.drawCards .opponents oppAmt)))
    | none =>
      match onYes with
      | .permanent (.modifyCounters (.put ..) .this _) =>
        (if !noIsNoop then .ifCond (.exists .this) onYes onNo else onYes, none)
      | _ => (onYes, none)
  let optLog : String :=
    if !noIsNoop then
      s!"{g.playerName chooser} may choose whether to resolve the optional effect"
    else
      match onYes with
      | .moveZone .triggerSubject .exile .exile _
      | .moveZone (.filter .triggerSubject (.inZone .graveyard)) .exile .exile _ =>
        let cName :=
          (ctx.triggerSubjectId.bind g.findObject?).map g.name |>.getD "that card"
        s!"You may exile {cName}"
      | .create (.tokens .you (.const 1) tok _) =>
        if tok == .wall04defender then
          s!"{g.playerName chooser} may create a 0/4 Wall creature token with defender"
        else
          s!"{g.playerName chooser} may choose whether to resolve the optional effect"
      | _ =>
        s!"{g.playerName chooser} may choose whether to resolve the optional effect"
  (effYes, effThenIf?, optLog)

@[noinline] private def stepInterpOptionalNoCostFallback (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (env : EvalEnv) (whoExpr : PlayerExpr) (chooser : PlayerId)
    (onYes onNo : Instruction) : Game × InterpState :=
  if let some msg := optionalFallbackSkipMsg? g env ctx chooser onYes onNo then
    (g.logMsg msg, { ctx, queue, pc, stack })
  else
    let noIsNoop := match onNo with | .noop => true | _ => false
    if optionalNoCostSkipSilent g env ctx noIsNoop onYes then
      (g, { ctx, queue, pc, stack })
    else
      let isDiscardHandSeq : Bool :=
        noIsNoop &&
          match onYes with
          | .bind _ (.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard _) _ => true
          | .seq xs =>
            match xs.toList with
            | [.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard _, _] => true
            | _ => false
          | _ => false
      let drawOppPair? : Option (ValueExpr × ValueExpr) :=
        if !noIsNoop then none
        else
          match onYes with
          | .seq xs =>
            match xs.toList with
            | [.player (.drawCards .you amtExpr), .player (.drawCards .opponents oppAmt)] =>
              some (amtExpr, oppAmt)
            | _ => none
          | _ => none
      let isDrawManaSpentSeq : Bool :=
        noIsNoop &&
          match onYes with
          | .seq xs =>
            match xs.toList with
            | [.player (.drawCards .you (.manaSpent .triggerSubject)), _] => true
            | _ => false
          | _ => false
      let (defAns, guard) :=
        optionalNoCostDefaultAndGuard g env ctx chooser noIsNoop
          isDiscardHandSeq isDrawManaSpentSeq drawOppPair?.isSome onYes
      let (effYes, effThenIf?, optLog) :=
        optionalNoCostEffectAndLog g ctx chooser noIsNoop drawOppPair? onYes onNo
      openOptionalBoolPrompt g ctx queue pc stack whoExpr chooser
        "may choose whether to resolve the optional effect (accept), or decline"
        optLog effYes onNo none 1 defAns guard false effThenIf?

@[noinline] private def matchOptionalTopOrBot (onYes onNo : Instruction) : Bool :=
  match onNo with
  | .moveZone (.target 0) (.library .owner .bottom false) .put _ =>
    match onYes with
    | .moveZone (.target 0) (.library .owner .top false) .put _ => true
    | .seq xs =>
      match xs.toList with
      | [.moveZone (.target 0) (.library .owner .top false) .put _, .damage ..] => true
      | _ => false
    | _ => false
  | _ => false

@[noinline] private def matchOptionalHandPut? (chooser ctrl : PlayerId)
    (onYes : Instruction) : Option (Option (VarId × Instruction) × ObjectPred × MoveMods) :=
  if chooser != ctrl then none
  else
    match onYes with
    | .moveZone (.inZones zs pred) (.battlefield .controller) .put mods =>
      if zs == .yourHand || zs == .handOf .you then some (none, pred, mods) else none
    | .bind v (.moveZone (.inZones zs pred) (.battlefield .controller) .put mods) body =>
      if zs == .yourHand || zs == .handOf .you then some (some (v, body), pred, mods) else none
    | _ => none

@[noinline] private def isOptionalHeroTopExile (onYes : Instruction) : Bool :=
  match onYes with
  | .bind _ (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile { grantPlayPerm? := some _, .. })
      (.ifCond (.exists (.filter (.stepObjects _) (.hasSubtype (.literal sub)))) _ .noop) =>
    sub == CardSubtype.hero
  | _ => false

@[noinline] private def isOptionalPalantirMill (onNo : Instruction) : Bool :=
  match onNo with
  | .bind _ (.moveZone (.topOfLibrary _ (.counterCount (some .influence) .this)) .graveyard .mill _) _ => true
  | _ => false

@[noinline] private def stepInterpOptionalTopOrBot (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (env : EvalEnv) (onYes onNo : Instruction) : Game × InterpState :=
  match (resolveLiveObjects g env (.target 0))[0]? with
  | some o =>
    if o.isOnBattlefield then
      let stack1 := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
        (.chooseBranch #[onYes, onNo] true)
      let g1 := g.beginResolutionChoice o.owner
        (.chooseOption (.mode (.interp true "top" (some o.id) false 1 (some o.owner)) #[0, 1]
          s!"put {g.name o} on top or bottom of your library"))
        s!"{g.playerName o.owner} may put {g.name o} on top of their library"
      (g1, { ctx, queue := #[], pc := 0, stack := stack1 })
    else (g, { ctx, queue, pc, stack })
  | none => (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpOptionalSheHulk (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (env : EvalEnv) (chooser : PlayerId) (onYes : Instruction) : Game × InterpState :=
  if g.loggedSheHulkDealtDamage then
    (g.logMsg "The Sensational She-Hulk already dealt damage this turn. The ability has no effect.",
      { ctx, queue, pc, stack })
  else if let some tgt := ctx.targets[0]? then
    let amt := env.eventAmount
    if amt > 0 then
      let stack1 := ((if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
        (.afterSheHulkDamage chooser g.events.size ctx.sourceId)).push (.onBoolChoice onYes .noop)
      let g1 := g.beginResolutionChoice chooser
        (.chooseBool s!"may have {g.effectSourceName ctx.sourceId} deal {amt} damage (accept), or decline"
          (defaultAns := .decline) (sourceId := ctx.sourceId)
          (guard := {
            liveTarget? := some tgt
            declineLog? := some s!"{g.playerName chooser} declines to have The Sensational She-Hulk deal damage" }))
        s!"{g.playerName chooser} may have {g.effectSourceName ctx.sourceId} deal {amt} damage"
      (g1, { ctx, queue := #[], pc := 0, stack := stack1 })
    else (g, { ctx, queue, pc, stack })
  else (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpOptionalConnive (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (whoExpr : PlayerExpr) (chooser : PlayerId) (onYes onNo : Instruction) :
    Game × InterpState :=
  if !g.stillInGame chooser then (g, { ctx, queue, pc, stack })
  else
    let vid? :=
      (ctx.sourceId.bind fun sid => g.villainConniveTarget? chooser sid ctx.targets)
        |>.orElse (fun _ => ctx.triggerSubjectId)
    match vid? with
    | some vid =>
      let who :=
        match g.findObject? vid with
        | some o => g.name o
        | none => "the Villain"
      let ctx := { ctx with triggerSubjectId := some vid }
      openOptionalBoolPrompt g ctx queue pc stack whoExpr chooser
        s!"may have {who} connive"
        s!"{g.playerName chooser} may have {who} connive (do this only once each turn)"
        onYes onNo none 1 .acceptForAgent
        { optionalOnceSource? := ctx.sourceId
          declineLog? := some s!"{g.playerName chooser} declines to have the Villain connive" }
    | none =>
      if onNo != .noop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpOptionalAttachEquip (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (env : EvalEnv) (chooser : PlayerId) (hostExpr : ObjectExpr) : Game × InterpState :=
  match (resolveLiveObjects g env hostExpr)[0]? with
  | some host =>
    if host.isOnBattlefield then
      let eligible := ((g.permanentsOf chooser).filter fun o =>
        g.isEquipment o && o.attachedTo != some host.id).map (·.id)
      let g1 := g.beginResolutionChoice chooser
        (.chooseObjects {
          candidates := eligible
          prompt := s!"may attach an Equipment to {g.name host}, or decline"
          policy := .range 0 1 true
          defaultPick := .agentCanAttachTo host.id
          action := .attachEquipment host.id ctx.sourceId false
          requiredLiveObject? := some host.id
          liveZone? := some .battlefield
        })
        s!"{g.playerName chooser} may attach an Equipment to {g.name host}"
      (g1, { ctx, queue, pc, stack })
    else (g, { ctx, queue, pc, stack })
  | none => (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpOptionalExileUntilLeaves (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (objs : ObjectExpr) (mods : MoveMods) (ch : MoveChoiceSpec) : Game × InterpState :=
  let hasSource := (ctx.sourceId.bind g.findObject?).any (·.isOnBattlefield)
  if !hasSource then
    (g.logMsg "The source has left the battlefield. Nothing is exiled.", { ctx, queue, pc, stack })
  else
    let count' := match ch.count with | .exact n => .upTo n | c => c
    let mods' := { mods with choice? := some { ch with count := count' } }
    let (g', conts) := execMoveZone g ctx objs .exile .exile mods'
    if !conts.isEmpty then
      let stack1 := (if pc < queue.size then stack.push (.seqRest queue pc) else stack) ++ conts
      (g', { ctx, queue := #[], pc := 0, stack := stack1 })
    else (g', { ctx, queue, pc, stack })

@[noinline] private def stepInterpOptionalNoCost (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (env : EvalEnv) (whoExpr : PlayerExpr) (chooser : PlayerId)
    (onYes onNo : Instruction) : Game × InterpState :=
  if matchOptionalTopOrBot onYes onNo then
    stepInterpOptionalTopOrBot g ctx queue pc stack env onYes onNo
  else if let some (bindBody?, pred, mods) := matchOptionalHandPut? chooser ctx.controller onYes then
    stepInterpOptionalHandPut g ctx queue pc stack env chooser onNo bindBody? pred mods
  else if isOptionalHeroTopExile onYes then
    openOptionalBoolPrompt g ctx queue pc stack whoExpr chooser
      "may exile the top card of your library (accept), or decline"
      "You may exile the top card of your library" onYes onNo
      none 1 .accept { declineLog? := some s!"{g.playerName chooser} doesn't exile the top card" }
  else
    let noIsNoop := match onNo with | .noop => true | _ => false
    match onYes with
    | .player (.drawCards .you (.const 1)) =>
      if isOptionalPalantirMill onNo then
        if !g.stillInGame ctx.controller then (g, { ctx, queue, pc, stack })
        else if !g.stillInGame chooser then
          let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
          (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
        else
          openOptionalBoolPrompt g ctx queue pc stack whoExpr chooser
            s!"may have {g.playerName ctx.controller} draw a card (accept), or decline"
            s!"{g.playerName chooser} may have {g.playerName ctx.controller} draw a card"
            onYes onNo none 1 .decline { subjectPlayer? := some ctx.controller }
      else
        stepInterpOptionalNoCostFallback g ctx queue pc stack env whoExpr chooser onYes onNo
    | .damage (.deal .this (.targetSlot 0) .eventAmount _) =>
      if noIsNoop then stepInterpOptionalSheHulk g ctx queue pc stack env chooser onYes
      else stepInterpOptionalNoCostFallback g ctx queue pc stack env whoExpr chooser onYes onNo
    | .player (.connive .triggerSubject _) =>
      stepInterpOptionalConnive g ctx queue pc stack whoExpr chooser onYes onNo
    | .permanent (.setTapped objExpr true none) =>
      if !noIsNoop &&
          !(resolveLiveObjects g env objExpr).any (fun o =>
            o.isOnBattlefield && !o.status.phasedOut && !o.status.tapped) then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
      else
        stepInterpOptionalNoCostFallback g ctx queue pc stack env whoExpr chooser onYes onNo
    | .permanent (.attach _ hostExpr true) =>
      if noIsNoop then stepInterpOptionalAttachEquip g ctx queue pc stack env chooser hostExpr
      else stepInterpOptionalNoCostFallback g ctx queue pc stack env whoExpr chooser onYes onNo
    | .bind v (.permanent (.attach _ hostExpr true)) body =>
      if noIsNoop then
        let (g1, st1) := stepInterpOptionalAttachEquip g ctx queue pc stack env chooser hostExpr
        if g1.pending != .none then
          let (g2, eid) :=
            if g1.currentResolvingContext?.isSome then
              let id : EffectId := ⟨max 1 g1.nextEffectId⟩
              (g1.change (.nextEffectId (id.raw + 1)), id)
            else (g1, ⟨0⟩)
          let stack1 := if pc < queue.size then st1.stack.push (.seqRest queue pc) else st1.stack
          let guardedBody := Instruction.ifCond (.stepSucceeded v) body .noop
          let st2 := { st1 with
            queue := #[], pc := 0
            stack := stack1.push (.bindClose v g1.events.size eid guardedBody none) }
          (g2, st2)
        else (g1, st1)
      else stepInterpOptionalNoCostFallback g ctx queue pc stack env whoExpr chooser onYes onNo
    | .player (.searchLibrary sp) =>
      if noIsNoop then
        let g1 :=
          if sp.filter == (.all #[.hasSupertype .basic, .hasType .land]) && sp.mods.tapped &&
              (match sp.dest with | .battlefield _ => true | _ => false) then
            let (_, hi) := evalInterpCountRange g env sp.count
            g.offerMaySearchBasics chooser hi
          else
            let (_, hi) := evalInterpCountRange g env sp.count
            if hi > 0 || sp.count == .anyNumber then
              execSearchLibrary g env ctx sp (optional := true) (searcherOverride? := some chooser)
            else g
        (g1, { ctx, queue, pc, stack })
      else stepInterpOptionalNoCostFallback g ctx queue pc stack env whoExpr chooser onYes onNo
    | .player (.inspectLibrary { source := .outsideTheGame _ _, .. }) =>
      if noIsNoop then
        let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[onYes], pc := 0, stack := stack1 })
      else stepInterpOptionalNoCostFallback g ctx queue pc stack env whoExpr chooser onYes onNo
    | .moveZone objs .exile .exile mods@{ exileUntilSourceLeaves := true, choice? := some ch, .. } =>
      if noIsNoop then stepInterpOptionalExileUntilLeaves g ctx queue pc stack objs mods ch
      else stepInterpOptionalNoCostFallback g ctx queue pc stack env whoExpr chooser onYes onNo
    | _ =>
      stepInterpOptionalNoCostFallback g ctx queue pc stack env whoExpr chooser onYes onNo

/-- Execute `Instruction.optional` in the resumable continuation-stack machine. -/
def stepInterpOptional (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (whoExpr : PlayerExpr)
    (cost? : Option CostSpec) (onYes onNo : Instruction) (maxTimes : Nat) :
    Game × InterpState :=
  let env := interpEnv g ctx
  match (EvalExpr.evalPlayer g env whoExpr).find? g.stillInGame with
  | none =>
    match onNo with
    | .noop => (g, { ctx, queue, pc, stack })
    | _ =>
      let stack1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
      (g, { ctx, queue := #[onNo], pc := 0, stack := stack1 })
  | some chooser =>
    match cost? with
    | some cost =>
      stepInterpOptionalWithCost g ctx queue pc stack env whoExpr chooser cost onYes onNo maxTimes
    | none =>
      stepInterpOptionalNoCost g ctx queue pc stack env whoExpr chooser onYes onNo

/-- Execute `Instruction.unlessPays` in the resumable continuation-stack machine. -/
def stepInterpUnlessPays (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (payerExpr : PlayerExpr)
    (cost : CostSpec) (ifUnpaid : Instruction) :
    Game × InterpState := Id.run do
  let mut g := g
  let mut queue := queue
  let mut pc := pc
  let mut stack := stack
  let env := interpEnv g ctx
  let cost : CostSpec :=
    if cost.items.any (fun | .payGenericValue _ => true | _ => false) then
      { cost with
        items := cost.items.map fun
          | .payGenericValue v => .mana (ManaCost.ofGeneric (EvalExpr.evalValue g env v).toNat)
          | other => other }
    else cost
  let costTxt : String :=
    match cost.soleGenericMana? with
    | some n => s!"\{{n}}"
    | none => cost.toNotation
  let openUnlessPays (payer : PlayerId) (prompt logMsg : String)
      (counterTarget? : Option ObjectId)
      (g0 : Game) (q0 : Array Instruction) (pc0 : Nat) (st0 : Array InterpCont) :
      Game × Array Instruction × Nat × Array InterpCont :=
    let waterbendExpr? : Option ValueExpr :=
      cost.items.findSome? fun | .waterbend amt => some amt | _ => none
    match waterbendExpr? with
    | some wbAmtExpr =>
      let wbN := (EvalExpr.evalValue g0 env wbAmtExpr).toNat
      let wbMc := ManaCost.ofGeneric wbN
      let cands := ((g0.permanentsOf payer).filter fun o =>
        !o.status.tapped && (g0.isArtifact o || g0.isCreature o)).map (·.id)
      let maxTaps := min wbN cands.size
      let wbCause := interpCause g0 ctx
      let st1 := (if pc0 < q0.size then st0.push (.seqRest q0 pc0) else st0).push (.unlessPays payer ifUnpaid)
      let g1 := g0.beginResolutionChoice payer
        (.chooseObjects {
          candidates := cands
          prompt := s!"may waterbend {wbMc} (choose 0 to {maxTaps} untapped artifact(s)/creature(s) to tap and pay remaining mana, or decline)"
          policy := .range 0 maxTaps true
          defaultPick := .decline
          action := .waterbendResolutionTap payer wbMc maxTaps .noop ifUnpaid wbCause
          liveZone? := some .battlefield
          requireUntapped := true
        })
        s!"{g0.playerName payer} may waterbend {wbMc}"
      (g1, #[], 0, st1)
    | none =>
    let nonManaPicks? : Option (CostPick × Array CostPick) :=
      if cost.hasMana then none
      else
        match splitResolutionNonManaCost cost with
        | some (direct, picks) => if direct.isEmpty then picks[0]?.map (·, picks) else none
        | none => none
    match nonManaPicks? with
    | some (pick, picks) =>
      let restPicks := picks.extract 1 picks.size
      let cands := g0.costPickCandidates payer ctx.sourceId pick
      if cands.size ≥ pick.count && g0.costPicksPayable payer ctx.sourceId picks then
        let isOrPick := match pick with | .custom (.or _) => true | _ => false
        let isDiscPick := match pick with | .custom (.discard ..) => true | _ => false
        let st1 := (if pc0 < q0.size then st0.push (.seqRest q0 pc0) else st0).push (.unlessPays payer ifUnpaid)
        let g1 := g0.beginResolutionChoice payer
          (.chooseObjects {
            candidates := cands
            prompt := s!"may {pick.phrase}, or decline"
            policy := .costPick pick ctx.sourceId (canDecline := true)
            defaultPick := .agentFirst pick.count
            action := .payPickThen pick .noop ctx.sourceId restPicks 1
            acceptSacrificeAlias := pick.isBfSacRemoval || isOrPick
            acceptDiscardAlias := isDiscPick || isOrPick
            liveZone? := if pick.isBfSacRemoval && !isOrPick then some .battlefield else none
          })
          s!"{g0.playerName payer} may {pick.phrase}"
        (g1, #[], 0, st1)
      else
        let st1 := if pc0 < q0.size then st0.push (.seqRest q0 pc0) else st0
        (g0, #[ifUnpaid], 0, st1)
    | none =>
      if !cost.hasMana && !g0.canPayResolutionNonManaCost payer cost ctx.sourceId then
        let st1 := if pc0 < q0.size then st0.push (.seqRest q0 pc0) else st0
        (g0, #[ifUnpaid], 0, st1)
      else
        let st1 := (if pc0 < q0.size then st0.push (.seqRest q0 pc0) else st0).push (.unlessPays payer ifUnpaid)
        let g1 := g0.beginResolutionChoice payer
          (.chooseBool prompt
            (cost? := some cost) (defaultAns := .payManaForAgent)
            (kind := .interp true counterTarget?))
          logMsg
        (g1, #[], 0, st1)
  if ifUnpaid == Instruction.counter .triggerSubject then
    -- CR 702.21a / BRO ruling 16202: Ward trigger opens `Pending.payWard` against the targeting
    -- stack object, resolving dynamic life-payment amounts (e.g. Phyrexian Fleshgorger's power,
    -- using LKI if it already left the battlefield) at the time the ward ability resolves.
    let rec evalWardCostItem : Nat → CostItem → CostItem
      | 0, ci => ci
      | _ + 1, .payLife ve =>
        match ve with
        | .const _ => .payLife ve
        | _ => .payLife (.const (max 0 (EvalExpr.evalValue g env ve)))
      | fuel + 1, .or chs =>
        .or (chs.map fun c => { c with items := c.items.map (evalWardCostItem fuel) })
      | _ + 1, other => other
    let effCost : CostSpec := { cost with items := cost.items.map (evalWardCostItem 4) }
    let abObj? := g.resolvingAbilityObject?
    let causeId? := abObj?.bind (·.triggerCauseId)
    let payer? :=
      (abObj?.bind (·.triggerCauseController)).orElse (fun _ =>
        causeId?.bind (fun cid => (g.stackEntry? cid).map (·.controller)))
    match causeId?, payer? with
    | some spellId, some payer =>
      match g.findObject? spellId with
      | some o =>
        if o.zone == .stack then
          let who := g.playerName payer
          let costPhrase :=
            match effCost.soleGenericMana? with
            | some n => s!"pay \{{n}}"
            | none =>
              if effCost == CostSpec.sacrificeLegendaryArtifactOrCreature then
                "sacrifice a legendary artifact or creature"
              else
                match effCost.items.toList with
                | [.sacrifice (.count (.const n)) (.filter .anyObject)] =>
                  if n == 1 then "sacrifice a permanent" else s!"sacrifice {n} permanents"
                | [.mana m] => s!"pay {m}"
                | _ => effCost.toInlinePhrase
          let msg := s!"{who} may {costPhrase} or the spell is countered (ward)"
          g := (g.change (.pending (.payWard payer spellId effCost))).logMsg msg
      | none => pure ()
    | _, _ => pure ()
  else if (match ifUnpaid with | .stack (.counterStack (.target 0) ..) => true | _ => false) then
    match (resolveLiveObjects g env (.target 0))[0]? with
    | some spell =>
      if spell.zone == .stack then
        let payer := (g.stackEntry? spell.id).map (·.controller) |>.getD spell.owner
        let (g1, q1, pc1, st1) := openUnlessPays payer
          s!"may pay {costTxt} or {g.name spell} is countered"
          s!"{g.playerName payer} may pay {costTxt} or {g.name spell} is countered"
          (some spell.id) g queue pc stack
        g := g1; queue := q1; pc := pc1; stack := st1
    | none => pure ()
  else if payerExpr == .activePlayer &&
      (match ifUnpaid with
       | .installEffect (.applyRule .untilEndOfTurn (.combat (.cantAttackPlayer _ _ (some _) false))) => true
       | _ => false) then
    if !g.isOnActiveTeam ctx.controller && g.stillInGame g.activePlayer then
      let ap := g.activePlayer
      let (g1, q1, pc1, st1) := openUnlessPays ap
        s!"may pay {costTxt} or your creatures can't attack Jaces {g.playerName ctx.controller} controls this turn"
        s!"{g.playerName ap} may pay {costTxt} or their creatures can't attack Jaces {g.playerName ctx.controller} controls this turn"
        none g queue pc stack
      g := g1; queue := q1; pc := pc1; stack := st1
  else
    match (EvalExpr.evalPlayer g env payerExpr)[0]? with
    | some payer =>
      if g.stillInGame payer then
        let (g1, q1, pc1, st1) := openUnlessPays payer
          s!"may pay {costTxt}"
          s!"{g.playerName payer} may pay {costTxt}"
          none g queue pc stack
        g := g1; queue := q1; pc := pc1; stack := st1
    | none => pure ()
  return (g, { ctx, queue, pc, stack })

/-- Executing `stepInterpOptional` with no optional cost (`cost? = none`, `onNo = .noop`,
`maxTimes = 1`) for a plain `.moveZone (.target slot) (.hand .owner) .returnToHand {}` body
when `whoExpr` evaluates to a live `chooser` opens a `Pending.resolutionChoice chooser (.chooseBool ...)`
prompt with `cost? = none`, `maxTimes = 1`, `defaultAns = .acceptForAgentUnlessBad`,
`kind = .interp`, and `sourceId = ctx.sourceId`, and pushes
`.onBoolChoice (.moveZone (.target slot) (.hand .owner) .returnToHand {}) .noop none 1 none`
onto the continuation stack. -/
theorem stepInterpOptional_noCost_target_returnToHand_live (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (whoExpr : PlayerExpr) (chooser : PlayerId) (slot : Nat)
    (hfind : (EvalExpr.evalPlayer g (interpEnv g ctx) whoExpr).find? g.stillInGame = some chooser) :
    let onYes : Instruction := .moveZone (.target slot) (.hand .owner) .returnToHand {}
    let (g1, st1) := stepInterpOptional g ctx queue pc stack whoExpr none onYes .noop 1
    let baseStack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    st1 = { ctx, queue := #[], pc := 0, stack := baseStack.push (.onBoolChoice onYes .noop none 1 none) } ∧
    (∃ guard, g1.pending = .resolutionChoice chooser
      (.chooseBool "may choose whether to resolve the optional effect (accept), or decline"
        none 1 .acceptForAgentUnlessBad .interp ctx.sourceId guard)) := by
  unfold stepInterpOptional
  dsimp only
  rw [hfind]
  dsimp only
  unfold stepInterpOptionalNoCost matchOptionalTopOrBot matchOptionalHandPut?
    isOptionalHeroTopExile stepInterpOptionalNoCostFallback
    optionalFallbackSkipMsg? optionalNoCostSkipSilent
    optionalNoCostDefaultAndGuard optionalNoCostEffectAndLog openOptionalBoolPrompt
  have hhp : (if (chooser != ctx.controller) = true then none else none :
      Option (Option (VarId × Instruction) × ObjectPred × MoveMods)) = none := by
    split <;> rfl
  simp only [hhp, Bool.false_eq_true, Bool.not_true, Bool.and_false, Bool.false_or,
    Option.isSome_none, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  refine ⟨if g.resolvingAbilityObject?.any (fun o => o.triggeredAbility.any (·.optionalOnceEachTurn)) &&
      (none : Option ObjectId).isNone then { optionalOnceSource? := ctx.sourceId } else {}, ?_⟩
  have hlog : ∀ (g0 : Game) (msg : String), (g0.logMsg msg).pending = g0.pending := by
    intro g0 msg
    unfold Game.logMsg Game.change applyEngineEvent GameEvent.change
      applyChange applyEngineChange Game.pushEvent
    dsimp only
    split <;> rfl
  have hset : ∀ (g0 : Game) (p : Pending), (g0.change (.pending p)).pending = p := by
    intro g0 p
    unfold Game.change applyEngineEvent GameEvent.change
      applyChange applyEngineChange
    rfl
  have hbr : ∀ (g0 : Game) (p : PlayerId) (ch : ResolutionChoice) (msg : String),
      (g0.beginResolutionChoice p ch msg).pending = .resolutionChoice p ch := by
    intro g0 p ch msg
    unfold beginResolutionChoice
    dsimp only
    split
    · split <;> exact hset _ _
    · rw [hlog]
      split <;> exact hset _ _
  exact hbr _ _ _ _

/-- CR 118.12 / CR 608.2d / CR 614.17b / CR 702.123a: Executing `stepInterpOptional` for a
self-counter-placement optional cost `CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)`
(`maxTimes = 1`, `onNo ≠ .noop`) when `whoExpr` resolves to a live `chooser` who cannot pay the
resolution non-mana cost (`canPayResolutionNonManaCost = false`—e.g. permanent left the battlefield,
phased out, or blocked by `cantHaveCountersPutOn`) skips the prompt and queues `#[onNo]` directly
with `g` unchanged. -/
theorem stepInterpOptional_putCountersSelf_unpayable (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (whoExpr : PlayerExpr) (chooser : PlayerId) (n : Nat) (ck : CounterKind)
    (onYes onNo : Instruction)
    (hfind : (EvalExpr.evalPlayer g (interpEnv g ctx) whoExpr).find? g.stillInGame = some chooser)
    (hneNo : onNo ≠ .noop)
    (hcant : g.canPayResolutionNonManaCost chooser
      (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)) ctx.sourceId = false) :
    let cost := CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)
    let baseStack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    stepInterpOptional g ctx queue pc stack whoExpr (some cost) onYes onNo 1 =
      (g, { ctx, queue := #[onNo], pc := 0, stack := baseStack }) := by
  have hhm : (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)).hasMana = false := by
    unfold CostSpec.hasMana CostSpec.mana CostSpec.manaCost CostSpec.ofItem
    rw [← Array.foldl_toList, ← Array.any_toList]
    rfl
  have hsplit : splitResolutionNonManaCost
      (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)) =
      some (#[.putCounters (.const (Int.ofNat n)) ck .self], #[]) := by
    unfold splitResolutionNonManaCost CostSpec.ofItem
    dsimp only [Id.run]
    rw [← Array.forIn_toList]
    rfl
  unfold stepInterpOptional
  dsimp only
  rw [hfind]
  dsimp only
  unfold stepInterpOptionalWithCost stepInterpOptionalGeneralCost
  dsimp only [CostSpec.ofItem] at hhm hsplit hcant ⊢
  simp only [hhm, hsplit, hcant,
    Array.isEmpty_empty, Bool.false_eq_true, Bool.not_false, Bool.true_or, Bool.and_true,
    ↓reduceIte]
  cases onNo with
  | noop => exact absurd rfl hneNo
  | _ => rfl

/-- CR 118.12 / CR 608.2d / CR 702.123a: Executing `stepInterpOptional` for a self-counter-placement
optional cost `CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)` (`maxTimes = 1`,
`onNo ≠ .noop`) when `whoExpr` resolves to a live `chooser` who can pay the resolution non-mana cost
(`canPayResolutionNonManaCost = true`) opens a `Pending.resolutionChoice chooser (.chooseBool ...)`
prompt with `cost? = some cost`, `maxTimes = 1`, `defaultAns = .decline`, `kind = .interp`, and
`sourceId = ctx.sourceId`, and pushes `.afterOptionalCost whoExpr cost onYes onNo g.events.size 0 none 1`
onto the continuation stack. -/
theorem stepInterpOptional_putCountersSelf_payable (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (whoExpr : PlayerExpr) (chooser : PlayerId) (n : Nat) (ck : CounterKind)
    (onYes onNo : Instruction)
    (hfind : (EvalExpr.evalPlayer g (interpEnv g ctx) whoExpr).find? g.stillInGame = some chooser)
    (hcan : g.canPayResolutionNonManaCost chooser
      (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)) ctx.sourceId = true) :
    let cost := CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)
    let (g1, st1) := stepInterpOptional g ctx queue pc stack whoExpr (some cost) onYes onNo 1
    let baseStack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    st1 = { ctx, queue := #[], pc := 0,
            stack := baseStack.push (.afterOptionalCost whoExpr cost onYes onNo g.events.size 0 none 1) } ∧
    (∃ guard, g1.pending = .resolutionChoice chooser
      (.chooseBool s!"may pay {cost.toNotation} (accept), or decline"
        (some cost) 1 .decline .interp ctx.sourceId guard)) := by
  have hhm : (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)).hasMana = false := by
    unfold CostSpec.hasMana CostSpec.mana CostSpec.manaCost CostSpec.ofItem
    rw [← Array.foldl_toList, ← Array.any_toList]
    rfl
  have hsplit : splitResolutionNonManaCost
      (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)) =
      some (#[.putCounters (.const (Int.ofNat n)) ck .self], #[]) := by
    unfold splitResolutionNonManaCost CostSpec.ofItem
    dsimp only [Id.run]
    rw [← Array.forIn_toList]
    rfl
  unfold stepInterpOptional
  dsimp only
  rw [hfind]
  dsimp only
  unfold stepInterpOptionalWithCost stepInterpOptionalGeneralCost
  dsimp only [CostSpec.ofItem] at hhm hsplit hcan ⊢
  simp only [hhm, hsplit, hcan,
    Array.isEmpty_empty, Bool.false_eq_true, Bool.not_true, Bool.and_false, ↓reduceIte]
  unfold openOptionalBoolPrompt
  simp only [↓reduceIte]
  refine ⟨trivial, ?_⟩
  refine ⟨if g.resolvingAbilityObject?.any (fun o => o.triggeredAbility.any (·.optionalOnceEachTurn)) &&
      (none : Option ObjectId).isNone then { optionalOnceSource? := ctx.sourceId } else {}, ?_⟩
  have hlog : ∀ (g0 : Game) (msg : String), (g0.logMsg msg).pending = g0.pending := by
    intro g0 msg
    unfold Game.logMsg Game.change applyEngineEvent GameEvent.change
      applyChange applyEngineChange Game.pushEvent
    dsimp only
    split <;> rfl
  have hset : ∀ (g0 : Game) (p : Pending), (g0.change (.pending p)).pending = p := by
    intro g0 p
    unfold Game.change applyEngineEvent GameEvent.change
      applyChange applyEngineChange
    rfl
  have hbr : ∀ (g0 : Game) (p : PlayerId) (ch : ResolutionChoice) (msg : String),
      (g0.beginResolutionChoice p ch msg).pending = .resolutionChoice p ch := by
    intro g0 p ch msg
    unfold beginResolutionChoice
    dsimp only
    split
    · split <;> exact hset _ _
    · rw [hlog]
      split <;> exact hset _ _
  exact hbr _ _ _ _

end Game
end Mtg.Engine
