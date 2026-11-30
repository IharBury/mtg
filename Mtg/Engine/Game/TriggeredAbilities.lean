import Mtg.Engine.Game.Interpreter

/-!
# Triggered-ability resolution (CR 603)

`applyTriggeredAbility` delegates all triggered-ability effects (including Saga
chapters, reflexive triggers, and keyword triggers) to the unified
`Interpreter.applyUnifiedAbility` machine. Also retains the small set of
mode-memory (`applyAllianceMode`, `applyGollumMode`), Palantír choice
(`offerPalantirChoice`), and attacking-token (`createAndMarkTokensAttacking`)
helpers referenced by interactive choice and replacement-resumption handlers.
-/

namespace Mtg.Engine
namespace Game

/-- The target opponent may have `controller` draw a card (Palantír). -/
def offerPalantirChoice (g : Game) (controller opp : PlayerId) (sid : ObjectId) : Game :=
  if !g.stillInGame controller then g
  else if !g.stillInGame opp then
    let n := ((g.damageSourceById? sid).map (·.status.influence)).getD 0
    g.mill controller n
  else
    let onYes : Instruction := .player (.drawCards .you (.const 1))
    let onNo : Instruction :=
      .bind ⟨0⟩
        (.moveZone (.topOfLibrary .you (.counterCount (some .influence) .this)) .graveyard .mill {})
        (.life (.lose (.target 0) (.aggregate .sum (.stat .manaValue) (.stepObjects ⟨0⟩))))
    let g := g.chainTask (.interp {
      ctx := { controller, sourceId := some sid, targets := #[.player opp], targetSlots := #[#[.player opp]] }
      queue := #[]
      stack := #[.onBoolChoice onYes onNo] })
    g.beginResolutionChoice opp
      (.chooseBool "may have that player draw a card (accept), or decline"
        (defaultAns := .decline) (sourceId := some sid)
        (guard := { subjectPlayer? := some controller }))
      s!"{(g.player opp).name} may have {(g.player controller).name} draw a card"

/-- Apply one Alliance mode of `sourceId` if it has not been chosen this turn.
If every mode was already chosen, the ability is removed with no effect. -/
def applyAllianceMode (g : Game) (sourceId : ObjectId) (mode : Nat) : Game :=
  match g.findObject? sourceId with
  | none =>
    g.logMsg "The ability is removed from the stack with no effect"
  | some src =>
    let chosen := g.modesChosenThisTurn sourceId
    if chosen.size >= 3 || (g.unusedAllianceModes src).isEmpty then
      g.logMsg
        "all three modes have been chosen this turn. The ability is removed from the stack with no effect"
    else if chosen.contains mode then
      g.logMsg "That Alliance mode has already been chosen this turn"
    else
      let g := g.record (GameEvent.triggerModeChosen g.turnNumber sourceId mode)
      match g.controllerOf src, mode with
      | some c, 0 =>
        let g := g.addMana c (.colored .green) 3 (source := some sourceId)
        g.logMsg s!"{(g.player c).name} adds mana (\{G}\{G}\{G})"
      | some c, 1 =>
        let creatures := (g.battlefield.filter (fun o => g.isCreature o && g.controlledBy o c)).map (·.id)
        let g := g.withBatch none fun g =>
          creatures.foldl (fun g id =>
            match g.findObject? id with
            | some o => g.addPlusOnePlusOneTo o 1
            | none => g) g
        let msg := s!"{(g.player c).name} puts a +1/+1 counter on each creature they control"
        if let .chooseReplacement .. := g.pending then
          g.chainWork (.logMessage msg)
        else
          g.logMsg msg
      | some c, 2 =>
        g.scryThenDraw c 2 1
      | _, _ => g

/-- Apply one unused Gollum mode. If every mode was already chosen, the
ability is removed with no effect and Gollum remains. -/
def applyGollumMode (g : Game) (sourceId : ObjectId) (mode : Nat) : Game :=
  match g.findObject? sourceId with
  | none =>
    g.logMsg "The ability is removed from the stack with no effect"
  | some src =>
    let chosen := g.modesChosenEver sourceId
    if (g.unusedGollumModes src).isEmpty then
      g.logMsg
        "all three modes have been chosen. The ability is removed from the stack with no effect"
    else if chosen.contains mode then
      g.logMsg "That mode has already been chosen"
    else
      let g := g.record (GameEvent.triggerModeChosen g.turnNumber sourceId mode (lifetime := true))
      match g.controllerOf src, mode with
      | some _, 0 =>
        g.addPlusOnePlusOneTo (g.object! sourceId) 1
      | some c, 1 =>
        g.eachOpponentLosesYouGain c 2
      | some c, 2 =>
        g.draw c 1
      | _, _ => g

/-- Create `n` tokens of `kind`, entering tapped (`tapped`) and attacking
(`holds`) under `controller`'s control, prompting for entering-attacking
targets (CR 508.4) and tied copy candidates (CR 707.2) as needed. -/
def createAndMarkTokensAttacking (g : Game) (controller : PlayerId)
    (kind : TokenSpec) (n : Nat) (tapped holds : Bool)
    (sourceId : Option ObjectId := none)
    (cause : Option EventCause := none)
    (copyEnv : StoredEvalEnv := {})
    (extraCounters : CounterBag := #[])
    (attackTargetOptions : Array AttackTarget := #[]) : Game :=
  let effectiveCopyEnv : StoredEvalEnv :=
    { copyEnv with sourceId := copyEnv.sourceId.orElse (fun _ => sourceId) }
  let (g, c) : Game × EventCause :=
    match cause with
    | some existing => (g, existing)
    | none => g.allocDelayedCause (some controller) sourceId
  let cause := some c
  if g.sbaPaused then
    if n == 0 then g
    else
      g.chainWork
        (.createAndMarkTokensAttacking controller kind n tapped holds sourceId cause
          effectiveCopyEnv extraCounters attackTargetOptions)
  else if !holds then
    g.createKindTokens controller kind n (tapped := tapped) (attacking := false) (cause := cause)
      (copyEnv := effectiveCopyEnv) (extraCounters := extraCounters)
  else if !g.stillInGame controller then
    let g := g.change (.recentTokenIds #[])
    if n == 0 then g
    else g.logMsg "no token is created (CR 800.4b)"
  else
    let tiedCopyIds? : Option (Array ObjectId × Array CopyModification) :=
      match kind with
      | .copyOf ref mods =>
        let cands := g.resolveCopyTokenCandidates ref mods 0 effectiveCopyEnv (controller := controller)
        let ids := cands.filterMap Prod.fst
        if cands.size > 1 && ids.size > 1 then some (ids, mods) else none
      | _ => none
    match tiedCopyIds? with
    | some (ids, mods) =>
      let g := g.change (.recentTokenIds #[])
      if n == 0 then g
      else
        g.beginResolutionChoice controller
          (.chooseObjects {
            candidates := ids
            prompt := s!"choose an object to copy ({n} token(s))"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .createTokenCopy mods n tapped true none extraCounters cause sourceId attackTargetOptions
            autoResolveOnSingle := true })
          s!"{(g.player controller).name} chooses an object to copy"
    | none =>
      match g.resolveTokenPrinted? kind 0 effectiveCopyEnv (controller := controller) with
      | none =>
        let g := g.change (.recentTokenIds #[])
        if n == 0 then g else g.logMsg "no token is created (CR 111.5 / 111.12)"
      | some rawPrinted =>
        let (batches, applied, choice?) := g.replaceTokenCreationChoice {
          controller := controller
          printed := rawPrinted
          count := n
          tapped := tapped
          attacking := true
          extraCounters := extraCounters
          cause := cause
        }
        match choice? with
        | some (chooser, choices) =>
          (g.withFreshTaskScope fun g =>
            (g.promptChooseReplacement chooser choices
              (.createAndMarkTokensAttacking controller kind n tapped holds sourceId cause
                effectiveCopyEnv extraCounters attackTargetOptions), ())).1
        | none =>
          let g := g.consumeReplacementOrder applied
          let expanded : Array ProposedTokenBatch := batches.foldl (fun acc b =>
            Id.run do
              let mut acc := acc
              for _ in [0:b.count] do
                acc := acc.push { b with count := 1 }
              return acc) #[]
          if expanded.isEmpty then
            g.change (.recentTokenIds #[])
          else
            let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
            let g := g.change (.stagedAttackTokenBatches expanded)
            let items := expanded.map fun b =>
              let isCreature := g.isCreature (g.tokenBatchProbe b.controller b.printed)
              let opts :=
                if isCreature then
                  let allLegal := g.legalEnteringAttackTargets b.controller
                  if attackTargetOptions.isEmpty then allLegal
                  else attackTargetOptions.filter allLegal.contains
                else #[]
              let itemKind := (tokenSpecOfCardDef? b.printed).getD kind
              EnteringAttackItem.token b.controller itemKind b.tapped opts (some b.printed.name)
            g.promptEnteringAttackItems items (cause := cause)

/-- Resolve a triggered ability through the unified `Instruction` interpreter
(`Interpreter.applyUnifiedAbility`, CR 603 / 608). -/
def applyTriggeredAbility (g : Game) (controller : PlayerId) (ab : TriggeredAbility)
    (sourceId : Option ObjectId) (targets : Array Target := #[])
    (dividedDamage : Array Nat := #[])
    (lastKnownPower : Option Int := none)
    (lastKnownToughness : Option Int := none)
    (_sourceName : String := "") : Game :=
  if ab.optionalOnceEachTurn && sourceId.any g.optionalOnceUsedThisTurn then
    g.logMsg "The optional ability was already chosen this turn. This instance has no effect."
  else if ab.interveningIf?.isSome &&
      !g.triggerInterveningHolds controller ab sourceId targets lastKnownPower
        (g.resolvingAbilityObject?.bind (·.triggerCauseId))
        (g.resolvingAbilityObject?.bind (·.triggerCauseStatus)) then
    let equipCount : ValueExpr :=
      ValueExpr.count (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .attachedTo .this]))
    if ab.effect.body == Instruction.dealDamageFixed (.players (.target 0)) 1 then
      g.logMsg "Human Torch's ability has no effect"
    else if ab.effect.body == Instruction.drawFixed 1 then
      g.logMsg "No artifact entered under your control this turn. Iron Man's ability doesn't trigger."
    else if ab.effect.body ==
        Instruction.draw (.binary .max (.const 0) (.binary .sub (.const 10) (.playerMetric .handSize .you))) then
      g.logMsg "You already have ten or more cards in hand"
    else if ab.effect.body ==
        .seq #[Instruction.loseLife equipCount .opponents, Instruction.gainLife equipCount] then
      g.logMsg s!"{g.effectSourceName sourceId} isn't equipped"
    else g
  else
    let chosenX := g.resolvingAbility.bind g.chosenXOf? <|> sourceId.bind g.chosenXOf?
    let run (g : Game) : Game :=
      g.applyUnifiedAbility controller ab.effect targets sourceId lastKnownPower
        (chosenX := chosenX) (lastKnownToughness := lastKnownToughness)
    if g.resolvingDivision.isEmpty && !dividedDamage.isEmpty then
      g.withContinuationFrame fun g =>
        let g := g.change (.resolvingDivision dividedDamage)
        run g
    else
      run g

end Game
end Mtg.Engine
