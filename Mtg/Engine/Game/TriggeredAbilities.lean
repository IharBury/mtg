import Mtg.Engine.Game.Interpreter

/-!
# Triggered-ability resolution (CR 603)

`applyTriggeredAbility` delegates all triggered-ability effects (including Saga
chapters, reflexive triggers, and keyword triggers) to the unified
`Interpreter.applyUnifiedAbility` machine, alongside the attacking-token
(`createAndMarkTokensAttacking`) helper used by replacement-resumption and
interactive choice handlers.
-/

namespace Mtg.Engine
namespace Game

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
          s!"{g.playerName controller} chooses an object to copy"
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
          let expanded := expandTokenBatches batches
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
              EnteringAttackItem.token b.controller b.printed b.tapped opts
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
    let srcName := g.effectSourceName sourceId
    match ab.interveningIf? with
    | some (.turnHistory (.eventOccurredThisTurn .you (.permanentEntered (.hasType .artifact)))) =>
      g.logMsg s!"No artifact entered under your control this turn. {srcName}'s ability has no effect."
    | some (.cmp .lt (.playerMetric .handSize .you) (.const 10)) =>
      g.logMsg "You already have ten or more cards in hand"
    | some (.all #[.exists .this, .forAll .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal sub) })])
    | some (.exists (.filter .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal sub) }))) =>
      if sub == CardSubtype.equipment then
        g.logMsg s!"{srcName} isn't equipped"
      else if sub == CardSubtype.fortification then
        g.logMsg s!"{srcName} isn't fortified"
      else
        g.logMsg s!"{srcName}'s ability has no effect"
    | _ =>
      g.logMsg s!"{srcName}'s ability has no effect"
  else
    let chosenX :=
      g.resolvingAbility.bind g.chosenXOf?
        <|> sourceId.bind g.monstrosityXOf?
        <|> sourceId.bind g.chosenXOf?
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
