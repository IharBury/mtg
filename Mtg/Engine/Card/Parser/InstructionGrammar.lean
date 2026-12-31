import Mtg.Engine.Card.Parser.InstructionClause
import Mtg.Engine.Card.Parser.InstructionModal
import Mtg.Engine.Card.Parser.InstructionIdioms
import Mtg.Engine.Card.Parser.InstructionCombinators
import Mtg.Engine.Card.Parser.InstructionPostModifiers

/-!
# Stage-4b-iii Compositional `Instruction` & `Effect` Grammar (`InstructionGrammar`)

Top-level multi-sentence `parseCompositionalEffect` driver tying together
`InstructionClause`, `InstructionModal`, `InstructionIdioms`,
`InstructionCombinators`, and `InstructionPostModifiers`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### Top-Level Compositional Effect Entry Point -/

/-- Parse a complete multi-sentence one-shot Oracle text into `Effect`,
configured via structured `EffectParseOpts`. -/
partial def parseCompositionalEffect (qp : QuotedAbilityParsers) (raw : String)
    (opts : EffectParseOpts := {}) : Option Effect := Id.run do
  let recParse : String → EffectParseOpts → Option Effect :=
    fun r o => parseCompositionalEffect qp r o
  if raw.trimAscii.copy.startsWith "+ " then
    return tryParseSpreeEffect? raw opts recParse
  if raw.contains "\n{P}" then
    if let some pawEff := tryParsePawprintEffect? raw opts recParse then
      return some pawEff
  if raw.trimAscii.copy.startsWith "•" || raw.contains "\n•" then
    if let some tieredEff := tryParseTieredEffect? raw opts recParse then
      return some tieredEff
  -- `Comet, Stellar Pup` multi-line d6 roll table (`Roll a six-sided die.\n1 or 2 — ...\n3 — ...\n4 or 5 — ...\n6 — ...`)
  if raw.contains '\n' && (lower raw).startsWith "roll a six-sided die" && raw.contains "1 or 2" && raw.contains "4 or 5" then
    let sqSpec : TokenSpec := .custom {
      types := #[.creature], subtypes := #[.squirrel], colors := ColorSet.singleton .green
      power? := some (.const 1), toughness? := some (.const 1)
    }
    let m12 : Instruction := .seq #[
      .permanent (.modifyCounters (.put .loyalty (.const 2)) .this),
      .create (.tokens .you (.const 2) sqSpec { grantKeywordsUntilEot := #[.simple .haste] })
    ]
    let m3 : Instruction := .seq #[
      .permanent (.modifyCounters (.remove (some .loyalty) (.exact (.const 1))) .this),
      .moveZone (.inZones .yourGraveyard (.all #[.isKind .card, .stat .manaValue .le (.const 2) false]))
        (.hand .controller) .returnToHand { choice? := some { chooser := .controller, count := .exact (.const 1) } }
    ]
    let m45 : Instruction := .seq #[
      .damage (.deal .this .chosenCreatureOrPlayer (.counterCount (some .loyalty) .this) {}),
      .permanent (.modifyCounters (.remove (some .loyalty) (.exact (.const 2))) .this)
    ]
    let m6 : Instruction := .seq #[
      .permanent (.modifyCounters (.put .loyalty (.const 1)) .this),
      .installEffect (.applyRule .untilEndOfTurn (.player (.extraAbilityActivation .loyalty { zones := .battlefield, pred := .sameAs .this } 2)))
    ]
    let body : Instruction := .bind ⟨0⟩ (.player (.rollDie .you 6 (.const 1)))
      (.ifCond (.cmp .le (.stepMetric .dieResult ⟨0⟩) (.const 2)) m12
        (.ifCond (.cmp .eq (.stepMetric .dieResult ⟨0⟩) (.const 3)) m3
          (.ifCond (.cmp .le (.stepMetric .dieResult ⟨0⟩) (.const 5)) m45 m6)))
    return some { targets := .none, body }
  let cleaned := (preprocessOracleLine raw).trimAscii.copy
  if cleaned.isEmpty then return none

  -- 1. Modal bullets `•` and CR 701.55 villainous choice
  if cleaned.contains "•" then
    return tryParseModalEffect? qp cleaned opts recParse
  if (lower cleaned).contains " faces a villainous choice" || (lower cleaned).contains " face a villainous choice" then
    if let some vcEff := tryParseVillainousChoice? cleaned opts recParse then
      return some vcEff

  -- 2. Split top-level sentences (quote-aware)
  let sents := splitTopLevelSentences cleaned
  if sents.isEmpty then return none

  let initCtx : DiscourseCtx := {
    cardName := opts.cardName
    isTrigger := opts.isTrigger
    isSelfTrigger := opts.isSelfTrigger
    isSpell := opts.isSpell
    attachedHostCtx := opts.attachedHostCtx
    isCreatureSource := opts.isCreatureSource
    lastPlayer? := opts.initLastPlayer?
    lastSubject? := opts.initLastSubject?
    triggerPlayerRole? := opts.initTriggerPlayerRole?
    lastActionVar? := opts.initLastActionVar?
    lastColorVar? := opts.initLastColorVar?
    diffThreshold? := opts.diffThreshold?
    lastCmpDiff? := opts.initLastCmpDiff?
    nextVarIdx :=
      let a := opts.initLastActionVar?.map (·.idx + 1) |>.getD 0
      let b := match opts.initLastPlayer? with | some (.stepPlayers v) => v.idx + 1 | _ => 0
      max opts.initNextVarIdx (max a b)
  }
  let mut st : EffectLoopState := { ctx := initCtx, steps := #[], idx := 0 }

  while st.idx < sents.size do
    let some rawSent := sents[st.idx]? | break
    let sent := cleanClause rawSent
    let sl := LowerSlice.of sent

    if let some st' := tryParseMultiSentenceIdiom? qp opts recParse sents sent sl st then
      st := st'; continue
    if let some st' := tryParseInsteadOrBonus? qp opts recParse sents sl st then
      st := st'; continue
    if let some st' := tryParseOptionalPair? qp opts recParse sents sent sl st then
      st := st'; continue
    if let some st' := tryParseConditionalPair? qp opts recParse sents sent sl st then
      st := st'; continue
    if let some st' := tryFoldPostStepModifier? qp opts sents sent sl st then
      st := st'; continue

    -- Mid-sequence CR 701.55 villainous choice (`Davros`, `Great Intelligence's Plan`, `Hunted by The Family`, `The Master, Gallifrey's End`, `This Is How It Ends`)
    if sl.low.contains " faces a villainous choice" || sl.low.contains " face a villainous choice" then
      if let some (lhsPre, vcTail) := sl.splitFirstLow? ", then faces a villainous choice" then
        if let some (preI, bPre, ctx1) := parseSingleClause qp st.ctx lhsPre then
          let (vPre?, ctxMid) := if bPre then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
          let ownerCtx :=
            match preI with
            | .moveZone obj .. => { ctxMid with lastPlayer? := some (.ownerOf obj), lastSubject? := some obj }
            | _ => ctxMid
          if let some (vcI, ctx2) := parseVillainousChoiceClause? ownerCtx ("that player faces a villainous choice" ++ vcTail) opts recParse then
            st := {
              ctx := ctx2
              steps := st.steps.push (vPre?, preI) |>.push (none, vcI)
              idx := st.idx + 1
            }
            continue
      if let some (vcI, ctx1) := parseVillainousChoiceClause? st.ctx sent opts recParse then
        st := {
          ctx := ctx1
          steps := st.steps.push (none, vcI)
          idx := st.idx + 1
        }
        continue

    -- Standard single-sentence clause
    match parseSingleClause qp st.ctx sent with
    | some (.bind vRem iRem@(.permanent (.removeFromCombat _)) iNext, _, ctx1) =>
      st := {
        ctx := { ctx1 with lastActionVar? := some vRem, lastSubject? := some (.stepObjects vRem) }
        steps := st.steps.push (some vRem, iRem) |>.push (none, iNext)
        idx := st.idx + 1
      }
    | some (.bind v1 i1 i2@(.moveZone _ .exile _ _), true, ctx1) =>
      let (v2, ctx2) := ctx1.allocVar
      st := {
        ctx := ctx2
        steps := st.steps.push (some v1, i1) |>.push (some v2, i2)
        idx := st.idx + 1
      }
    | some (instr0, bindable, ctx1) =>
      let instr1 :=
        match st.steps.back?, instr0 with
        | some (_, .stack (.copyStackObject ..)), .stack (.mayCastOrPlay o gpp) =>
          if gpp.copyAndCast then .stack (.mayCastOrPlay o { gpp with copyAndCast := false, castNow := true })
          else instr0
        | some (some vTok, .create (.tokens ..)), .moveZone (.inZones zs (.all ps)) dest verb mods =>
          if ps.contains (.otherThan .this) && ps.contains (.isToken true) then
            let ps' := ps.filter (· != .otherThan .this)
            .moveZone (.diff (.inZones zs (ObjectPred.andAll ps')) (.stepObjects vTok)) dest verb mods
          else instr0
        | _, _ => instr0
      let (instr, ctx1b) :=
        match st.ctx.boundX? with
        | some xv => (substInstrX xv instr1, { ctx1 with slots := substSlotsX xv ctx1.slots })
        | none => (instr1, ctx1)
      let bindFirstOfThenDraw : Bool :=
        !bindable &&
          match instr with
          | .seq #[_, .player (.drawCards _ (.const _))] =>
            (sl.splitFirstLow? ", then ").isSome &&
              (sents[st.idx + 1]?.any fun nxt => (lower nxt).contains "this way")
          | _ => false
      let prevWasExile : Bool :=
        match st.steps.back? with
        | some (some _, .moveZone _ .exile _ _) => true
        | _ => false
      let preserveExileVar : Bool :=
        (st.ctx.lastRevealUntilPred?.isSome || prevWasExile) &&
          (match instr with | .damage _ => true | _ => false) &&
          !(sents[st.idx + 1]?.any fun nxt =>
            let nl := lower nxt
            nl.contains "damage" || nl.contains "excess")
      let preservePutOnStepVar : Bool :=
        st.ctx.lastActionVar?.isSome &&
          (match instr with
            | .permanent (.modifyCounters (.put ..) (.stepObjects _) _) => true
            | _ => false) &&
          !(sents[st.idx + 1]?.any fun nxt =>
            let nl := lower nxt
            nl.contains "counter" || nl.contains "that many" || nl.contains "that much")
      let preserveMillStepVar : Bool :=
        st.ctx.lastActionVar?.isSome &&
          (match instr with
            | .optional _ none (.moveZone (.filter (.stepObjects _) _) dest _ _) .noop _ => dest != .exile
            | .moveZone (.filter (.stepObjects _) _) dest _ _ => dest != .exile
            | .moveZone .this (.hand _) _ _ => true
            | .life _ => true
            | .ifCond _ (.create (.tokens ..)) .noop => true
            | .ifCond _ _ .noop => true
            | _ => false) &&
          (sents[st.idx + 1]?.any fun nxt =>
            let nl := lower nxt
            nl.contains "milled this way" || nl.contains "exiled this way" || nl.contains "discarded this way" ||
              nl.contains "put into a graveyard this way" || nl.contains "put into your graveyard this way" ||
                nl.contains "destroyed this way" ||
              nl.contains "those objects" || nl.contains "those cards")
      let preserveEventAmount : Bool :=
        st.ctx.isTrigger &&
          (match instr with
            | .moveZone .this .graveyard .sacrifice _
            | .player (.drawCards .you .eventAmount false) => true
            | _ => false) &&
          (sents[st.idx + 1]?.any fun nxt =>
            let nl := lower nxt
            nl.contains "that much" && !nl.contains "this way")
      let bindMayCastForIfCast : Bool :=
        !bindable &&
          (match instr with
            | .stack (.mayCastOrPlay _ perm) => perm.castNow || perm.copyAndCast
            | _ => false) &&
          (sents[st.idx + 1]?.any fun nxt =>
            let nl := lower (cleanClause nxt)
            nl.startsWith "if you cast a spell this way" ||
              nl.startsWith "if you cast it this way" ||
              nl.startsWith "if you play a card this way" ||
              nl.startsWith "if you do,")
      let bindContinuousForTotalPower : Bool :=
        !bindable &&
          (match instr with | .installEffect (.applyContinuous ..) => true | _ => false) &&
          (sents[st.idx + 1]?.any fun nxt =>
            (lower (cleanClause nxt)).contains "total power")
      let (v?, ctx2a) :=
        if preserveExileVar then
          let subj' :=
            if prevWasExile && (st.ctx.lastSubject?.isNone || st.ctx.lastSubject? == some .this) then none
            else st.ctx.lastSubject?
          (none, { ctx1b with lastSubject? := subj' })
        else if preservePutOnStepVar || preserveMillStepVar || preserveEventAmount then
          (none, ctx1b)
        else if bindable || bindFirstOfThenDraw || bindMayCastForIfCast || bindContinuousForTotalPower then
          let (v, c) := ctx1b.allocVar; (some v, c)
        else (none, ctx1b)
      let ctx2 :=
        match v?, instr with
        | some v, .seq xs =>
          if hxs : xs.size >= 2 then
            match xs[xs.size - 1]'(by omega) with
            | .player (.choose _ .opponent)
            | .player (.choose _ (.opponentAtRandom _))
            | .player (.choose _ (.playerAtRandom _)) =>
              { ctx2a with lastPlayer? := some (.stepPlayers v) }
            | _ => ctx2a
          else ctx2a
        | some v, .player (.choose _ .color)
        | some v, .player (.choose _ .colorOrColorless) =>
          { ctx2a with lastColorVar? := some v }
        | some _, .player (.choose _ .basicLandType) =>
          { ctx2a with lastChoiceIsBasicLand := true }
        | some v, .player (.choose _ .player)
        | some v, .player (.choose _ .opponent)
        | some v, .player (.choose _ (.opponentAtRandom _))
        | some v, .player (.choose _ (.playerAtRandom _)) =>
          { ctx2a with lastPlayer? := some (.stepPlayers v) }
        | some v, .moveZone obj (.battlefield _) _ mods
        | some v, .optional _ none (.moveZone obj (.battlefield _) _ mods) .noop _ =>
          let nextIsInstead := sents[st.idx + 1]?.any fun nxt => (lower nxt).contains " instead"
          let isTargetObj := match obj with | .target _ => true | _ => false
          let nextAttachesToHost :=
            match mods.attachTo? with
            | some (.target _) =>
              sents[st.idx + 1]?.any fun nxt =>
                let nl := lower (cleanClause nxt)
                nl.startsWith "attach " && nl.endsWith " to it"
            | _ => false
          if nextAttachesToHost then
            { ctx2a with lastSubject? := mods.attachTo? }
          else if !nextIsInstead && !isTargetObj then
            { ctx2a with lastSubject? := some (.stepObjects v) }
          else ctx2a
        | some v, .moveZone obj .exile _ mods =>
          let isTopLib : Bool := match obj with | .topOfLibrary .. => true | _ => false
          if (mods.choice?.isSome || isTopLib) && ctx2a.lastSubject?.isNone &&
              (sents[st.idx + 1]?.any fun nxt => (lower nxt).contains "its mana value") then
            { ctx2a with lastSubject? := some (.stepObjects v) }
          else ctx2a
        | some v, .ifCond _ (.moveZone _ .exile _ _) .noop =>
          if sents[st.idx + 1]?.any (fun nxt => let nl := lower nxt; nl.startsWith "if you do, " && nl.contains "copy of it") then
            { ctx2a with lastSubject? := some (.stepObjects v) }
          else ctx2a
        | some v, .installEffect (.applyContinuous _ obj (.gainControl .you)) =>
          let subj' := match obj with | .target _ => ctx2a.lastSubject? | _ => some (.stepObjects v)
          { ctx2a with lastPlayer? := some (.stepPlayers v), lastSubject? := subj' }
        | some v, .create (.tokens ..) =>
          let nextIsInstead := sents[st.idx + 1]?.any fun nxt => (lower nxt).contains " instead"
          let laterRefsToken :=
            (sents.extract (st.idx + 1) sents.size).any fun nxt =>
              let nl := lower nxt
              nl.startsWith "the token " || nl.startsWith "that token " || nl.contains "that token" ||
              nl.startsWith "the tokens " || nl.startsWith "those tokens " ||
              nl.startsWith "at the beginning of your next end step, sacrifice it" ||
              nl.startsWith "at the beginning of the next end step, sacrifice it" ||
              nl.startsWith "at the beginning of your next end step, sacrifice those" ||
              nl.startsWith "at the beginning of the next end step, sacrifice those" ||
              nl.startsWith "at the beginning of the end step on your next turn, sacrifice "
          if !nextIsInstead && (laterRefsToken || !(ctx2a.lastSubject?.isNone && ctx2a.isTrigger)) then
            { ctx2a with lastSubject? := some (.stepObjects v) }
          else ctx2a
        | some v, .create (.populate ..) =>
          { ctx2a with lastSubject? := some (.stepObjects v) }
        | some v, .player (.bolster ..)
        | some v, .optional _ none (.player (.bolster ..)) .noop _ =>
          { ctx2a with lastSubject? := some (.stepObjects v) }
        | _, .player (.explore obj _) =>
          { ctx2a with lastSubject? := some obj }
        | some v, .permanent (.modifyCounters _ _ (some _)) =>
          { ctx2a with lastSubject? := some (.stepObjects v) }
        | _, _ => ctx2a
      let wasLife :=
        match instr with
        | .life _ | .forEach _ _ (.life _) | .optional _ _ (.life _) _ _ => true
        | _ => false
      let wasCounters :=
        match instr with
        | .permanent (.modifyCounters ..) => true
        | _ => false
      let wasExile : Bool :=
        ({ onInstruction := fun i acc => acc || match i with
            | .moveZone _ .exile _ _ => true
            | .player (.inspectLibrary sp) =>
              match sp.action with
              | .moveAll .exile .. | .takeMatching _ _ .exile .. | .exileOnePerControlledColor .. => true
              | .sequentialPicks ps _ => ps.any (fun (d, _) => d == .exile)
              | _ => false
            | .player (.searchLibrary sp) => sp.dest == .exile
            | _ => false } : AstFold Bool).foldInstruction false instr
      let wasSacrifice : Bool :=
        match instr with
        | .moveZone _ _ .sacrifice _ | .optional _ _ (.moveZone _ _ .sacrifice _) _ _ => true
        | _ => false
      let wasControl : Bool :=
        match instr with
        | .installEffect (.applyContinuous _ _ (.gainControl _)) => true
        | _ => false
      let ctrKind? :=
        match instr with
        | .permanent (.modifyCounters (.put k _) _ _) => some k
        | _ => ctx2.lastCounterKind?
      let nextIsInstead := sents[st.idx + 1]?.any fun nxt => (lower nxt).contains " instead"
      let endsWithChooseOpp (arr : Array Instruction) : Bool :=
        if h : 0 < arr.size then
          match arr[arr.size - 1]'(by omega) with
          | .player (.choose _ .opponent)
          | .player (.choose _ (.opponentAtRandom _)) => true
          | _ => false
        else false
      let nextSteps :=
        match v?, instr with
        | some _, .seq arr =>
          if nextIsInstead then
            st.steps.push (v?, instr)
          else if harr2 : arr.size = 2 then
            if bindFirstOfThenDraw then
              st.steps.push (v?, arr[0]) |>.push (none, arr[1])
            else if (sl.splitFirstLow? ", then ").isSome || endsWithChooseOpp arr then
              let pfx := (arr.extract 0 (arr.size - 1)).map (fun s => (none, s))
              (st.steps ++ pfx).push (v?, arr[arr.size - 1])
            else st.steps.push (v?, instr)
          else if harr : arr.size >= 2 then
            if (sl.splitFirstLow? ", then ").isSome || endsWithChooseOpp arr then
              let pfx := (arr.extract 0 (arr.size - 1)).map (fun s => (none, s))
              (st.steps ++ pfx).push (v?, arr[arr.size - 1])
            else st.steps.push (v?, instr)
          else st.steps.push (v?, instr)
        | none, .installEffect (.applyContinuous dur2 aff2 m2) =>
          let noMergeMod : ContinuousModification → Bool
            | .gainControl _ | .exchangeControl _ | .applyRule _ => true
            | _ => false
          let flattenMods (m : ContinuousModification) : Array ContinuousModification :=
            match m with | .all xs => xs | other => #[other]
          if hlast : 0 < st.steps.size then
            match st.steps[st.steps.size - 1] with
            | (none, .installEffect (.applyContinuous dur1 aff1 m1)) =>
              if dur1 == dur2 && aff1 == aff2 && !noMergeMod m1 && !noMergeMod m2 then
                st.steps.set (st.steps.size - 1) (none, .installEffect (.applyContinuous dur1 aff1 (.all (flattenMods m1 ++ flattenMods m2)))) (by omega)
              else st.steps.push (v?, instr)
            | _ => st.steps.push (v?, instr)
          else st.steps.push (v?, instr)
        | _, _ => st.steps.push (v?, instr)
      st := {
        ctx := { ctx2 with lastActionWasLife := wasLife, lastActionWasCounters := wasCounters, lastActionWasExile := wasExile, lastActionWasSacrifice := wasSacrifice, lastActionWasControl := wasControl, lastCounterKind? := ctrKind? }
        steps := nextSteps
        idx := st.idx + 1
      }
    | none => return none

  if st.steps.isEmpty then return none
  let body0 := finalizeEffectBody st.steps
  let body :=
    if st.ctx.slots.size >= 2 then
      let mentionsSlot1Fold : AstFold Bool := {
        expr := {
          shortCircuit := id
          onObjectExpr := fun o acc => acc || match o with | .target i => i >= 1 | _ => false
          onPlayerExpr := fun p acc => acc || match p with | .target i => i >= 1 | _ => false
          onObjectRef := fun r acc => acc || match r with | .target i => i >= 1 | _ => false
        }
        onRecipientExpr := fun r acc => acc || match r with | .targetSlot i => i >= 1 | _ => false
      }
      if mentionsSlot1Fold.foldInstruction false body0 then
        ({ expr := { onObjectExpr := fun | .allTargets => .target 0 | o => o } } : AstTransform).mapInstruction body0
      else body0
    else body0
  return some { targets := st.ctx.toTargetSpec, body }

end Mtg.Engine.Parser
