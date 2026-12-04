import Mtg.Engine.Card.Parser.InstructionClause

/-!
# Stage-4b-iii Conditional, Optional, Reflexive & Post-Step Combinators (`InstructionCombinators`)

Sentence-level `instead`/bonus, optional/reflexive, conditional, post-step delayed
modifier, and finalization combinators compiling in parallel with
`InstructionModal` and `InstructionIdioms`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-- Multi-sentence replacement / bonus (`instead`, `also`) combinators (Section 2f). -/
def tryParseInsteadOrBonus? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect)
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let steps := st.steps
  if steps.isEmpty then return none
  let ctx := st.ctx
  let idx := st.idx
  let cardName := opts.cardName

  -- Form 0: `"If <cond>, instead create N of those tokens that are tapped and attacking"`
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (condStr, insteadRest) := splitFirstUnquotedCI? ifRest ", instead create " then
      let iLow := lower insteadRest
      if iLow.contains "of those tokens" && iLow.contains "attacking" then
        if let some cond := parseInstrCondition? condStr cardName (some { ctx with lastActionVar? := none }) then
          let (v?, prev) := steps[steps.size - 1]!
          match prev with
          | .create (.tokens w c sp m) =>
            let alt := Instruction.create (.tokens w c sp { m with tapped := true, attacking := true })
            return some { st with steps := steps.set! (steps.size - 1) (v?, .ifCond cond alt prev), idx := idx + 1 }
          | _ => pure ()

  -- Form 1: `"<alt> instead if <cond>"`
  if let some (altPart, condPart) := sl.splitFirstLow? " instead if " then
    if let some cond := parseInstrCondition? condPart cardName (some ctx) then
      let altRes? : Option (Instruction × TargetSpec) :=
        if !(lower altPart).contains "target " then
          (parseSingleClause qp { ctx with lastActionVar? := none } altPart).map fun (i, _, _) => (i, .none)
        else
          (recParse altPart { cardName, isTrigger := opts.isTrigger }).map fun e => (e.body, e.targets)
      if let some (altBody, altTargets) := altRes? then
        let (steps', ctx') := applyInsteadStep cond altBody altTargets steps ctx
        return some { ctx := ctx', steps := steps', idx := idx + 1 }

  -- Form 2: `"If <cond>, [also | <subj> also] <bonus>"`
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (condStr, bonusRaw) := splitFirstUnquotedCI? ifRest ", " then
      let cleanedBonus? : Option String :=
        if let some r := dropPrefixCI? bonusRaw "also " then some r
        else if bonusRaw.contains " also " then some (bonusRaw.replace " also " " ")
        else none
      if let some bonusStr := cleanedBonus? then
        if let some cond := parseInstrCondition? condStr cardName (some ctx) then
          if let some (bonusInstr, bBonus, ctx1) := parseSingleClause qp ctx bonusStr then
            let (v?, ctx2) := if bBonus then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
            return some { ctx := ctx2, steps := steps.push (v?, .ifCond cond bonusInstr .noop), idx := idx + 1 }

  -- Form 3: `"If <cond>, instead <alt>"`
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (condStr, insteadBody) := splitFirstUnquotedCI? ifRest ", instead " then
      if let some cond := parseInstrCondition? condStr cardName (some ctx) then
        let altRes? : Option (Instruction × TargetSpec) :=
          if !(lower insteadBody).contains "target " then
            (parseSingleClause qp { ctx with lastActionVar? := none } insteadBody).map fun (i, _, _) => (i, .none)
          else
            (recParse insteadBody { cardName, isTrigger := opts.isTrigger }).map fun e => (e.body, e.targets)
        if let some (altBody, altTargets) := altRes? then
          let (steps', ctx') := applyInsteadStep cond altBody altTargets steps ctx
          return some { ctx := ctx', steps := steps', idx := idx + 1 }

  -- Form 4: `"If <cond>, <s1>. <s2>... instead."`
  if let some ifRest := sl.dropPrefixLow? "if " then
    let mut insteadIdx? : Option Nat := none
    for k in [idx : sents.size] do
      if (lower (cleanClause sents[k]!)).endsWith " instead" then
        insteadIdx? := some k
        break
    if let some endK := insteadIdx? then
      if let some (condStr, firstThen) := splitFirstUnquotedCI? ifRest ", " then
        if let some cond := parseInstrCondition? condStr cardName (some ctx) then
          let mut thenSents : Array String := #[]
          if endK == idx then
            thenSents := #[(dropSuffixCI? firstThen " instead").getD firstThen]
          else
            thenSents := thenSents.push firstThen
            for k in [idx + 1 : endK] do
              thenSents := thenSents.push (cleanClause sents[k]!)
            let lastRaw := cleanClause sents[endK]!
            thenSents := thenSents.push ((dropSuffixCI? lastRaw " instead").getD lastRaw)
          let thenJoined := String.intercalate ". " thenSents.toList
          let thoseTokensAlt? : Option (Instruction × TargetSpec) :=
            if thenSents.size == 1 then
              match dropPrefixCI? thenJoined "create ", steps[steps.size - 1]!.2 with
              | some cRest, .create (.tokens w _ sp mods) =>
                match dropSuffixCI? cRest " of those tokens" with
                | some nStr => (parseCountVal? nStr).map fun nv => (.create (.tokens w nv sp mods), .none)
                | none => none
              | _, _ => none
            else none
          let altBodyAndTargets? : Option (Instruction × TargetSpec) :=
            thoseTokensAlt?.orElse fun _ =>
              if thenSents.size == 1 && !(lower thenJoined).contains "target " then
                (parseSingleClause qp { ctx with lastActionVar? := none } thenJoined).map fun (i, _, _) => (i, .none)
              else
                (recParse thenJoined { cardName, isTrigger := opts.isTrigger }).map fun e => (e.body, e.targets)
          if let some (altBody, altTargets) := altBodyAndTargets? then
            let (steps', ctx') := applyInsteadStep cond altBody altTargets steps ctx
            return some { ctx := ctx', steps := steps', idx := endK + 1 }

  return none

/-- Multi-sentence optional & reflexive pairs (`[Then ]You may ... If/When you do, ...`,
`[Then ]<who> may ... If <who> does/doesn't, ...`) (Section 2g). -/
def tryParseOptionalPair? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let idx := st.idx
  if idx + 1 >= sents.size then return none
  let ctx := st.ctx
  let steps := st.steps
  let cardName := opts.cardName
  let sentNoThenMay := (sl.dropPrefixLow? "then ").getD sent
  let smSl := LowerSlice.of sentNoThenMay
  let nxt := cleanClause sents[idx + 1]!
  let nxtSl := LowerSlice.of nxt

  if let some mayBody0 := smSl.dropPrefixLow? "you may " then
    let (mayBody, maxTimes, parsedCost?) := parseMayUpToCost cardName mayBody0
    if let some followStr := nxtSl.dropPrefixLow? "if you do, " then
      let mut onNo : Instruction := .noop
      let mut extraConsumed : Nat := 0
      let fLow := lower followStr
      let refsStepAction := fLow.contains "discarded this way" || fLow.contains "one of those objects"
      if !refsStepAction then
        if let some cost0 := parsedCost? then
          let hasSac := cost0.items.any fun | .sacrifice .. => true | _ => false
          let (vSac?, ctxForYes) :=
            if hasSac then
              let (v, c) := ctx.allocVar
              (some v, c)
            else (none, ctx)
          if let some (onYes, bYes, ctx1) := parseSingleClause qp ctxForYes followStr then
            let (cost, ctxBase) :=
              match vSac? with
              | some v =>
                if instrMentionsVar v onYes then ({ cost0 with bindVar? := some v }, ctx1)
                else (cost0, { ctx1 with lastActionVar? := ctx.lastActionVar? })
              | none => (cost0, ctx1)
            let mut ctxNext := ctxBase
            if idx + 2 < sents.size then
              let s2 := cleanClause sents[idx + 2]!
              if let some elseStr := (dropPrefixCI? s2 "otherwise, ").orElse (fun _ => dropPrefixCI? s2 "if you don't, ") then
                if let some (eInstr, _, ctx2) := parseSingleClause qp ctxBase elseStr then
                  onNo := eInstr; ctxNext := ctx2; extraConsumed := 1
            let (v?, ctxA) := if bYes then let (v, c) := ctxNext.allocVar; (some v, c) else (none, ctxNext)
            return some { ctx := ctxA, steps := steps.push (v?, .optional .you (some cost) onYes onNo maxTimes), idx := idx + 2 + extraConsumed }
      if let some (actInstr, b1, ctx1) := parseSingleClause qp ctx mayBody then
        let (v1?, ctxMid) := if b1 || refsStepAction then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
        if let some (onYes, _, ctx2) := parseSingleClause qp ctxMid followStr then
          let combined := assembleBoundSteps #[(v1?, actInstr), (none, onYes)]
          return some { ctx := ctx2, steps := steps.push (none, .optional .you none combined .noop maxTimes), idx := idx + 2 }
    else if let some reflStr := nxtSl.dropPrefixLow? "when you do, " then
      let reflFull :=
        if idx + 2 < sents.size &&
            ((lower (cleanClause sents[idx + 2]!)).startsWith "if excess damage " ||
             (lower (cleanClause sents[idx + 2]!)).startsWith "if the excess damage ") then
          reflStr ++ ". " ++ cleanClause sents[idx + 2]!
        else reflStr
      let extraR := if reflFull != reflStr then 1 else 0
      if let some cost0 := parsedCost? then
        if let some reflEff := recParse reflFull { cardName, isTrigger := true, initNextVarIdx := ctx.nextVarIdx } then
          let (cost, reflInstr) : CostSpec × Instruction :=
            let isBolgSacRefl : Bool :=
              match reflEff.body with
              | .bind _ (.damage (.deal _ _ (.objectStat .power .triggerSubject) _)) _ => true
              | _ => false
            match cost0.items.toList with
            | [.sacrifice _ (.filter pred)] =>
              if isBolgSacRefl then
                ({ cost0 with bindVar? := some ⟨0⟩ },
                  .queueReflexiveTrigger { word := .when, pattern := .sacrifice .you pred, effect := reflEff })
              else
                (cost0, mkReflexiveWhenYouDo reflEff)
            | _ => (cost0, mkReflexiveWhenYouDo reflEff)
          return some { st with steps := steps.push (none, .optional .you (some cost) reflInstr .noop maxTimes), idx := idx + 2 + extraR }
      if let some (actInstr, b1, ctx1) := parseSingleClause qp ctx mayBody then
        let (v1?, ctx2) := if b1 then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
        if let some reflEff := recParse reflFull { cardName, isTrigger := true, initNextVarIdx := ctx2.nextVarIdx } then
          let combined := assembleBoundSteps #[(v1?, actInstr), (none, mkReflexiveWhenYouDo reflEff)]
          return some { ctx := ctx2, steps := steps.push (none, .optional .you none combined .noop maxTimes), idx := idx + 2 + extraR }
    else if let some elseStr := (nxtSl.dropPrefixLow? "if you don't, ").orElse (fun _ => nxtSl.dropPrefixLow? "otherwise, ") then
      if let some (actInstr, _, ctx1) := parseSingleClause qp ctx mayBody then
        if let some (elseInstr, eb, ctx2) := parseSingleClause qp ctx1 elseStr then
          let (v?, ctxA) := if eb then let (v, c) := ctx2.allocVar; (some v, c) else (none, ctx2)
          return some { ctx := ctxA, steps := steps.push (v?, .optional .you none actInstr elseInstr maxTimes), idx := idx + 2 }

  if let some (whoStr, mayAct0) := smSl.splitFirstLow? " may " then
    if lower whoStr != "you" then
      let mayAct := (dropPrefixCI? mayAct0 "have you ").getD mayAct0
      if let some elseStr := nxtSl.dropPrefixLow? "otherwise, " then
        if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
          if let some (actInstr, _, ctx2) := parseSingleClause qp ctx1 mayAct then
            if let some (eInstr, eb, ctx3) := parseSingleClause qp ctx2 elseStr then
              let (v?, ctxA) := if eb then let (v, c) := ctx3.allocVar; (some v, c) else (none, ctx3)
              return some { ctx := ctxA, steps := steps.push (v?, .optional who none actInstr eInstr), idx := idx + 2 }
      else if let some (_, afterIfDo) := (nxtSl.splitFirstLow? " does, ").orElse (fun _ => nxtSl.splitFirstLow? " do, ") then
        if nxtSl.startsWithLow "if " then
          if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
            if let some (actInstr, b1, ctx2) := parseSingleClause qp { ctx1 with lastPlayer? := some who } mayAct then
              let (v1?, ctxMid) := if b1 then let (v, c) := ctx2.allocVar; (some v, c) else (none, ctx2)
              if let some (onYes, _, ctx3) := parseSingleClause qp ctxMid afterIfDo then
                let mut onNo : Instruction := .noop
                let mut extra := 0
                let mut ctxNext := ctx3
                if idx + 2 < sents.size then
                  let s2 := cleanClause sents[idx + 2]!
                  let s2Sl := LowerSlice.of s2
                  let eStr? : Option String :=
                    (s2Sl.dropPrefixLow? "otherwise, ").orElse fun _ =>
                    if s2Sl.startsWithLow "if they didn't " || s2Sl.startsWithLow "if that player didn't " then
                      (s2Sl.splitFirstLow? ", ").map Prod.snd
                    else none
                  if let some eStr := eStr? then
                    if let some (eI, _, ctx4) := parseSingleClause qp ctx3 eStr then
                      onNo := eI; ctxNext := ctx4; extra := 1
                let combined := assembleBoundSteps #[(v1?, actInstr), (none, onYes)]
                return some { ctx := ctxNext, steps := steps.push (none, .optional who none combined onNo), idx := idx + 2 + extra }
      else if let some (_, afterIfDont) := (nxtSl.splitFirstLow? " don't, ").orElse (fun _ => nxtSl.splitFirstLow? " doesn't, ") then
        if nxtSl.startsWithLow "if " then
          if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
            let ml := lower mayAct
            let refersToTarget :=
              match ctx.lastSubject? with
              | some (.target _) =>
                ml == "exile it" || ml == "sacrifice it" || ml.startsWith "exile that " || ml.startsWith "sacrifice that "
              | _ => false
            let costNorm := replaceCardNameOutsideQuotes ((dropPrefixCI? mayAct "pay ").getD mayAct) cardName "this permanent"
            if !refersToTarget then
              if let some cost := parseCostSpec costNorm then
                if let some (onNo, _, ctx2) := parseSingleClause qp { ctx1 with lastPlayer? := some who } afterIfDont then
                  let instr :=
                    if ml.startsWith "pay " then Instruction.unlessPays who cost onNo
                    else Instruction.optional who (some cost) .noop onNo
                  return some { ctx := ctx2, steps := steps.push (none, instr), idx := idx + 2 }
            if let some (actInstr, _, ctx2) := parseSingleClause qp { ctx1 with lastPlayer? := some who } mayAct then
              if let some (onNo, _, ctx3) := parseSingleClause qp ctx2 afterIfDont then
                return some { ctx := ctx3, steps := steps.push (none, .optional who none actInstr onNo), idx := idx + 2 }

  return none

/-- Multi-sentence conditional & search/inspect-inside-conditional pairs (Sections 2h, 2i, 2j). -/
def tryParseConditionalPair? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let cardName := opts.cardName

  -- 2h. `"If <cond>, <then>. Otherwise, <else>."` AND `"<then> if <cond>.[ Otherwise, <else>.]"`
  if let some ifRest := sl.dropPrefixLow? "if " then
    if idx + 1 < sents.size then
      let nxt := cleanClause sents[idx + 1]!
      if let some elseStr := dropPrefixCI? nxt "otherwise, " then
        if let some (condStr, thenStr) := splitFirstUnquotedCI? ifRest ", " then
          if let some cond := parseInstrCondition? condStr cardName (some ctx) then
            if idx + 2 < sents.size && (lower (cleanClause sents[idx + 2]!)).startsWith "otherwise, " && (lower thenStr).startsWith "you may " then
              let ifElseStr := (dropPrefixCI? (cleanClause sents[idx + 2]!) "otherwise, ").getD ""
              let mayAct := (dropPrefixCI? thenStr "you may ").getD thenStr
              match parseSingleClause qp ctx mayAct,
                    parseSingleClause qp ctx elseStr,
                    parseSingleClause qp ctx ifElseStr with
              | some (aI, _, _), some (bI, _, _), some (cI, _, ctx3) =>
                return some { ctx := ctx3, steps := steps.push (none, .ifCond cond (.optional .you none aI bI) cI), idx := idx + 3 }
              | _, _, _ => pure ()
            if let some (tInstr, _, ctx1) := parseSingleClause qp ctx thenStr then
              if let some (eInstr, _, ctx2) := parseSingleClause qp ctx1 elseStr then
                return some { ctx := ctx2, steps := steps.push (none, .ifCond cond tInstr eInstr), idx := idx + 2 }
  if !sl.startsWithLow "if " && !sl.low.contains " on it if it's " then
    if let some (thenPart, condPart) := sl.splitLastLow? " if " then
      if lower condPart != "able" then
        if let some cond := parseInstrCondition? condPart cardName (some ctx) then
          if let some (tInstr, bT, ctx1) := parseSingleClause qp ctx thenPart then
            let mut eInstr : Instruction := .noop
            let mut ctxOut := ctx1
            let mut consumed := 1
            if idx + 1 < sents.size then
              if let some elseStr := dropPrefixCI? (cleanClause sents[idx + 1]!) "otherwise, " then
                if let some (ei, _, ctx2) := parseSingleClause qp ctx1 elseStr then
                  eInstr := ei; ctxOut := ctx2; consumed := 2
            let (v?, ctxA) := if bT then let (v, c) := ctxOut.allocVar; (some v, c) else (none, ctxOut)
            return some { ctx := ctxA, steps := steps.push (v?, .ifCond cond tInstr eInstr), idx := idx + consumed }

  -- 2i. `"If you do, search ..."` spanning multiple sentences
  if let some followStr := sl.dropPrefixLow? "if you do, " then
    if (lower followStr).startsWith "search " then
      let mut fakeSents : Array String := #[followStr]
      for k in [idx + 1 : sents.size] do
        fakeSents := fakeSents.push sents[k]!
      if let some (searchI, consumed, ctx1) := parseSearchLibrarySeq? ctx fakeSents 0 then
        let cond := Condition.stepSucceeded (ctx.lastActionVar?.getD ⟨0⟩)
        return some { ctx := ctx1, steps := steps.push (none, .ifCond cond searchI .noop), idx := idx + consumed }

  -- 2j. `"[Then ]If <cond>, <InspectLibrarySeq>"` spanning multiple sentences
  let sentNoThen := (sl.dropPrefixLow? "then ").getD sent
  if let some ifRest := dropPrefixCI? sentNoThen "if " then
    if let some (condStr, afterIf) := splitFirstUnquotedCI? ifRest ", " then
      let aLow := lower afterIf
      if aLow.startsWith "reveal " || aLow.startsWith "look at " || aLow.startsWith "exile cards " then
        if let some cond := parseInstrCondition? condStr cardName (some ctx) then
          let mut fakeSents : Array String := #[afterIf]
          for k in [idx + 1 : sents.size] do
            fakeSents := fakeSents.push sents[k]!
          if let some (inspI, consumed, ctx1) := parseInspectLibrarySeq? ctx fakeSents 0 then
            return some { ctx := ctx1, steps := steps.push (none, .ifCond cond inspI .noop), idx := idx + consumed }

  return none

/-- Post-step sentence modifiers that fold into the immediately preceding step,
plus `copyAndCast` and `mayCastOrPlay` + `If you don't` pairs (Sections 2k, 2l0, 2l0b). -/
def tryFoldPostStepModifier? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low
  let cardName := opts.cardName

  if !steps.isEmpty then
    let (v?, prev) := steps[steps.size - 1]!

    -- `"During that turn, power-up abilities can't be activated."`
    if sLow == "during that turn, power-up abilities can't be activated" then
      match prev with
      | .turn (.extraTurn who _) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .turn (.extraTurn who (some (.player (.forbidAbilityActivation .any .powerUp))))), idx := idx + 1 }
      | _ => pure ()

    -- `"It's still a land."`
    if sLow == "it's still a land" then
      let steps' := match prev with
        | .installEffect (.applyContinuous dur o mod) =>
          steps.set! (steps.size - 1) (v?, .installEffect (.applyContinuous dur o (keepTypesOnAnim mod)))
        | _ => steps
      return some { st with steps := steps', idx := idx + 1 }

    -- `"The flashback cost is equal to its mana cost."`
    if sLow == "the flashback cost is equal to its mana cost" then
      return some { st with idx := idx + 1 }

    -- `"It/They can't be regenerated."`
    if sLow == "it can't be regenerated" || sLow == "they can't be regenerated" then
      match prev with
      | .moveZone obj .graveyard .destroy mods =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .moveZone obj .graveyard .destroy { mods with cantBeRegenerated := true }), idx := idx + 1 }
      | _ => pure ()

    -- `"At the beginning of that combat, untap all creatures that attacked this turn."`
    if sLow == "at the beginning of that combat, untap all creatures that attacked this turn" then
      match prev with
      | .turn (.extraPhase .combat ac ap fm _) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .turn (.extraPhase .combat ac ap fm true)), idx := idx + 1 }
      | _ => pure ()

    -- `"It enters with X additional <c1> on it if it's <p1>..."`
    if sl.startsWithLow "it enters with " && sLow.contains " on it if it's " then
      let rest0 := (sl.dropPrefixLow? "it enters with ").getD ""
      let (bodyStr, xVal?) : String × Option ValueExpr :=
        match splitLastUnquotedCI? rest0 ", where x is " with
        | some (a, b) => (a, parseValueExpr b)
        | none => (rest0, none)
      let parts := bodyStr.splitOn " and "
      let mut condCtrs : Array (ObjectPred × CounterKind × ValueExpr) := #[]
      let mut allOk := !parts.isEmpty
      for part in parts do
        if let some (ctrRaw0, predRaw) := splitFirstUnquotedCI? part " on it if it's " then
          let ctrClean := ctrRaw0.replace " additional " " "
          let parsed? : Option (CounterKind × ValueExpr) :=
            (parseCounterSpec? ctrClean).orElse fun _ => Id.run do
              let cNoWord := ((dropSuffixCI? ctrClean " counters").orElse fun _ => dropSuffixCI? ctrClean " counter") |>.getD ""
              if cNoWord.isEmpty then return none
              let cws := splitWordsRaw cNoWord
              if cws.size < 2 then return none
              for kLen in #[1, 2] do
                if cws.size > kLen then
                  let kWords := (cws.extract (cws.size - kLen) cws.size).toList.map lower
                  if let some (k, consumed) := CounterKind.ofPrefix kWords then
                    if consumed == kLen then
                      let cntStr := String.intercalate " " (cws.extract 0 (cws.size - kLen)).toList
                      if let some v := (parseCountVal? cntStr).orElse (fun _ => parseValueExpr cntStr) then
                        return some (k, v)
              return none
          match parsed?, parseNounPhrase predRaw with
          | some (k, v0), some np =>
            let v := match xVal? with | some xv => substValueX xv v0 | none => v0
            condCtrs := condCtrs.push (np.filter.pred, k, v)
          | _, _ => allOk := false
        else allOk := false
      if allOk && !condCtrs.isEmpty then
        let patched? : Option Instruction :=
          match prev with
          | .moveZone obj dest rsn mods =>
            some (.moveZone obj dest rsn { mods with enterCountersIf := mods.enterCountersIf ++ condCtrs })
          | .optional w c (.moveZone obj dest rsn mods) noI mt =>
            some (.optional w c (.moveZone obj dest rsn { mods with enterCountersIf := mods.enterCountersIf ++ condCtrs }) noI mt)
          | _ => none
        if let some pI := patched? then
          return some { st with steps := steps.set! (steps.size - 1) (v?, pI), idx := idx + 1 }

    -- `"If you search your library this way, shuffle."`
    if sLow == "if you search your library this way, shuffle" || sLow == "if you searched your library this way, shuffle" then
      for k in [0 : steps.size] do
        let j := steps.size - 1 - k
        let (vj?, stj) := steps[j]!
        match stj with
        | .player (.searchLibrary spec) =>
          return some { st with steps := steps.set! j (vj?, .player (.searchLibrary { spec with shuffle := true })), idx := idx + 1 }
        | .optional who cost? (.player (.searchLibrary spec)) onNo =>
          return some { st with steps := steps.set! j (vj?, .optional who cost? (.player (.searchLibrary { spec with shuffle := true })) onNo), idx := idx + 1 }
        | _ => pure ()

    -- `"pay life equal to its mana value rather than pay its mana cost"`
    if sLow.contains "pay life equal to its mana value rather than pay its mana cost" then
      match prev with
      | .stack (.mayCastOrPlay o gpp) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .stack (.mayCastOrPlay o { gpp with payLifeInsteadOfMana := true })), idx := idx + 1 }
      | .moveZone obj .exile .exile mods =>
        if let some gpp := mods.grantPlayPerm? then
          return some { st with steps := steps.set! (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with grantPlayPerm? := some { gpp with payLifeInsteadOfMana := true } }), idx := idx + 1 }
      | _ => pure ()

    -- `"If an instant or sorcery spell cast this way would be put into your graveyard, exile it instead."`
    if sLow.contains "spell cast this way would be put into" && sLow.contains "exile it instead" then
      match prev with
      | .stack (.mayCastOrPlay o gpp) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .stack (.mayCastOrPlay o { gpp with exileOnResolveInstead := true })), idx := idx + 1 }
      | _ => pure ()

    -- Trailing `"put/shuffle the rest ..."`
    let sLowRestCore :=
      let s1 := (sl.dropPrefixLow? "then ").map lower |>.getD sLow
      let s1Sl := LowerSlice.of s1
      (s1Sl.dropPrefixLow? "that player ").orElse (fun _ =>
      (s1Sl.dropPrefixLow? "they ").orElse (fun _ =>
      s1Sl.dropPrefixLow? "each opponent ")) |>.getD s1
    if sLowRestCore.startsWith "put the rest " || sLowRestCore.startsWith "puts the rest " ||
        sLowRestCore.startsWith "shuffle the rest " || sLowRestCore.startsWith "shuffles the rest " then
      let rp : RestPlacement :=
        if sLow.contains "random order" then .bottomRandom
        else if sLow.contains "bottom" then .bottomAnyOrder
        else if sLow.contains "shuffle" then .shuffleIntoLibrary
        else .graveyard
      let mut sawMayCast := false
      let mut inspVar? : Option VarId := none
      for k in [0 : steps.size] do
        let j := steps.size - 1 - k
        let (vj?, stj) := steps[j]!
        match stj with
        | .stack (.mayCastOrPlay ..) => sawMayCast := true
        | .player (.inspectLibrary spec) =>
          if sawMayCast then
            inspVar? := vj?; break
          else
            return some { st with steps := steps.set! j (vj?, .player (.inspectLibrary { spec with rest := rp })), idx := idx + 1 }
        | .moveZone (.topOfLibrary ..) .exile _ _ =>
          if sawMayCast then inspVar? := vj?; break
        | _ => pure ()
      if let some v := inspVar? then
        let dest : DestZoneSpec :=
          match rp with
          | .bottomRandom => .library .owner .bottomRandom
          | .bottomAnyOrder => .library .owner .bottom
          | .shuffleIntoLibrary => .library .owner .top
          | _ => .graveyard
        let mods : MoveMods := if rp == .shuffleIntoLibrary then { shuffleAfter := true } else {}
        return some { st with steps := steps.push (none, .moveZone (.stepObjects v) dest .put mods), idx := idx + 1 }

    -- `"Damage can't be prevented."`
    if sLow == "damage can't be prevented" then
      match prev with
      | .damage (.deal src to amt fl) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .damage (.deal src to amt { fl with cantBePrevented := true })), idx := idx + 1 }
      | _ => pure ()

    -- `"You may choose new targets for the copy/copies."`
    if sLow == "you may choose new targets for the copy" || sLow == "you may choose new targets for the copies" then
      match prev with
      | .stack (.copyStackObject o n _) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .stack (.copyStackObject o n true)), idx := idx + 1 }
      | .installEffect (.createDelayedTrigger spec) =>
        match spec.effect.body with
        | .stack (.copyStackObject o n _) =>
          let spec' := { spec with effect := { spec.effect with body := .stack (.copyStackObject o n true) } }
          return some { st with steps := steps.set! (steps.size - 1) (v?, .installEffect (.createDelayedTrigger spec')), idx := idx + 1 }
        | _ => pure ()
      | _ => pure ()

    -- Counter-exile / counter-free-cast modifiers
    if sl.startsWithLow "if that spell is countered this way, exile it" ||
        sl.startsWithLow "if a permanent spell is countered this way, exile it" then
      match prev with
      | .stack (.counterStack o _ fc) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .stack (.counterStack o true fc)), idx := idx + 1 }
      | _ => pure ()
    if sLow == "if it's a permanent card, you may cast it without paying its mana cost" ||
        sLow == "if it is a permanent card, you may cast it without paying its mana cost" ||
        sLow == "you may cast that card without paying its mana cost for as long as it remains exiled" then
      match prev with
      | .stack (.counterStack o ex _) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .stack (.counterStack o ex true)), idx := idx + 1 }
      | _ => pure ()

    -- `"A spell cast this way costs {N} more to cast."`
    if let some costTail := sl.dropPrefixLow? "a spell cast this way costs " then
      if let some manaStr := dropSuffixCI? costTail " more to cast" then
        if let some mc := parseManaCost? manaStr then
          let extraGen := match mc.symbols.toList with | [.generic n] => n | _ => 0
          if extraGen > 0 then
            let patchGpp (gpp : GrantPlayPermSpec) : GrantPlayPermSpec :=
              { gpp with extraGenericCost := gpp.extraGenericCost + extraGen }
            let patched? : Option Instruction :=
              match prev with
              | .stack (.mayCastOrPlay o gpp) => some (.stack (.mayCastOrPlay o (patchGpp gpp)))
              | .moveZone obj .exile .exile mods =>
                mods.grantPlayPerm?.map fun gpp => .moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchGpp gpp) }
              | .optional w none (.moveZone obj .exile .exile mods) .noop =>
                mods.grantPlayPerm?.map fun gpp => .optional w none (.moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchGpp gpp) }) .noop
              | .forEach it fv (.moveZone obj .exile .exile mods) =>
                mods.grantPlayPerm?.map fun gpp => .forEach it fv (.moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchGpp gpp) })
              | _ => none
            if let some pInstr := patched? then
              return some { st with steps := steps.set! (steps.size - 1) (v?, pInstr), idx := idx + 1 }

    -- `"If you can't, <fallback>."` / `"If not (you do), <fallback>."`
    let cantRest? :=
      (sl.dropPrefixLow? "if you can't, ").orElse fun _ =>
      (sl.dropPrefixLow? "if not (you do), ").orElse fun _ =>
      (sl.dropPrefixLow? "if you don't draw a card this way, ").orElse fun _ =>
      sl.dropPrefixLow? "if you didn't draw a card this way, "
    if let some fbStr := cantRest? then
      let (vBind, ctxA, needPatch) :=
        match v? with
        | some v => (v, ctx, false)
        | none =>
          let (v, c) := ctx.allocVar
          (v, c, true)
      if let some (fbInstr, fbBind, ctx1) := parseSingleClause qp ctxA fbStr then
        let steps1 := if needPatch then steps.set! (steps.size - 1) (some vBind, prev) else steps
        let (vFb?, ctx2) := if fbBind then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
        return some { ctx := ctx2, steps := steps1.push (vFb?, .ifCond (.not (.stepSucceeded vBind)) fbInstr .noop), idx := idx + 1 }

    -- `"It gains <kws>[ until end of turn]."` folding into preceding `CreateOp.tokens`
    let kwGrantTail? : Option String :=
      (sl.dropPrefixLow? "they gain ").orElse fun _ =>
      (sl.dropPrefixLow? "it gains ").orElse fun _ =>
      (sl.dropPrefixLow? "those tokens gain ").orElse fun _ =>
      sl.dropPrefixLow? "that token gains "
    if let some kwTail0 := kwGrantTail? then
      let kwTail := (dropSuffixCI? kwTail0 " until end of turn").getD kwTail0
      if let some kws := parseKeywordList? kwTail then
        match prev with
        | .create (.tokens w c sp m) =>
          return some { st with steps := steps.set! (steps.size - 1) (v?, .create (.tokens w c sp { m with grantKeywordsUntilEot := m.grantKeywordsUntilEot ++ kws })), idx := idx + 1 }
        | .forEach it fv (.create (.tokens w c sp m)) =>
          return some { st with steps := steps.set! (steps.size - 1) (v?, .forEach it fv (.create (.tokens w c sp { m with grantKeywordsUntilEot := m.grantKeywordsUntilEot ++ kws }))), idx := idx + 1 }
        | _ => pure ()

    -- Delayed token sacrifice/exile folding
    if sl.startsWithLow "sacrifice it at the beginning of the next end step" ||
        sl.startsWithLow "sacrifice them at the beginning of the next end step" ||
        sl.startsWithLow "sacrifice that token at the beginning of the next end step" ||
        sl.startsWithLow "sacrifice those tokens at the beginning of the next end step" ||
        sl.startsWithLow "exile it at the beginning of the next end step" ||
        sl.startsWithLow "exile them at the beginning of the next end step" ||
        sl.startsWithLow "exile that token at the beginning of the next end step" ||
        sl.startsWithLow "exile those tokens at the beginning of the next end step" ||
        sLow == "at the beginning of the next end step, sacrifice it" ||
        sLow == "at the beginning of the next end step, sacrifice them" ||
        sLow == "at the beginning of the next end step, exile it" ||
        sLow == "at the beginning of the next end step, exile them" ||
        sLow == "exile it at end of combat" || sLow == "exile them at end of combat" ||
        sLow == "exile that token at end of combat" || sLow == "exile those tokens at end of combat" ||
        sLow == "sacrifice it at end of combat" || sLow == "sacrifice them at end of combat" ||
        sLow == "sacrifice that token at end of combat" || sLow == "sacrifice those tokens at end of combat" then
      let isSac := sLow.contains "sacrifice "
      let isEoc := sLow.contains "end of combat"
      let da? : Option DelayedTokenAction :=
        if isEoc && !isSac then some .exileAtEndOfCombat
        else if !isSac then some .exileAtEndStep
        else if let some (_, uStr) := sl.splitFirstLow? " unless " then
          (parseInstrCondition? uStr cardName (some ctx)).map .sacrificeAtEndStepUnless
        else if !isEoc then some .sacrificeAtEndStep
        else none
      if let some da := da? then
        for k in [0 : steps.size] do
          let j := steps.size - 1 - k
          let (vj?, prevj) := steps[j]!
          match prevj with
          | .create (.tokens w c sp m) =>
            return some { st with steps := steps.set! j (vj?, .create (.tokens w c sp { m with delayedAction? := some da })), idx := idx + 1 }
          | .forEach it fv (.create (.tokens w c sp m)) =>
            return some { st with steps := steps.set! j (vj?, .forEach it fv (.create (.tokens w c sp { m with delayedAction? := some da }))), idx := idx + 1 }
          | _ => pure ()
      let obj := ctx.lastSubject?.getD (.target (ctx.lastTargetSlot?.getD 0))
      let pat : TriggerPattern :=
        if isEoc then .stepBegins .endOfCombat (.player .any)
        else .stepEachEndStep
      let baseBody : Instruction :=
        if isSac then .moveZone obj .graveyard .sacrifice {}
        else .moveZone obj .exile .exile {}
      let delBody? : Option Instruction :=
        if let some (_, uStr) := sl.splitFirstLow? " unless " then
          let paySplit? :=
            (splitFirstUnquotedCI? uStr " pays ").orElse fun _ => splitFirstUnquotedCI? uStr " pay "
          match paySplit? with
          | some (payerStr, costStr) =>
            match parsePlayerWithCtx ctx payerStr, parseCostSpec costStr with
            | some (payer, _), some cost => some (.unlessPays payer cost baseBody)
            | _, _ =>
              (parseInstrCondition? uStr cardName (some ctx)).map fun cond =>
                .ifCond (.not cond) baseBody .noop
          | none =>
            (parseInstrCondition? uStr cardName (some ctx)).map fun cond =>
              .ifCond (.not cond) baseBody .noop
        else some baseBody
      if let some delBody := delBody? then
        return some {
          st with
          steps := steps.push (none, .installEffect (.createDelayedTrigger {
            pattern := pat
            duration := if isEoc then .untilEndOfCombat else .untilEndOfTurn
            oneShot := true
            effect := { targets := .none, body := delBody }
          }))
          idx := idx + 1
        }

    -- Conditional exile-return-exile folding
    if sl.startsWithLow "if " && sLow.contains ", return it " then
      match prev with
      | .moveZone obj .exile .exile mods =>
        if mods.delayedReturn?.isNone then
          let parseMvLePred? (rawP : String) : Option ObjectPred :=
            let pSl := LowerSlice.ofClean rawP
            let mvTail? :=
              (pSl.dropPrefixLow? "permanent with mana value ").orElse fun _ =>
              (pSl.dropPrefixLow? "that permanent's mana value was ").orElse fun _ =>
              (pSl.dropPrefixLow? "that card's mana value was ").orElse fun _ =>
              pSl.dropPrefixLow? "its mana value was "
            match mvTail? with
            | some rest =>
              match dropSuffixCI? rest " or less" with
              | some nStr => (parseNatWord? nStr).map fun n => .stat .manaValue .le (.const (Int.ofNat n))
              | none => none
            | none => (parseNounPhrase rawP).map (·.filter.pred)
          let (condRaw?, retPart?, consumedN) : Option String × Option String × Nat :=
            if let some (beforeRet, afterRet) := sl.splitFirstLow? ", return it " then
              let condBody :=
                ((dropPrefixCI? beforeRet "if it is ").orElse fun _ =>
                 dropPrefixCI? beforeRet "if ") |>.getD beforeRet
              if (lower afterRet).contains "then exile it at the beginning of the next end step" then
                (some condBody, some afterRet, 1)
              else if idx + 1 < sents.size &&
                  lower (cleanClause sents[idx + 1]!) == "exile it at the beginning of the next end step" then
                (some condBody, some afterRet, 2)
              else (none, none, 0)
            else (none, none, 0)
          match condRaw?, retPart? with
          | some cRaw, some rPart =>
            if let some pred := parseMvLePred? cRaw then
              let rl := lower rPart
              let tap := rl.contains " tapped"
              let retOwner : DestOwnerSpec := if rl.contains "under your control" then .controller else .owner
              let dr : DelayedReturnSpec := .returnIfThenExileAtEndStep pred tap retOwner
              return some { st with steps := steps.set! (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with delayedReturn? := some dr }), idx := idx + consumedN }
          | _, _ => pure ()
      | _ => pure ()

    -- `"Return it/them to the battlefield ... at the beginning of the next end step"`
    let sLowNoThen :=
      (sl.dropPrefixLow? "then ").orElse (fun _ => sl.dropPrefixLow? "if you do, ") |>.map lower |>.getD sLow
    if (sLowNoThen.startsWith "return it to the battlefield" || sLowNoThen.startsWith "return it onto the battlefield" ||
        sLowNoThen.startsWith "return them to the battlefield" || sLowNoThen.startsWith "return them onto the battlefield" ||
        sLowNoThen.startsWith "return that card to the battlefield" || sLowNoThen.startsWith "return those cards to the battlefield" ||
        sLowNoThen.startsWith "return those cards onto the battlefield" || sLowNoThen.startsWith "return those lands to the battlefield" ||
        sLowNoThen.startsWith "return those lands onto the battlefield") &&
        sLowNoThen.contains "at the beginning of the next end step" then
      match prev with
      | .moveZone obj .exile .exile mods =>
        if mods.delayedReturn?.isNone then
          let tap := sLowNoThen.contains " tapped"
          let retOwner : DestOwnerSpec := if sLowNoThen.contains "under your control" then .controller else .owner
          let dr : DelayedReturnSpec := .atNextEndStep tap retOwner
          return some { st with steps := steps.set! (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with delayedReturn? := some dr }), idx := idx + 1 }
      | _ => pure ()

    -- Trailing play-permission sentence folding into preceding exile `MoveZone`
    let nextBlocksFold :=
      idx + 1 < sents.size &&
      let ns := lower (cleanClause sents[idx + 1]!)
      ns.startsWith "if you don't, " || ns.startsWith "if not (you do), " ||
      ns.startsWith "put the rest " || ns.startsWith "shuffle the rest " ||
      ns.contains "puts the rest " || ns.contains "put the rest " ||
      ns.startsWith "put those cards "
    if !nextBlocksFold then
      let normHandOwner (obj : ObjectExpr) (gpp : GrantPlayPermSpec) : GrantPlayPermSpec :=
        match obj, gpp.beneficiary? with
        | .inZones { zones := #[.hand], owner := .ofPlayer handOwner } _, some (.ownerOf _) =>
          { gpp with beneficiary? := if handOwner == .you then none else some handOwner }
        | _, _ => gpp
      match prev, v? with
      | .moveZone obj .exile .exile mods, some prevV =>
        if mods.grantPlayPerm?.isNone then
          if let some (playObj, gpp0, ctx1) := parseGrantPlayPermClause? ctx sent then
            if playObj == .stepObjects prevV || playObj == obj then
              let gpp := normHandOwner obj gpp0
              return some { ctx := ctx1, steps := steps.set! (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with grantPlayPerm? := some gpp }), idx := idx + 1 }
      | .optional w none (.moveZone obj .exile .exile mods) .noop, _ =>
        if mods.grantPlayPerm?.isNone then
          if let some (_, gpp0, ctx1) := parseGrantPlayPermClause? ctx sent then
            let gpp := normHandOwner obj gpp0
            return some { ctx := ctx1, steps := steps.set! (steps.size - 1) (v?, .optional w none (.moveZone obj .exile .exile { mods with grantPlayPerm? := some gpp }) .noop), idx := idx + 1 }
      | .forEach it fv (.moveZone obj .exile .exile mods), _ =>
        if mods.grantPlayPerm?.isNone then
          if let some (_, gpp0, ctx1) := parseGrantPlayPermClause? ctx sent then
            let gpp := normHandOwner obj gpp0
            return some { ctx := ctx1, steps := steps.set! (steps.size - 1) (v?, .forEach it fv (.moveZone obj .exile .exile { mods with grantPlayPerm? := some gpp })), idx := idx + 1 }
      | _, _ => pure ()

  -- 2l0. `"Copy those [exiled] cards. You may cast ..."` -> `copyAndCast := true`
  if (sLow == "copy those cards" || sLow == "copy those exiled cards") && idx + 1 < sents.size &&
      !(lower sents[idx + 1]!).contains "the objects from step " then
    if let some (playObj, gpp, ctx1) := parseGrantPlayPermClause? ctx sents[idx + 1]! then
      return some { ctx := ctx1, steps := steps.push (none, .stack (.mayCastOrPlay playObj { gpp with copyAndCast := true })), idx := idx + 2 }

  -- 2l0b. `"You may cast/play <obj>. If you don't, <consequence>."`
  if idx + 1 < sents.size then
    let nextS := sents[idx + 1]!
    let negBody? :=
      (dropPrefixCI? nextS "if you don't, ").orElse fun _ =>
        dropPrefixCI? nextS "if not (you do), "
    if let some consStr := negBody? then
      if let some (playObj, gpp, ctx1) := parseGrantPlayPermClause? ctx sent then
        let (vCast, ctx2) := ctx1.allocLoopVar
        if let some (consInstr, _, ctx3) := parseSingleClause qp ctx2 consStr then
          return some {
            ctx := ctx3
            steps := steps.push (some vCast, .stack (.mayCastOrPlay playObj gpp))
                          |>.push (none, .ifCond (.not (.stepSucceeded vCast)) consInstr .noop)
            idx := idx + 2
          }

  return none

/-- Final canonical normalization of an assembled `Instruction` body. -/
def finalizeEffectBody (steps : Array (Option VarId × Instruction)) : Instruction :=
  let body0 := normalizeBoundVars (assembleBoundSteps steps)
  let body0' : Instruction :=
    match body0 with
    | .bind v (.moveZone o (.hand .controller) .returnToHand mods) (.life (.gain .you (.stepMetric .sumPower v'))) =>
      if v == v' then
        .bind v (.moveZone o (.hand .owner) .returnToHand mods) (.life (.gain .you (.stepMetric .sumPower v')))
      else body0
    | _ => body0
  match body0' with
  | .seq #[.installEffect (.applyContinuous dur1 aff1 m1), .installEffect (.applyContinuous dur2 aff2 m2)] =>
    if dur1 == dur2 && aff1 == aff2 then
      .installEffect (.applyContinuous dur1 aff1 (.all #[m1, m2]))
    else body0'
  | _ => body0'

end Mtg.Engine.Parser
