import Mtg.Engine.Card.Parser.InstructionClause

/-!
# Stage-4b-iii Post-Step Modifiers & Follow-Up Pairs (`InstructionPostModifiers`)

Post-step sentence modifiers that fold into the immediately preceding step
(`tryFoldPostStepModifier?`), plus `copyAndCast` and `mayCastOrPlay` +
`"If you don't"` pairs, compiling in parallel with `InstructionCombinators`,
`InstructionModal`, and `InstructionIdioms`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

@[noinline] private def tryFoldEnterCountersIf? (steps : Array (Option VarId × Instruction))
    (hsteps : 0 < steps.size)
    (v? : Option VarId) (prev : Instruction) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let rest0 := ((sl.dropPrefixLow? "it enters with ").orElse fun _ => sl.dropPrefixLow? "each of them enters with ") |>.getD ""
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
      | .moveZone obj .exile .exile mods =>
        match mods.delayedReturn? with
        | some (.atNextEndStep tap u tif ec ic ecIf) =>
          some (.moveZone obj .exile .exile { mods with delayedReturn? := some (.atNextEndStep tap u tif ec ic (ecIf ++ condCtrs)) })
        | _ => some (.moveZone obj .exile .exile { mods with enterCountersIf := mods.enterCountersIf ++ condCtrs })
      | .moveZone obj dest rsn mods =>
        some (.moveZone obj dest rsn { mods with enterCountersIf := mods.enterCountersIf ++ condCtrs })
      | .optional w c (.moveZone obj dest rsn mods) noI mt =>
        some (.optional w c (.moveZone obj dest rsn { mods with enterCountersIf := mods.enterCountersIf ++ condCtrs }) noI mt)
      | _ => none
    if let some pI := patched? then
      return some { st with steps := steps.set (steps.size - 1) (v?, pI) (by omega), idx := st.idx + 1 }
  return none

@[noinline] private def tryFoldRestPlacement? (steps : Array (Option VarId × Instruction))
    (sl : LowerSlice) (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let sLow := sl.low
  let sLowRestCore :=
    let s1 := (sl.dropPrefixLow? "then ").map lower |>.getD sLow
    let s1Sl := LowerSlice.of s1
    (s1Sl.dropPrefixLow? "that player ").orElse (fun _ =>
    (s1Sl.dropPrefixLow? "they ").orElse (fun _ =>
    s1Sl.dropPrefixLow? "each opponent ")) |>.getD s1
  if !(sLowRestCore.startsWith "put the rest " || sLowRestCore.startsWith "puts the rest " ||
      sLowRestCore.startsWith "shuffle the rest " || sLowRestCore.startsWith "shuffles the rest ") then
    return none
  let rp : RestPlacement :=
    if sLow.contains "random order" then .bottomRandom
    else if sLow.contains "bottom" then .bottomAnyOrder
    else if sLow.contains "shuffle" then .shuffleIntoLibrary
    else if sLow.contains "into your hand" || sLow.contains "to your hand" then .hand
    else .graveyard
  let mut sawMayCast := false
  let mut inspVar? : Option VarId := none
  for k in [0 : steps.size] do
    let j := steps.size - 1 - k
    if hj : j < steps.size then
      let (vj?, stj) := steps[j]
      match stj with
      | .stack (.mayCastOrPlay ..) => sawMayCast := true
      | .player (.inspectLibrary spec) =>
        if sawMayCast then
          inspVar? := vj?; break
        else
          return some { st with steps := steps.set j (vj?, .player (.inspectLibrary { spec with rest := rp })) hj, idx := st.idx + 1 }
      | .moveZone (.topOfLibrary ..) .exile _ _ =>
        if sawMayCast then inspVar? := vj?; break
      | _ => pure ()
  if let some v := inspVar? then
    let dest : DestZoneSpec :=
      match rp with
      | .bottomRandom => .library .owner .bottomRandom
      | .bottomAnyOrder => .library .owner .bottom
      | .shuffleIntoLibrary => .library .owner .top
      | .hand => .hand .controller
      | _ => .graveyard
    let mods : MoveMods := if rp == .shuffleIntoLibrary then { shuffleAfter := true } else {}
    return some { st with steps := steps.push (none, .moveZone (.stepObjects v) dest .put mods), idx := st.idx + 1 }
  return none

@[noinline] private def tryFoldExtraGenericCost? (steps : Array (Option VarId × Instruction))
    (hsteps : 0 < steps.size)
    (v? : Option VarId) (prev : Instruction) (costTail : String) (st : EffectLoopState)
    (opponentOnly : Bool := false) :
    Option EffectLoopState := do
  let (manaStr, isLess) ←
    match dropSuffixCI? costTail " more to cast" with
    | some s => some (s, false)
    | none => (dropSuffixCI? costTail " less to cast").map (·, true)
  let mc ← parseManaCost? manaStr
  let genAmt := match mc.symbols.toList with | [.generic n] => n | _ => 0
  guard (genAmt > 0)
  let patchGpp (gpp : GrantPlayPermSpec) : GrantPlayPermSpec :=
    if isLess then { gpp with reduceGenericCost := gpp.reduceGenericCost + genAmt }
    else { gpp with
      extraGenericCost := gpp.extraGenericCost + genAmt
      extraGenericCostOpponentOnly := gpp.extraGenericCostOpponentOnly || opponentOnly }
  let pInstr ←
    match prev with
    | .stack (.mayCastOrPlay o gpp) => some (.stack (.mayCastOrPlay o (patchGpp gpp)))
    | .moveZone obj .exile .exile mods =>
      mods.grantPlayPerm?.map fun gpp => .moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchGpp gpp) }
    | .optional w none (.moveZone obj .exile .exile mods) .noop =>
      mods.grantPlayPerm?.map fun gpp => .optional w none (.moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchGpp gpp) }) .noop
    | .forEach it fv (.moveZone obj .exile .exile mods) =>
      mods.grantPlayPerm?.map fun gpp => .forEach it fv (.moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchGpp gpp) })
    | _ => none
  return { st with steps := steps.set (steps.size - 1) (v?, pInstr) (by omega), idx := st.idx + 1 }

@[noinline] private def tryFoldCantFallback? (qp : QuotedAbilityParsers) (ctx : DiscourseCtx)
    (steps : Array (Option VarId × Instruction)) (hsteps : 0 < steps.size)
    (v? : Option VarId) (prev : Instruction)
    (fbStr : String) (st : EffectLoopState) : Option EffectLoopState := do
  let (vBind, ctxA, needPatch) :=
    match v? with
    | some v => (v, ctx, false)
    | none =>
      let (v, c) := ctx.allocVar
      (v, c, true)
  let (fbInstr, fbBind, ctx1) ← parseSingleClause qp ctxA fbStr
  let steps1 := if needPatch then steps.set (steps.size - 1) (some vBind, prev) (by omega) else steps
  let (vFb?, ctx2) := if fbBind then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
  return { ctx := ctx2, steps := steps1.push (vFb?, .ifCond (.not (.stepSucceeded vBind)) fbInstr .noop), idx := st.idx + 1 }

@[noinline] private def tryFoldDelayedTokenAction? (ctx : DiscourseCtx) (cardName : String)
    (steps : Array (Option VarId × Instruction)) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let sLow := sl.low
  if !(sl.startsWithLow "sacrifice it at the beginning of the next end step" ||
      sl.startsWithLow "sacrifice them at the beginning of the next end step" ||
      sl.startsWithLow "sacrifice that creature at the beginning of the next end step" ||
      sl.startsWithLow "sacrifice the creature at the beginning of the next end step" ||
      sl.startsWithLow "sacrifice that token at the beginning of the next end step" ||
      sl.startsWithLow "sacrifice the token at the beginning of the next end step" ||
      sl.startsWithLow "sacrifice those tokens at the beginning of the next end step" ||
      sl.startsWithLow "sacrifice the tokens at the beginning of the next end step" ||
      sl.startsWithLow "sacrifice it at the beginning of the next upkeep" ||
      sl.startsWithLow "sacrifice them at the beginning of the next upkeep" ||
      sl.startsWithLow "sacrifice that token at the beginning of the next upkeep" ||
      sl.startsWithLow "sacrifice those tokens at the beginning of the next upkeep" ||
      sl.startsWithLow "sacrifice it at the beginning of your next end step" ||
      sl.startsWithLow "sacrifice them at the beginning of your next end step" ||
      sl.startsWithLow "sacrifice that token at the beginning of your next end step" ||
      sl.startsWithLow "destroy it at the beginning of the next end step" ||
      sl.startsWithLow "destroy them at the beginning of the next end step" ||
      sl.startsWithLow "destroy that token at the beginning of the next end step" ||
      sl.startsWithLow "destroy the token at the beginning of the next end step" ||
      sl.startsWithLow "destroy those tokens at the beginning of the next end step" ||
      sl.startsWithLow "destroy the tokens at the beginning of the next end step" ||
      sl.startsWithLow "exile it at the beginning of the next end step" ||
      sl.startsWithLow "exile them at the beginning of the next end step" ||
      sl.startsWithLow "exile that token at the beginning of the next end step" ||
      sl.startsWithLow "exile the token at the beginning of the next end step" ||
      sl.startsWithLow "exile those tokens at the beginning of the next end step" ||
      sl.startsWithLow "exile the tokens at the beginning of the next end step" ||
      sLow == "at the beginning of the next end step, sacrifice it" ||
      sLow == "at the beginning of the next end step, sacrifice them" ||
      sLow == "at the beginning of the next end step, sacrifice that creature" ||
      sLow == "at the beginning of the next end step, destroy it" ||
      sLow == "at the beginning of the next end step, destroy them" ||
      sLow == "at the beginning of the next end step, exile it" ||
      sLow == "at the beginning of the next end step, exile them" ||
      sl.startsWithLow "at the beginning of the next end step, exile it unless " ||
      sl.startsWithLow "at the beginning of the next end step, exile them unless " ||
      sl.startsWithLow "at the beginning of the next end step, exile that token unless " ||
      sl.startsWithLow "at the beginning of the next end step, exile the token unless " ||
      sl.startsWithLow "at the beginning of the next end step, exile those tokens unless " ||
      sLow == "at the beginning of your next end step, exile it" ||
      sLow == "at the beginning of your next end step, exile them" ||
      sLow == "at the beginning of your next end step, sacrifice it" ||
      sLow == "at the beginning of your next end step, sacrifice them" ||
      sLow == "exile it at end of combat" || sLow == "exile them at end of combat" ||
      sLow == "exile that token at end of combat" || sLow == "exile those tokens at end of combat" ||
      sLow == "exile the token at end of combat" || sLow == "exile the tokens at end of combat" ||
      sLow == "sacrifice it at end of combat" || sLow == "sacrifice them at end of combat" ||
      sLow == "sacrifice that token at end of combat" || sLow == "sacrifice those tokens at end of combat") then
    return none
  let isSac := sLow.contains "sacrifice "
  let isDest := sLow.contains "destroy "
  let isEoc := sLow.contains "end of combat"
  let isUpk := sLow.contains "next upkeep"
  let isYourEnd := sLow.contains "your next end step"
  let da? : Option DelayedTokenAction :=
    if isYourEnd then none
    else if isUpk && isSac then some .sacrificeAtNextUpkeep
    else if isDest && !isEoc then some .destroyAtEndStep
    else if isEoc && !isSac then some .exileAtEndOfCombat
    else if !isSac then
      if let some (_, uStr) := sl.splitFirstLow? " unless " then
        (parseInstrCondition? uStr cardName (some ctx)).map .exileAtEndStepUnless
      else some .exileAtEndStep
    else if let some (_, uStr) := sl.splitFirstLow? " unless " then
      (parseInstrCondition? uStr cardName (some ctx)).map .sacrificeAtEndStepUnless
    else if !isEoc then some .sacrificeAtEndStep
    else if isEoc && isSac then some .sacrificeAtEndOfCombat
    else none
  if let some da := da? then
    for k in [0 : steps.size] do
      let j := steps.size - 1 - k
      if hj : j < steps.size then
        let (vj?, prevj) := steps[j]
        match prevj with
        | .create (.tokens w c sp m) =>
          return some { st with steps := steps.set j (vj?, .create (.tokens w c sp { m with delayedAction? := some da })) hj, idx := st.idx + 1 }
        | .bind bv s1 (.create (.tokens w c sp m)) =>
          return some { st with steps := steps.set j (vj?, .bind bv s1 (.create (.tokens w c sp { m with delayedAction? := some da }))) hj, idx := st.idx + 1 }
        | .forEach it fv (.create (.tokens w c sp m)) =>
          return some { st with steps := steps.set j (vj?, .forEach it fv (.create (.tokens w c sp { m with delayedAction? := some da }))) hj, idx := st.idx + 1 }
        | .optional ow oc (.create (.tokens w c sp m)) oElse om =>
          return some { st with steps := steps.set j (vj?, .optional ow oc (.create (.tokens w c sp { m with delayedAction? := some da })) oElse om) hj, idx := st.idx + 1 }
        | .optional ow oc (.bind bv s1 (.create (.tokens w c sp m))) oElse om =>
          return some { st with steps := steps.set j (vj?, .optional ow oc (.bind bv s1 (.create (.tokens w c sp { m with delayedAction? := some da }))) oElse om) hj, idx := st.idx + 1 }
        | .installEffect (.createDelayedTrigger dt) =>
          match dt.effect.body with
          | .create (.tokens w c sp m) =>
            let dt' := { dt with effect := { dt.effect with body := .create (.tokens w c sp { m with delayedAction? := some da }) } }
            return some { st with steps := steps.set j (vj?, .installEffect (.createDelayedTrigger dt')) hj, idx := st.idx + 1 }
          | _ => pure ()
        | _ => pure ()
  let obj := ctx.lastSubject?.orElse (fun _ => ctx.lastActionVar?.map .stepObjects) |>.getD (.target (ctx.lastTargetSlot?.getD 0))
  let pat : TriggerPattern :=
    if isEoc then .stepBegins .endOfCombat (.player .any)
    else if sLow.contains "your next end step" then .stepYourEndStep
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
        duration := if isEoc then .untilEndOfCombat else if isYourEnd then .indefinite else .untilEndOfTurn
        oneShot := true
        effect := { targets := .none, body := delBody }
      }))
      idx := st.idx + 1
    }
  return none

@[noinline] private def tryFoldDelayedExileReturn? (sents : Array String) (sl : LowerSlice)
    (steps : Array (Option VarId × Instruction)) (hsteps : 0 < steps.size)
    (v? : Option VarId) (prev : Instruction)
    (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let idx := st.idx
  let sLow := sl.low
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
            else if (sents[idx + 1]?.map (fun s =>
                lower (cleanClause s) == "exile it at the beginning of the next end step")).getD false then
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
            return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with delayedReturn? := some dr }) (by omega), idx := idx + consumedN }
        | _, _ => pure ()
    | _ => pure ()

  -- `"At the beginning of the next end step, you may pay <cost>. If you don't, return that card/it to the battlefield ..."` (`Koya, Death from Above`)
  if let some payStr := sl.dropPrefixLow? "at the beginning of the next end step, you may pay " then
    if h1 : idx + 1 < sents.size then
      let nxtLow := lower (cleanClause sents[idx + 1])
      if let some retTail := dropPrefixCI? nxtLow "if you don't, " then
        if retTail.startsWith "return that card to the battlefield" || retTail.startsWith "return that card onto the battlefield" ||
            retTail.startsWith "return it to the battlefield" || retTail.startsWith "return it onto the battlefield" then
          if let some cost := parseCostSpec payStr then
            match prev with
            | .moveZone obj .exile .exile mods =>
              if mods.delayedReturn?.isNone then
                let tap := retTail.contains " tapped"
                let retOwner : DestOwnerSpec := if retTail.contains "under your control" then .controller else .owner
                let dr : DelayedReturnSpec := .atNextEndStepUnlessPays cost tap retOwner
                return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with delayedReturn? := some dr }) (by omega), idx := idx + 2 }
            | _ => pure ()

  -- `"Return it/them to the battlefield ... [at the beginning of the next end step]"`
  -- and `"At the beginning of the next end step, return it/them to the battlefield ..."` (`Mystifying Maze`)
  let (sLowNoThen, frontEndStep) : String × Bool :=
    match sl.dropPrefixLow? "at the beginning of the next end step, " with
    | some rest => (lower rest, true)
    | none =>
      ((sl.dropPrefixLow? "then ").orElse (fun _ => sl.dropPrefixLow? "if you do, ") |>.map lower |>.getD sLow, false)
  if (sLowNoThen.startsWith "return it to the battlefield" || sLowNoThen.startsWith "return it onto the battlefield" ||
      sLowNoThen.startsWith "return them to the battlefield" || sLowNoThen.startsWith "return them onto the battlefield" ||
      sLowNoThen.startsWith "return each of them to the battlefield" || sLowNoThen.startsWith "return each of them onto the battlefield" ||
      sLowNoThen.startsWith "return that card to the battlefield" || sLowNoThen.startsWith "return that card onto the battlefield" ||
      sLowNoThen.startsWith "return those cards to the battlefield" || sLowNoThen.startsWith "return those cards onto the battlefield" ||
      sLowNoThen.startsWith "return the exiled cards to the battlefield" || sLowNoThen.startsWith "return the exiled cards onto the battlefield" ||
      sLowNoThen.startsWith "return those lands to the battlefield" || sLowNoThen.startsWith "return those lands onto the battlefield") then
    match prev with
    | .moveZone obj .exile .exile mods =>
      if mods.delayedReturn?.isNone then
        let tap := sLowNoThen.contains " tapped"
        let atk := sLowNoThen.contains "attacking"
        let xform := sLowNoThen.contains "transformed" || sLowNoThen.contains "converted"
        let retOwner : DestOwnerSpec :=
          if sLowNoThen.contains "under your control" then .controller
          else if sLowNoThen.contains "under an opponent's control" || sLowNoThen.contains "under an opponent of your choice's control" then
            .player (.chosenBy .you (.exact 1) .opponent)
          else .owner
        if frontEndStep || sLowNoThen.contains "at the beginning of the next end step" then
          let enterCounters : Array (CounterKind × ValueExpr) :=
            match splitFirstCI? sLowNoThen " with " with
            | some (_, afterWith) =>
              match splitFirstCI? afterWith " on it" with
              | some (ctrPhrase, _) =>
                let ws := (splitWords ctrPhrase).toList
                let (cnt, restWs) :=
                  match ws with
                  | "a" :: r | "an" :: r => (1, r)
                  | w :: r =>
                    match parseNatWord? w with
                    | some n => (n, r)
                    | none => (1, ws)
                  | [] => (1, [])
                match CounterKind.ofPrefix restWs with
                | some (k, _) => #[(k, .const (Int.ofNat cnt))]
                | none => #[]
              | none => #[]
            | none => #[]
          let (ifCtrl?, consumedEnd) : Option (CounterKind × ValueExpr) × Nat :=
            match sents[idx + 1]? with
            | some s1 =>
              let s1Clean := cleanClause (replaceCardNameOutsideQuotes s1 st.ctx.cardName "this permanent")
              let s1Sl := LowerSlice.of s1Clean
              match s1Sl.dropPrefixLow? "if it entered under your control, put " with
              | some putTail =>
                match (dropSuffixCI? putTail " on this permanent").orElse
                    (fun _ => (dropSuffixCI? putTail " on this creature").orElse
                      (fun _ => dropSuffixCI? putTail " on it")) with
                | some ctrStr =>
                  match parseCounterSpec? ctrStr with
                  | some kv => (some kv, 2)
                  | none => (none, 1)
                | none => (none, 1)
              | none => (none, 1)
            | none => (none, 1)
          let dr : DelayedReturnSpec := .atNextEndStep tap retOwner none enterCounters ifCtrl?
          return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with delayedReturn? := some dr, enterTransformed := mods.enterTransformed || xform }) (by omega), idx := idx + consumedEnd }
        else if sLowNoThen.contains "at the beginning of that player's next declare attackers step" ||
            sLowNoThen.contains "at the beginning of its owner's next declare attackers step" then
          let nextUnblockable : Bool :=
            match sents[idx + 1]? with
            | some s1 =>
              let ns := lower (cleanClause s1)
              ns == "it can't be blocked that combat" || ns == "it can't be blocked this combat"
            | none => false
          let dr : DelayedReturnSpec := .atOwnersNextDeclareAttackers tap atk nextUnblockable
          let consumed : Nat := match nextUnblockable with | true => 2 | false => 1
          return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with delayedReturn? := some dr, enterTransformed := mods.enterTransformed || xform }) (by omega), idx := idx + consumed }
        else if sLowNoThen.contains "at the beginning of your next upkeep" then
          let dr : DelayedReturnSpec := .atNextUpkeep (.player .you) tap retOwner
          return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with delayedReturn? := some dr, enterTransformed := mods.enterTransformed || xform }) (by omega), idx := idx + 1 }
        else if !sLowNoThen.contains "with " then
          let dr : DelayedReturnSpec := .immediately tap retOwner atk
          return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with delayedReturn? := some dr, enterTransformed := mods.enterTransformed || xform }) (by omega), idx := idx + 1 }
    | .installEffect (.applyContinuous _ _ (.becomeCopyOf _ _))
    | .create (.tokens ..) =>
      -- `Niko, Light of Hope` / `Disorder in the Court`: `"Exile <obj>. <intermediate step>. Return it/the exiled cards to the battlefield [tapped] under its/their owners' control at the beginning of the next end step."`
      if hge2 : steps.size >= 2 then
        let (vPrev?, prevEx) := steps[steps.size - 2]'(by omega)
        match prevEx with
        | .moveZone obj .exile .exile mods =>
          if mods.delayedReturn?.isNone && (frontEndStep || sLowNoThen.contains "at the beginning of the next end step") then
            let tap := sLowNoThen.contains " tapped"
            let retOwner : DestOwnerSpec :=
              if sLowNoThen.contains "under your control" then .controller
              else .owner
            let dr : DelayedReturnSpec := .atNextEndStep tap retOwner none
            return some { st with steps := steps.set (steps.size - 2) (vPrev?, .moveZone obj .exile .exile { mods with delayedReturn? := some dr }) (by omega), idx := idx + 1 }
        | _ => pure ()
    | _ => pure ()

  -- `"If a <pred> enters this way, it enters tapped."` (`Silver Surfer, Cosmic Voyager`)
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some predStr := dropSuffixCI? ifRest " enters this way, it enters tapped" then
      if let some np := parseNounPhrase predStr then
        match prev with
        | .moveZone obj .exile .exile mods =>
          match mods.delayedReturn? with
          | some (.atNextEndStep tap retOwner none enterCounters) =>
            let dr : DelayedReturnSpec := .atNextEndStep tap retOwner (some np.filter.pred) enterCounters
            return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with delayedReturn? := some dr }) (by omega), idx := idx + 1 }
          | _ => pure ()
        | _ => pure ()

  return none

@[noinline] private def tryFoldTrailingPlayPerm? (ctx : DiscourseCtx) (sents : Array String) (sent : String)
    (steps : Array (Option VarId × Instruction)) (hsteps : 0 < steps.size)
    (v? : Option VarId) (prev : Instruction)
    (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let idx := st.idx
  let nextBlocksFold :=
    match sents[idx + 1]? with
    | some s1 =>
      let ns := lower (cleanClause s1)
      ns.startsWith "if you don't, " || ns.startsWith "if not (you do), " ||
      ns.startsWith "put the rest " || ns.startsWith "shuffle the rest " ||
      ns.contains "puts the rest " || ns.contains "put the rest " ||
      ns.startsWith "put those cards "
    | none => false
  if nextBlocksFold then return none
  let normHandOwner (obj : ObjectExpr) (gpp : GrantPlayPermSpec) : GrantPlayPermSpec :=
    let gpp :=
      match obj with
      | .topOfLibrary _ .eventAmount =>
        let subTr : ExprTransform := { onValueExpr := fun | .chosenX => .eventAmount | v => v }
        { gpp with
          filter? := gpp.filter?.map subTr.mapObjectPred
          maxTotalManaValue? := gpp.maxTotalManaValue?.map subTr.mapValueExpr }
      | _ => gpp
    match obj, gpp.beneficiary? with
    | .inZones { zones := #[.hand], owner := .ofPlayer handOwner } _, some (.ownerOf _) =>
      { gpp with beneficiary? := if handOwner == .you then none else some handOwner }
    | _, _ => gpp
  let peelOptionalFreeNext (gpp : GrantPlayPermSpec) : GrantPlayPermSpec × Nat :=
    match sents[idx + 1]? with
    | some sNext =>
      let sn := cleanClause sNext
      if let some rest := dropPrefixCI? sn "you may cast " then
        if let some predStr := dropSuffixCI? rest " spells this way without paying their mana costs" then
          match parseNounPhrase (predStr ++ " card") with
          | some np =>
            let p := match np.filter.pred with
              | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
              | other => other
            ({ gpp with optionalFreeCastFilter? := some p }, 2)
          | none => (gpp, 1)
        else (gpp, 1)
      else (gpp, 1)
    | none => (gpp, 1)
  match prev, v? with
  | .moveZone obj .exile .exile mods, some prevV =>
    if mods.grantPlayPerm?.isNone then
      if let some (playObj, gpp0, ctx1) := parseGrantPlayPermClause? ctx sent then
        if playObj == .stepObjects prevV || playObj == obj then
          let (gpp, cons) := peelOptionalFreeNext (normHandOwner obj gpp0)
          return some { ctx := ctx1, steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with grantPlayPerm? := some gpp }) (by omega), idx := idx + cons }
  | .seq arr, some prevV =>
    if hLast : 0 < arr.size then
      match arr[arr.size - 1] with
      | .moveZone obj .exile .exile mods =>
        if mods.grantPlayPerm?.isNone then
          if let some (playObj, gpp0, ctx1) := parseGrantPlayPermClause? ctx sent then
            if playObj == .stepObjects prevV || playObj == obj then
              let gpp := normHandOwner obj gpp0
              let arr' := arr.set (arr.size - 1) (.moveZone obj .exile .exile { mods with grantPlayPerm? := some gpp }) (by omega)
              return some { ctx := ctx1, steps := steps.set (steps.size - 1) (v?, .seq arr') (by omega), idx := idx + 1 }
      | _ => pure ()
  | .optional w cost? (.moveZone obj .exile .exile mods) .noop mt, _ =>
    if mods.grantPlayPerm?.isNone then
      if let some (_, gpp0, ctx1) := parseGrantPlayPermClause? ctx sent then
        let gpp := normHandOwner obj gpp0
        return some { ctx := ctx1, steps := steps.set (steps.size - 1) (v?, .optional w cost? (.moveZone obj .exile .exile { mods with grantPlayPerm? := some gpp }) .noop mt) (by omega), idx := idx + 1 }
  | .optional w cost? (.seq arr) .noop mt, _ =>
    if hLast : 0 < arr.size then
      match arr[arr.size - 1] with
      | .moveZone obj .exile .exile mods =>
        if mods.grantPlayPerm?.isNone then
          if let some (_, gpp0, ctx1) := parseGrantPlayPermClause? ctx sent then
            let gpp := normHandOwner obj gpp0
            let arr' := arr.set (arr.size - 1) (.moveZone obj .exile .exile { mods with grantPlayPerm? := some gpp }) (by omega)
            return some { ctx := ctx1, steps := steps.set (steps.size - 1) (v?, .optional w cost? (.seq arr') .noop mt) (by omega), idx := idx + 1 }
      | _ => pure ()
  | .forEach it fv (.moveZone obj .exile .exile mods), _ =>
    if mods.grantPlayPerm?.isNone then
      if let some (_, gpp0, ctx1) := parseGrantPlayPermClause? ctx sent then
        let gpp1 := normHandOwner obj gpp0
        let sentLow := lower sent
        let gpp :=
          match it, gpp1.beneficiary? with
          | .eachPlayer pf false, some (.matching rel _) =>
            if rel == pf.relation &&
                (sentLow.contains "they exiled" || sentLow.contains "card they exiled" || sentLow.contains "cards they exiled") then
              { gpp1 with beneficiary? := some (.stepPlayers fv) }
            else gpp1
          | _, _ => gpp1
        return some { ctx := ctx1, steps := steps.set (steps.size - 1) (v?, .forEach it fv (.moveZone obj .exile .exile { mods with grantPlayPerm? := some gpp })) (by omega), idx := idx + 1 }
  | .ifCond c (.moveZone obj .exile .exile mods) .noop, _ =>
    if mods.grantPlayPerm?.isNone then
      if let some (_, gpp0, ctx1) := parseGrantPlayPermClause? ctx sent then
        let gpp := normHandOwner obj gpp0
        return some { ctx := ctx1, steps := steps.set (steps.size - 1) (v?, .ifCond c (.moveZone obj .exile .exile { mods with grantPlayPerm? := some gpp }) .noop) (by omega), idx := idx + 1 }
  | _, _ => pure ()
  return none

@[noinline] private def tryFoldCopyOrMayCastPair? (qp : QuotedAbilityParsers) (ctx : DiscourseCtx)
    (sents : Array String) (sent : String) (sLow : String)
    (steps : Array (Option VarId × Instruction)) (idx : Nat) : Option EffectLoopState := Id.run do
  -- 2l0. `"Copy those [exiled] cards / it. You may cast ..."` -> `copyAndCast := true`
  if sLow == "for each card exiled this way, copy it, and you may cast the copy without paying its mana cost" then
    if let some v := ctx.lastActionVar? then
      let gpp : GrantPlayPermSpec := {
        duration := .untilEndOfTurn
        landsAllowed := false
        freeCast := true
        copyAndCast := true
        castNow := true
      }
      return some { ctx, steps := steps.push (none, .stack (.mayCastOrPlay (.stepObjects v) gpp)), idx := idx + 1 }
  let isIfDoCopy := sLow == "if you do, copy it" || sLow == "if you do, copy that card" || sLow == "if you do, copy those cards"
  if isIfDoCopy then
    if let some v0 := ctx.lastActionVar? then
      if let some s1 := sents[idx + 1]? then
        if !(lower s1).contains "the objects from step " then
          if let some (_, gpp, ctx1) := parseGrantPlayPermClause? ctx s1 then
            return some {
              ctx := ctx1
              steps := steps.push (none, .ifCond (.stepSucceeded v0) (.stack (.mayCastOrPlay (.stepObjects v0) { gpp with copyAndCast := true })) .noop)
              idx := idx + 2
            }
  let isSingleCopy := sLow == "copy it" || sLow == "copy that card"
  if sLow == "copy those cards" || sLow == "copy those exiled cards" || isSingleCopy then
    if let some s1 := sents[idx + 1]? then
      if !(lower s1).contains "the objects from step " &&
          (!isSingleCopy || !(lower s1).startsWith "you may cast those cards") then
        if let some (playObj, gpp, ctx1) := parseGrantPlayPermClause? ctx s1 then
          let (vCast, ctx2a) := ctx1.allocLoopVar
          let nextChecksCast : Bool :=
            sents[idx + 2]?.any fun s2 =>
              let s2l := lower (cleanClause s2)
              s2l.startsWith "if you do," || s2l.startsWith "if you cast "
          let ctx2 := if nextChecksCast then { ctx2a with lastActionVar? := some vCast } else ctx2a
          return some { ctx := ctx2, steps := steps.push (some vCast, .stack (.mayCastOrPlay playObj { gpp with copyAndCast := true })), idx := idx + 2 }

  -- 2l0b. `"You may cast/play <obj>. If you don't [cast/play it], <consequence>."`
  if let some nextS := sents[idx + 1]? then
    let negBody? :=
      (dropPrefixCI? nextS "if you don't, ").orElse fun _ =>
      (dropPrefixCI? nextS "if you don't cast it, ").orElse fun _ =>
      (dropPrefixCI? nextS "if you don't play it, ").orElse fun _ =>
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

@[noinline] private def tryFoldInlinePostStepA1? (steps : Array (Option VarId × Instruction))
    (hsteps : 0 < steps.size)
    (v? : Option VarId) (prev : Instruction) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let idx := st.idx
  let sLow := sl.low
  -- `"During that turn, power-up abilities can't be activated."`
  if sLow == "during that turn, power-up abilities can't be activated" then
    match prev with
    | .turn (.extraTurn who _ lae cnt) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .turn (.extraTurn who (some (.player (.forbidAbilityActivation .any .powerUp))) lae cnt)) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"It's still a land."` / `"They're still lands."` / `"It's still an enchantment."` / `"He's still a planeswalker."`
  if sLow == "it's still a land" || sLow == "they're still lands" || sLow == "they are still lands" ||
      sLow == "it's still a cave land" || sLow == "it's still an enchantment" ||
      sLow == "they're still enchantments" || sLow == "it's still an artifact" ||
      sLow == "they're still artifacts" || sLow == "it's still a planeswalker" ||
      sLow == "he's still a planeswalker" || sLow == "she's still a planeswalker" ||
      sLow == "they're still planeswalkers" then
    let steps' := match prev with
      | .installEffect (.applyContinuous dur o mod) =>
        steps.set (steps.size - 1) (v?, .installEffect (.applyContinuous dur o (keepTypesOnAnim mod))) (by omega)
      | .ifCond c (.installEffect (.applyContinuous dur o mod)) e =>
        steps.set (steps.size - 1) (v?, .ifCond c (.installEffect (.applyContinuous dur o (keepTypesOnAnim mod))) e) (by omega)
      | _ => steps
    return some { st with steps := steps', idx := idx + 1 }

  -- `"The escape cost is equal to its mana cost plus <cost>."` (`Confession Dial`)
  if let some extraCostStr := (sl.dropPrefixLow? "the escape cost is equal to its mana cost plus ").orElse
      (fun _ => sl.dropPrefixLow? "its escape cost is equal to its mana cost plus ") then
    if let some extraCost := parseCostSpec extraCostStr then
      match prev with
      | .installEffect (.applyContinuous dur obj (.grantKeywords #[.escape _] _)) =>
        return some { st with steps := steps.set (steps.size - 1) (v?, .installEffect (.applyContinuous dur obj (.grantEscapeEqualManaCost extraCost))) (by omega), idx := idx + 1 }
      | .installEffect (.applyContinuous dur obj (.grantEscapeEqualManaCost _)) =>
        return some { st with steps := steps.set (steps.size - 1) (v?, .installEffect (.applyContinuous dur obj (.grantEscapeEqualManaCost extraCost))) (by omega), idx := idx + 1 }
      | _ => pure ()

  -- `"The flashback cost is equal to its mana cost."` / `"Its harmonize cost is equal to its mana cost."`
  if sLow == "the flashback cost is equal to its mana cost" ||
      sLow == "the flashback cost is equal to that card's mana cost" ||
      sLow == "its harmonize cost is equal to its mana cost" ||
      sLow == "the harmonize cost is equal to its mana cost" then
    return some { st with idx := idx + 1 }

  -- `"It/They can't be regenerated."` / `"A creature destroyed this way can't be regenerated."` (`Damn`, `Kirtar's Wrath`)
  if sLow == "it can't be regenerated" || sLow == "they can't be regenerated" ||
      sLow == "a creature destroyed this way can't be regenerated" ||
      sLow == "creatures destroyed this way can't be regenerated" then
    let patchDestroy : Instruction → Option Instruction
      | .moveZone obj .graveyard .destroy mods =>
        some (.moveZone obj .graveyard .destroy { mods with cantBeRegenerated := true })
      | .seq xs =>
        if xs.any (fun | .moveZone _ .graveyard .destroy _ => true | _ => false) then
          some (.seq (xs.map fun
            | .moveZone obj .graveyard .destroy mods => .moveZone obj .graveyard .destroy { mods with cantBeRegenerated := true }
            | other => other))
        else none
      | _ => none
    match prev with
    | .ifCond cond th el =>
      if let some th' := patchDestroy th then
        return some { st with steps := steps.set (steps.size - 1) (v?, .ifCond cond th' el) (by omega), idx := idx + 1 }
    | other =>
      if let some p' := patchDestroy other then
        return some { st with steps := steps.set (steps.size - 1) (v?, p') (by omega), idx := idx + 1 }

  -- `"At the beginning of that combat, untap all creatures that attacked this turn."`
  if sLow == "at the beginning of that combat, untap all creatures that attacked this turn" then
    match prev with
    | .turn (.extraPhase .combat ac ap fm _ att? uac) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .turn (.extraPhase .combat ac ap fm true att? uac)) (by omega), idx := idx + 1 }
    | .ifCond c (.turn (.extraPhase .combat ac ap fm _ att? uac)) .noop =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .ifCond c (.turn (.extraPhase .combat ac ap fm true att? uac)) .noop) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"At the beginning of that combat, untap all creatures you control."` (`Moraug, Fury of Akoum`)
  if sLow == "at the beginning of that combat, untap all creatures you control" then
    match prev with
    | .turn (.extraPhase .combat ac ap fm ua att? _) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .turn (.extraPhase .combat ac ap fm ua att? true)) (by omega), idx := idx + 1 }
    | .ifCond c (.turn (.extraPhase .combat ac ap fm ua att? _)) .noop =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .ifCond c (.turn (.extraPhase .combat ac ap fm ua att? true)) .noop) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"Only <pred> can attack during that combat phase."` (`Bumi, Unleashed`, `Last Night Together`)
  if let some restOnly := sl.dropPrefixLow? "only " then
    if let some predStr := (dropSuffixCI? restOnly " can attack during that combat phase").orElse
        (fun _ => dropSuffixCI? restOnly " can attack during that combat") then
      let pLow := lower (cleanClause predStr)
      let atkPred? : Option ObjectPred :=
        if pLow == "the chosen creatures" || pLow == "those creatures" || pLow == "that creature" ||
            pLow == "the chosen permanents" || pLow == "those permanents" ||
            pLow == "permanents that is that object" || pLow == "creatures that is that object" then
          some (.sameAs (.target (st.ctx.lastTargetSlot?.getD 0)))
        else (parseNounPhrase predStr).map (·.filter.pred)
      if let some atkPred := atkPred? then
        match prev with
        | .turn (.extraPhase .combat ac ap fm u _ uac mo cnt) =>
          return some { st with steps := steps.set (steps.size - 1) (v?, .turn (.extraPhase .combat ac ap fm u (some atkPred) uac mo cnt)) (by omega), idx := idx + 1 }
        | _ => pure ()

  -- `"Each of them enters with an additional <ctr> on it."` / `"It enters with an additional <ctr> on it."` (`Aberrant Return`)
  let entCtrRest? : Option String :=
    if sLow.contains " on it if it's " then none
    else
      (sl.dropPrefixLow? "each of them enters with ").orElse fun _ =>
      (sl.dropPrefixLow? "each enters with ").orElse fun _ =>
      (sl.dropPrefixLow? "it enters with ")
  if let some entTail := entCtrRest? then
    let ctrClean0 := ((dropSuffixCI? entTail " on it").orElse fun _ => dropSuffixCI? entTail " on them") |>.getD entTail
    let ctrClean := (dropPrefixCI? ctrClean0 "an additional ").map ("a " ++ ·)
      |>.orElse (fun _ => (dropPrefixCI? ctrClean0 "additional ").map ("a " ++ ·))
      |>.getD (ctrClean0.replace " additional " " ")
    if let some (k, v) := parseCounterSpec? ctrClean then
      let patched? : Option Instruction :=
        match prev with
        | .moveZone obj dest rsn mods =>
          some (.moveZone obj dest rsn { mods with enterCounters := mods.enterCounters.push (k, v) })
        | .optional w c (.moveZone obj dest rsn mods) noI mt =>
          some (.optional w c (.moveZone obj dest rsn { mods with enterCounters := mods.enterCounters.push (k, v) }) noI mt)
        | _ => none
      if let some pI := patched? then
        return some { st with steps := steps.set (steps.size - 1) (v?, pI) (by omega), idx := idx + 1 }

  -- `"It enters with X additional <c1> on it if it's <p1>..."` / `"Each of them enters with ... on it if it's ..."`
  if (sl.startsWithLow "it enters with " || sl.startsWithLow "each of them enters with ") && sLow.contains " on it if it's " then
    if let some st' := tryFoldEnterCountersIf? steps hsteps v? prev sl st then
      return some st'

  -- `"If a <pred> enters this way, it enters with <ctr> on it."` (`Heroic Return`, `Winter Soldier`)
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (predStr, entTail) := splitFirstUnquotedCI? ifRest " enters this way, it enters with " then
      let ctrClean0 := (dropSuffixCI? entTail " on it").getD entTail
      let ctrClean := (dropPrefixCI? ctrClean0 "an additional ").map ("a " ++ ·)
        |>.orElse (fun _ => (dropPrefixCI? ctrClean0 "additional ").map ("a " ++ ·))
        |>.getD (ctrClean0.replace " additional " " ")
      match parseNounPhrase predStr, parseCounterSpec? ctrClean with
      | some np, some (k, v) =>
        let patched? : Option Instruction :=
          match prev with
          | .moveZone obj dest rsn mods =>
            some (.moveZone obj dest rsn { mods with enterCountersIf := mods.enterCountersIf.push (np.filter.pred, k, v) })
          | .optional w c (.moveZone obj dest rsn mods) noI mt =>
            some (.optional w c (.moveZone obj dest rsn { mods with enterCountersIf := mods.enterCountersIf.push (np.filter.pred, k, v) }) noI mt)
          | _ => none
        if let some pI := patched? then
          return some { st with steps := steps.set (steps.size - 1) (v?, pI) (by omega), idx := idx + 1 }
      | _, _ => pure ()
  return none

@[noinline] private def tryFoldInlinePostStepA2? (steps : Array (Option VarId × Instruction))
    (hsteps : 0 < steps.size)
    (v? : Option VarId) (prev : Instruction) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let idx := st.idx
  let sLow := sl.low
  -- `"If that card is <pred>, it enters tapped and attacking."` (`Summoner's Grimoire`)
  if let some ifCardRest := sl.dropPrefixLow? "if that card is " then
    if let some predStr := dropSuffixCI? ifCardRest ", it enters tapped and attacking" then
      if let some np := parseNounPhrase predStr then
        let pClean : ObjectPred := match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
        match prev with
        | .moveZone obj dest rsn mods =>
          return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj dest rsn { mods with enterTappedAndAttackingIf? := some pClean }) (by omega), idx := idx + 1 }
        | .optional w c (.moveZone obj dest rsn mods) noI mt =>
          return some { st with steps := steps.set (steps.size - 1) (v?, .optional w c (.moveZone obj dest rsn { mods with enterTappedAndAttackingIf? := some pClean }) noI mt) (by omega), idx := idx + 1 }
        | _ => pure ()

  -- `"It enters tapped and attacking <who>."` / `"The token enters tapped and attacking <who>."` (`Shark Shredder`, `Echoing Assault`)
  if let some atkWhoStr := (sl.dropPrefixLow? "it enters tapped and attacking ").orElse
      (fun _ => sl.dropPrefixLow? "the token enters tapped and attacking ") then
    if !atkWhoStr.contains " and gains " then
      if let some (atkWho, ctx1) := parsePlayerWithCtx st.ctx atkWhoStr then
        match prev with
        | .create (.tokens w c sp m) =>
          return some { st with ctx := ctx1, steps := steps.set (steps.size - 1) (v?, .create (.tokens w c sp { m with tapped := true, attacking := true, attackingPlayer? := some atkWho })) (by omega), idx := idx + 1 }
        | .moveZone obj dest rsn mods =>
          return some { st with ctx := ctx1, steps := steps.set (steps.size - 1) (v?, .moveZone obj dest rsn { mods with tapped := true, attacking := true, attackingPlayer? := some atkWho }) (by omega), idx := idx + 1 }
        | .optional w c (.moveZone obj dest rsn mods) noI mt =>
          return some { st with ctx := ctx1, steps := steps.set (steps.size - 1) (v?, .optional w c (.moveZone obj dest rsn { mods with tapped := true, attacking := true, attackingPlayer? := some atkWho }) noI mt) (by omega), idx := idx + 1 }
        | _ => pure ()

  -- `"It enters tapped and attacking[ and gains <kws> until end of turn]."` (`Nick Fury, Spymaster`, `Living Laser`, `Kari Zev`)
  let isNamedTokenTapAtk : Bool :=
    match prev with
    | .create (.tokens _ _ (.custom cs) _) =>
      match cs.name? with
      | some nm => sLow == lower nm ++ " enters tapped and attacking"
      | none => false
    | _ => false
  if sLow == "the tokens enter tapped and attacking" || sLow == "those tokens enter tapped and attacking" ||
      sLow == "it enters tapped and attacking" || isNamedTokenTapAtk then
    match prev with
    | .create (.tokens w c sp m) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .create (.tokens w c sp { m with tapped := true, attacking := true })) (by omega), idx := idx + 1 }
    | .moveZone obj dest rsn mods =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj dest rsn { mods with tapped := true, attacking := true }) (by omega), idx := idx + 1 }
    | .optional w c (.moveZone obj dest rsn mods) noI mt =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .optional w c (.moveZone obj dest rsn { mods with tapped := true, attacking := true }) noI mt) (by omega), idx := idx + 1 }
    | _ => pure ()
  if let some kwTail0 := sl.dropPrefixLow? "it enters tapped and attacking and gains " then
    let kwTail := (dropSuffixCI? kwTail0 " until end of turn").getD kwTail0
    if let some kws := parseKeywordList? kwTail then
      let (vMove, ctx1) := st.ctx.allocVar
      let grantI : Instruction := .installEffect (.applyContinuous .untilEndOfTurn (.stepObjects vMove) (.grantKeywords kws))
      match prev with
      | .moveZone obj dest rsn mods =>
        let bound := Instruction.bind vMove (.moveZone obj dest rsn { mods with tapped := true, attacking := true }) grantI
        return some { st with ctx := ctx1, steps := steps.set (steps.size - 1) (v?, bound) (by omega), idx := idx + 1 }
      | .optional w c (.moveZone obj dest rsn mods) noI mt =>
        let bound := Instruction.bind vMove (.moveZone obj dest rsn { mods with tapped := true, attacking := true }) grantI
        return some { st with ctx := ctx1, steps := steps.set (steps.size - 1) (v?, .optional w c bound noI mt) (by omega), idx := idx + 1 }
      | _ => pure ()

  -- `"It becomes foretold."` (`The Foretold Soldier`)
  if sLow == "it becomes foretold" || sLow == "that card becomes foretold" then
    match prev with
    | .moveZone obj .exile .exile mods =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with becomesForetold := true }) (by omega), idx := idx + 1 }
    | .optional w c (.moveZone obj .exile .exile mods) noI mt =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .optional w c (.moveZone obj .exile .exile { mods with becomesForetold := true }) noI mt) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"It becomes plotted."` / `"If you do, it becomes plotted."` (`Aven Interrupter`, `Lilah`, `Jace Reawakened`, `Kellan Joins Up`)
  if sLow == "it becomes plotted" || sLow == "if you do, it becomes plotted" ||
      sLow == "if you do, it becomes plotted until end of turn" || sLow == "it becomes plotted until end of turn" ||
      sLow == "that card becomes plotted" || sLow == "if you do, that card becomes plotted" then
    match prev with
    | .moveZone obj .exile .exile mods =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with becomesPlotted := true }) (by omega), idx := idx + 1 }
    | .optional w c (.moveZone obj .exile .exile mods) noI mt =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .optional w c (.moveZone obj .exile .exile { mods with becomesPlotted := true }) noI mt) (by omega), idx := idx + 1 }
    | .installEffect (.applyReplacement d (.exileSpellOnResolve sp wc? false)) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .installEffect (.applyReplacement d (.exileSpellOnResolve sp wc? true))) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `Vraska, the Silencer`: `"It's a Treasure artifact with \"{T}, Sacrifice this artifact: Add one mana of any color,\" and it loses all other card types."`
  if sLow.startsWith "it's a treasure artifact with " && sLow.contains "loses all other card types" then
    let patchTreasure (mods : MoveMods) : MoveMods :=
      { mods with enterAsPredefined? := some .treasure }
    match prev with
    | .moveZone obj (.battlefield u) rsn mods =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj (.battlefield u) rsn (patchTreasure mods)) (by omega), idx := idx + 1 }
    | .optional w c (.moveZone obj (.battlefield u) rsn mods) noI mt =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .optional w c (.moveZone obj (.battlefield u) rsn (patchTreasure mods)) noI mt) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"If it doesn't have suspend, it gains suspend."` / `"It gains suspend."` (`Doom's Time Platform`, `Kang Prime`, `Rory Williams`, `The Tenth Doctor`)
  if sLow == "if it doesn't have suspend, it gains suspend" || sLow == "if that card doesn't have suspend, it gains suspend" ||
      sLow == "it gains suspend" then
    match prev with
    | .moveZone obj .exile .exile mods =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with grantSuspend := true }) (by omega), idx := idx + 1 }
    | .player (.inspectLibrary spec) =>
      match spec.action with
      | .moveAll .exile m flt =>
        return some { st with steps := steps.set (steps.size - 1) (v?, .player (.inspectLibrary { spec with action := .moveAll .exile { m with grantSuspend := true } flt })) (by omega), idx := idx + 1 }
      | _ => pure ()
    | _ => pure ()

  -- `"Put <N> time counters on that card / it."` after `inspectLibrary (.revealUntil ... exileWhile:=true)` (`Kang Prime`, `The Tenth Doctor`)
  if let some putRest := sl.dropPrefixLow? "put " then
    if let some ctrStr := (dropSuffixCI? putRest " on that card").orElse (fun _ => dropSuffixCI? putRest " on it") then
      if let some (k, amt) := parseCounterSpec? ctrStr then
        match prev with
        | .player (.inspectLibrary spec) =>
          match spec.source, spec.action with
          | .revealUntil _ _ _ true, .none =>
            return some { st with steps := steps.set (steps.size - 1) (v?, .player (.inspectLibrary { spec with action := .moveAll .exile { enterCounters := #[(k, amt)] } })) (by omega), idx := idx + 1 }
          | _, _ => pure ()
        | _ => pure ()

  -- `"It's/That creature is a <color/type/subtype> [in addition to its other [colors and ]types][ and has no abilities]."` (`Xu-Ifit`, `Necromantic Selection`, `Liliana, Death's Majesty`, `Enduring` cycle)
  if let some itsRest := (sl.dropPrefixLow? "it's ").orElse
      (fun _ => (sl.dropPrefixLow? "it is ").orElse
        (fun _ => (sl.dropPrefixLow? "that creature is ").orElse
          (fun _ => (sl.dropPrefixLow? "that permanent is ").orElse
            (fun _ => sl.dropPrefixLow? "that card is ")))) then
    let (core0, loseAb) :=
      match dropSuffixCI? itsRest " and has no abilities" with
      | some pre => (pre, true)
      | none => (itsRest, false)
    let (tyPartOpt, addColors, setTypesOnly) : Option String × Bool × Bool :=
      match dropSuffixCI? core0 " in addition to its other colors and types" with
      | some p => (some p, true, false)
      | none =>
        match dropSuffixCI? core0 " in addition to its other types and colors" with
        | some p => (some p, true, false)
        | none =>
          match dropSuffixCI? core0 " in addition to its other colors" with
          | some p => (some p, true, false)
          | none =>
            match dropSuffixCI? core0 " in addition to its other types" with
            | some p => (some p, false, false)
            | none =>
              -- Pure type-setting sentence after battlefield return (`Enduring` cycle: `"It's an enchantment."`)
              let coreLow := lower core0
              if coreLow == "an enchantment" || coreLow == "an artifact" || coreLow == "a land" then
                (some core0, false, true)
              else (none, false, false)
    if let some tyPart0 := tyPartOpt then
      let tyPart := ((dropPrefixCI? tyPart0 "an ").orElse fun _ => dropPrefixCI? tyPart0 "a ") |>.getD tyPart0
      let mut tys : Array CardType := #[]
      let mut subs : Array CardSubtype := #[]
      let mut cols := ColorSet.empty
      let mut ok := true
      for w in splitWordsRaw tyPart do
        if let some t := CardType.ofOracle? (lower w) then tys := tys.push t
        else if let some sb := CardSubtype.ofOracle? w then subs := subs.push sb
        else if let some col := parseColorWord? w then cols := cols.insert col
        else ok := false
      if ok && (!tys.isEmpty || !subs.isEmpty || !cols.isColorless) then
        let tm? : Option TypeSetMod :=
          if !tys.isEmpty || !subs.isEmpty then
            some { mode := if setTypesOnly then .set else .add, types := tys, subtypes := subs }
          else none
        let cm? : Option ColorSetMod :=
          if !cols.isColorless then some { mode := if addColors then .add else .set, colors := cols }
          else none
        let patchMods (mods : MoveMods) : MoveMods :=
          { mods with
            enterTypeMod? := tm?.orElse fun _ => mods.enterTypeMod?
            enterColorMod? := cm?.orElse fun _ => mods.enterColorMod?
            enterLoseAllAbilities := mods.enterLoseAllAbilities || loseAb }
        match prev with
        | .moveZone obj (.battlefield u) rsn mods =>
          return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj (.battlefield u) rsn (patchMods mods)) (by omega), idx := idx + 1 }
        | .bind bv b1 (.moveZone obj (.battlefield u) rsn mods) =>
          return some { st with steps := steps.set (steps.size - 1) (v?, .bind bv b1 (.moveZone obj (.battlefield u) rsn (patchMods mods))) (by omega), idx := idx + 1 }
        | _ => pure ()
  return none

@[noinline] private def tryFoldInlinePostStepA3? (steps : Array (Option VarId × Instruction))
    (hsteps : 0 < steps.size)
    (v? : Option VarId) (prev : Instruction) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let idx := st.idx
  let sLow := sl.low
  -- `"If you search your library this way, shuffle."`
  if sLow == "if you search your library this way, shuffle" || sLow == "if you searched your library this way, shuffle" then
    for k in [0 : steps.size] do
      let j := steps.size - 1 - k
      if hj : j < steps.size then
        let (vj?, stj) := steps[j]
        match stj with
        | .player (.searchLibrary spec) =>
          return some { st with steps := steps.set j (vj?, .player (.searchLibrary { spec with shuffle := true })) hj, idx := idx + 1 }
        | .optional who cost? (.player (.searchLibrary spec)) onNo =>
          return some { st with steps := steps.set j (vj?, .optional who cost? (.player (.searchLibrary { spec with shuffle := true })) onNo) hj, idx := idx + 1 }
        | _ => pure ()

  -- `"pay life equal to its mana value rather than pay its mana cost"`
  if sLow.contains "pay life equal to its mana value rather than pay its mana cost" then
    let patchMayPlayLife : RuleModification → Option RuleModification
      | .play (.mayPlayFrom who z p lands linked anyC free once z2? ec? ab cr zo? ext? alt? tco gd? snk ecro eto ppt af dyt cat _ eas?) =>
        some (.play (.mayPlayFrom who z p lands linked anyC free once z2? ec? ab cr zo? ext? alt? tco gd? snk ecro eto ppt af dyt cat true eas?))
      | _ => none
    match prev with
    | .stack (.mayCastOrPlay o gpp) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .stack (.mayCastOrPlay o { gpp with payLifeInsteadOfMana := true })) (by omega), idx := idx + 1 }
    | .moveZone obj .exile .exile mods =>
      if let some gpp := mods.grantPlayPerm? then
        return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with grantPlayPerm? := some { gpp with payLifeInsteadOfMana := true } }) (by omega), idx := idx + 1 }
    | .installEffect (.applyRule dur rm) =>
      if let some rm' := patchMayPlayLife rm then
        return some { st with steps := steps.set (steps.size - 1) (v?, .installEffect (.applyRule dur rm')) (by omega), idx := idx + 1 }
    | .seq #[a, .installEffect (.applyRule dur rm)] =>
      if let some rm' := patchMayPlayLife rm then
        return some { st with steps := steps.set (steps.size - 1) (v?, .seq #[a, .installEffect (.applyRule dur rm')]) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"If an instant or sorcery spell cast this way / If that spell would be put into your graveyard, exile it instead."`
  if (sLow.contains "spell cast this way would be put into" || sLow.startsWith "if that spell would be put into") &&
      sLow.contains "exile it instead" then
    match prev with
    | .stack (.mayCastOrPlay o gpp) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .stack (.mayCastOrPlay o { gpp with exileOnResolveInstead := true })) (by omega), idx := idx + 1 }
    | .moveZone obj .exile .exile mods =>
      if let some gpp := mods.grantPlayPerm? then
        return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with grantPlayPerm? := some { gpp with exileOnResolveInstead := true } }) (by omega), idx := idx + 1 }
    | .installEffect (.createDelayedTrigger spec) =>
      match spec.effect.body with
      | .stack (.mayCastOrPlay o gpp) =>
        let spec' := { spec with effect := { spec.effect with body := .stack (.mayCastOrPlay o { gpp with exileOnResolveInstead := true }) } }
        return some { st with steps := steps.set (steps.size - 1) (v?, .installEffect (.createDelayedTrigger spec')) (by omega), idx := idx + 1 }
      | _ => pure ()
    | _ => pure ()

  -- Quintorius, Loremaster: `"If that spell would be put into a graveyard, put it on the bottom of its owner's library instead."`
  if (sLow.contains "spell cast this way would be put into" || sLow.startsWith "if that spell would be put into") &&
      sLow.contains "bottom of its owner's library instead" then
    match prev with
    | .stack (.mayCastOrPlay o gpp) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .stack (.mayCastOrPlay o { gpp with bottomOfLibraryOnGraveyard := true })) (by omega), idx := idx + 1 }
    | .moveZone obj .exile .exile mods =>
      if let some gpp := mods.grantPlayPerm? then
        return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with grantPlayPerm? := some { gpp with bottomOfLibraryOnGraveyard := true } }) (by omega), idx := idx + 1 }
    | _ => pure ()

  return none

@[noinline] private def tryFoldInlinePostStepA? (steps : Array (Option VarId × Instruction))
    (hsteps : 0 < steps.size)
    (v? : Option VarId) (prev : Instruction) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState :=
  (tryFoldInlinePostStepA1? steps hsteps v? prev sl st).orElse fun _ =>
  (tryFoldInlinePostStepA2? steps hsteps v? prev sl st).orElse fun _ =>
  tryFoldInlinePostStepA3? steps hsteps v? prev sl st

@[noinline] private def tryFoldInlinePostStepB? (qp : QuotedAbilityParsers)
    (steps : Array (Option VarId × Instruction)) (hsteps : 0 < steps.size)
    (v? : Option VarId) (prev : Instruction)
    (sl : LowerSlice) (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let idx := st.idx
  let sLow := sl.low
  -- `"If that spell is countered this way, exile it instead of putting it into its owner's graveyard."` (`Syncopate`, `No More Lies`)
  if sLow == "if that spell is countered this way, exile it instead of putting it into its owner's graveyard" ||
      sLow == "if that spell is countered this way, exile it instead" then
    match prev with
    | .unlessPays w c (.stack (.counterStack obj _ fc bf? ia af th we _)) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .unlessPays w c (.stack (.counterStack obj true fc bf? ia af th we false))) (by omega), idx := idx + 1 }
    | .stack (.counterStack obj _ fc bf? ia af th we _) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .stack (.counterStack obj true fc bf? ia af th we false)) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"If that spell is countered this way, put it into its owner's hand instead[ of into that player's graveyard]."` (`Remand`)
  if sLow == "if that spell is countered this way, put it into its owner's hand instead of into that player's graveyard" ||
      sLow == "if that spell is countered this way, put it into its owner's hand instead" then
    match prev with
    | .unlessPays w c (.stack (.counterStack obj ex fc bf? ia af _ we ep)) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .unlessPays w c (.stack (.counterStack obj ex fc bf? ia af true we ep))) (by omega), idx := idx + 1 }
    | .stack (.counterStack obj ex fc bf? ia af _ we ep) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .stack (.counterStack obj ex fc bf? ia af true we ep)) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"If that creature/it would leave the battlefield, exile it instead of putting it anywhere else."` (`Isareth the Awakener`, `Whip of Erebos`)
  if sLow == "if that creature would leave the battlefield, exile it instead of putting it anywhere else" ||
      sLow == "if that permanent would leave the battlefield, exile it instead of putting it anywhere else" ||
      sLow == "if it would leave the battlefield, exile it instead of putting it anywhere else" then
    for k in [0 : steps.size] do
      let j := steps.size - 1 - k
      if hj : j < steps.size then
        let (vj?, stj) := steps[j]
        match stj with
        | .moveZone obj (.battlefield u) rsn mods =>
          return some { st with steps := steps.set j (vj?, .moveZone obj (.battlefield u) rsn { mods with exileIfWouldLeaveBattlefield := true }) hj, idx := idx + 1 }
        | .optional w c (.moveZone obj (.battlefield u) rsn mods) noI mt =>
          return some { st with steps := steps.set j (vj?, .optional w c (.moveZone obj (.battlefield u) rsn { mods with exileIfWouldLeaveBattlefield := true }) noI mt) hj, idx := idx + 1 }
        | _ => pure ()

  -- `"It's a 2/2 Cyberman artifact creature."` / `"They're 2/2 Cyberman artifact creatures."` (CR 708.2 Layer 1b: `Cyber Conversion`, `Missy`, `Death in Heaven`, `Cybership`, `The Cyber-Controller`, `The Moonbase`, `Mondassian Colony Ship`)
  if sLow == "it's a 2/2 cyberman artifact creature" || sLow == "it is a 2/2 cyberman artifact creature" ||
      sLow == "it becomes a 2/2 cyberman artifact creature" ||
      sLow == "they're 2/2 cyberman artifact creatures" || sLow == "they are 2/2 cyberman artifact creatures" then
    match prev with
    | .moveZone obj (.battlefield u) rsn mods =>
      if mods.enterFaceDown then
        return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj (.battlefield u) rsn { mods with enterFaceDown := false, enterFaceDownAsCyberman := true }) (by omega), idx := idx + 1 }
    | .optional w c (.moveZone obj (.battlefield u) rsn mods) noI mt =>
      if mods.enterFaceDown then
        return some { st with steps := steps.set (steps.size - 1) (v?, .optional w c (.moveZone obj (.battlefield u) rsn { mods with enterFaceDown := false, enterFaceDownAsCyberman := true }) noI mt) (by omega), idx := idx + 1 }
    | .permanent (.turnFaceDown obj false) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .permanent (.turnFaceDown obj true)) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"It's a Forest land."` (`Yedora, Grave Gardener`)
  if sLow == "it's a forest land" || sLow == "it is a forest land" then
    match prev with
    | .moveZone obj (.battlefield u) rsn mods =>
      if mods.enterFaceDown then
        return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj (.battlefield u) rsn { mods with enterFaceDown := false, enterFaceDownAsForestLand := true }) (by omega), idx := idx + 1 }
    | .optional w c (.moveZone obj (.battlefield u) rsn mods) noI mt =>
      if mods.enterFaceDown then
        return some { st with steps := steps.set (steps.size - 1) (v?, .optional w c (.moveZone obj (.battlefield u) rsn { mods with enterFaceDown := false, enterFaceDownAsForestLand := true }) noI mt) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"Skip the untap step of that turn."` (`Time Bends to My Will`)
  if sLow == "skip the untap step of that turn" then
    match prev with
    | .turn (.extraTurn who none lae cnt) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .turn (.extraTurn who (some (.player (.skipStep .you .untap))) lae cnt)) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"The copy targets <obj>."` (`Frontline Heroism`)
  if let some tgtStr := sl.dropPrefixLow? "the copy targets " then
    let resolveFt (ctxCur : DiscourseCtx) (s : String) (boundVar? : Option VarId) : Option ObjectExpr :=
      let tl := lower (cleanClause s)
      if tl == "that token" || tl == "the token" || tl == "those objects" || tl == "that object" || tl == "those cards" || tl == "that card" || tl == "it" then
        boundVar?.map .stepObjects |>.orElse fun _ => ctxCur.lastSubject? |>.orElse fun _ => ctxCur.lastActionVar?.map .stepObjects
      else (parseObjWithCtx ctxCur s).map Prod.fst
    match prev with
    | .bind bv tokI (.stack (.copyStackObject o n ct cp? co nl em? fe? aa gks _ rad addT)) =>
      if let some ft := resolveFt st.ctx tgtStr (some bv) then
        return some { st with steps := steps.set (steps.size - 1) (v?, .bind bv tokI (.stack (.copyStackObject o n ct cp? co nl em? fe? aa gks (some ft) rad addT))) (by omega), idx := idx + 1 }
    | .seq #[tokI@(.create (.tokens ..)), .stack (.copyStackObject o n ct cp? co nl em? fe? aa gks _ rad addT)] =>
      let (bv, ctx1) := st.ctx.allocVar
      if let some ft := resolveFt ctx1 tgtStr (some bv) then
        return some { st with ctx := ctx1, steps := steps.set (steps.size - 1) (v?, .bind bv tokI (.stack (.copyStackObject o n ct cp? co nl em? fe? aa gks (some ft) rad addT))) (by omega), idx := idx + 1 }
    | .stack (.copyStackObject o n ct cp? co nl em? fe? aa gks _ rad addT) =>
      if h2 : steps.size >= 2 then
        let (prevV?, prevInstr) := steps[steps.size - 2]'(by omega)
        match prevInstr with
        | .create (.tokens ..) =>
          let (bv, ctx1, steps1) :=
            match prevV? with
            | some existing => (existing, st.ctx, steps)
            | none =>
              let (nv, c1) := st.ctx.allocVar
              (nv, c1, steps.set (steps.size - 2) (some nv, prevInstr) (by omega))
          if let some ft := resolveFt ctx1 tgtStr (some bv) then
            return some { st with
              ctx := ctx1
              steps := steps1.setIfInBounds (steps1.size - 1) (v?, .stack (.copyStackObject o n ct cp? co nl em? fe? aa gks (some ft) rad addT))
              idx := idx + 1 }
        | _ => pure ()
      if let some ft := resolveFt st.ctx tgtStr none then
        return some { st with steps := steps.set (steps.size - 1) (v?, .stack (.copyStackObject o n ct cp? co nl em? fe? aa gks (some ft) rad addT)) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"Excess damage is dealt to that creature's controller instead."` (`Ravenous Tyrannosaurus`)
  if sLow == "excess damage is dealt to that creature's controller instead" ||
      sLow == "excess damage is dealt to that permanent's controller instead" then
    match prev with
    | .damage (.deal src to amt fl) =>
      let (vDmg, ctx1) := match v? with | some v => (v, st.ctx) | none => st.ctx.allocLoopVar
      return some { st with ctx := ctx1, steps := steps.set (steps.size - 1) (some vDmg, .damage (.deal src to amt { fl with excessToController := true })) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"If excess damage would be dealt to that creature this way, instead that damage is dealt to that creature's controller and you convert <self>."` (`Megatron, Destructive Force`)
  if sLow.startsWith "if excess damage would be dealt to that creature this way, instead that damage is dealt to that creature's controller and you " then
    let sNorm := lower (cleanClause (replaceCardNameOutsideQuotes sl.orig st.ctx.cardName "this permanent"))
    if sNorm == "if excess damage would be dealt to that creature this way, instead that damage is dealt to that creature's controller and you convert this permanent" ||
        sNorm == "if excess damage would be dealt to that creature this way, instead that damage is dealt to that creature's controller and you transform this permanent" then
      match prev with
      | .damage (.deal src to amt fl) =>
        let (vDmg, ctx1) := match v? with | some v => (v, st.ctx) | none => st.ctx.allocLoopVar
        let steps1 := steps.set (steps.size - 1) (some vDmg, .damage (.deal src to amt { fl with excessToController := true, trackExcess := true })) (by omega)
        let convI : Instruction := .ifCond (.cmp .gt (.stepMetric .excessDamage vDmg) (.const 0)) (.permanent (.transform .this)) .noop
        return some { st with ctx := ctx1, steps := steps1.push (none, convI), idx := idx + 1 }
      | _ => pure ()

  -- `"Round up each time."` / `"Round down each time."` (`Saw in Half`)
  if sLow == "round up each time" || sLow == "round down each time" then
    let roundUp := sLow == "round up each time"
    let patchHalf : Instruction → Instruction := fun instr =>
      ({ onInstrPost := fun
          | .create (.tokens w c (.copyOf obj cms) m) =>
            .create (.tokens w c (.copyOf obj (cms.map fun | .setHalfOriginalPT _ => .setHalfOriginalPT roundUp | other => other)) m)
          | other => other } : AstTransform).mapInstruction instr
    return some { st with steps := steps.set (steps.size - 1) (v?, patchHalf prev) (by omega), idx := idx + 1 }

  -- `"Damage can't be prevented."`
  if sLow == "damage can't be prevented" then
    match prev with
    | .damage (.deal src to amt fl) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .damage (.deal src to amt { fl with cantBePrevented := true })) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"Until end of combat, you don't lose this mana as steps [and phases ]end."` / `"Until end of turn, you don't lose this mana as steps and phases end."`
  let keepCombat :=
    sLow == "until end of combat, you don't lose this mana as steps end" ||
    sLow == "until end of combat, you don't lose this mana as steps and phases end" ||
    sLow == "this mana lasts until end of combat"
  let keepEot :=
    sLow == "until end of turn, you don't lose this mana as steps and phases end" ||
    sLow == "you don't lose this mana as steps and phases end until end of turn"
  if keepCombat || keepEot then
    let hasMana : Bool :=
      ({ onInstruction := fun i acc => acc || match i with | .player (.addMana ..) => true | _ => false } : AstFold Bool).foldInstruction false prev
    if hasMana then
      let patchMana : Instruction → Instruction := fun instr =>
        ({ onInstrPost := fun
            | .player (.addMana who mp) =>
              .player (.addMana who { mp with
                dontLoseUntilEndOfCombat := mp.dontLoseUntilEndOfCombat || keepCombat
                dontLoseUntilEot := mp.dontLoseUntilEot || keepEot })
            | other => other } : AstTransform).mapInstruction instr
      return some { st with steps := steps.set (steps.size - 1) (v?, patchMana prev) (by omega), idx := idx + 1 }

  -- `"This mana can't be spent to cast nonartifact spells."` (and other trailing mana spending restrictions on `addMana`)
  if sLow.startsWith "this mana can't be spent to " then
    if let some restr := ManaSpendRestriction.parseOracle? sl.orig then
      let hasMana : Bool :=
        ({ onInstruction := fun i acc => acc || match i with | .player (.addMana ..) => true | _ => false } : AstFold Bool).foldInstruction false prev
      if hasMana then
        let patchMana : Instruction → Instruction := fun instr =>
          ({ onInstrPost := fun
              | .player (.addMana who mp) =>
                .player (.addMana who { mp with restriction := some restr })
              | other => other } : AstTransform).mapInstruction instr
        return some { st with steps := steps.set (steps.size - 1) (v?, patchMana prev) (by omega), idx := idx + 1 }

  -- `Cursecloth Wrappings`: `"The embalm cost is equal to its mana cost."`
  if sLow == "the embalm cost is equal to its mana cost" || sLow == "the embalm cost is equal to their mana costs" then
    match prev with
    | .installEffect (.applyContinuous _ _ .grantEmbalmEqualManaCost) =>
      return some { st with idx := idx + 1 }
    | _ => pure ()

  -- CR 702.97a: `"The scavenge cost is equal to its mana cost."`
  if sLow == "the scavenge cost is equal to its mana cost" ||
      sLow == "the scavenge cost is equal to their mana costs" ||
      sLow == "the scavenge cost is equal to that card's mana cost" then
    match prev with
    | .installEffect (.applyContinuous _ _ .grantScavengeEqualManaCost) =>
      return some { st with idx := idx + 1 }
    | _ => pure ()

  -- `Spikeshell Harrier`: `"This effect can't reduce <poss> speed below <M>."`
  if let some belowRest := sl.dropPrefixLow? "this effect can't reduce " then
    if let some (_, minStr) := splitFirstUnquotedCI? belowRest " speed below " then
      if let some minN := parseNatWord? minStr then
        let patchMin : Instruction → Option Instruction
          | .player (.modifySpeed who delta _) => some (.player (.modifySpeed who delta minN))
          | .ifCond c (.player (.modifySpeed who delta _)) e => some (.ifCond c (.player (.modifySpeed who delta minN)) e)
          | _ => none
        if let some patched := patchMin prev then
          return some { st with steps := steps.set (steps.size - 1) (v?, patched) (by omega), idx := idx + 1 }

  -- `Cloudspire Coordinator`: `"The tokens have \"<ability>\"."` / `"Those tokens have \"<ability>\"."`
  if let some tokAbRest := (sl.dropPrefixLow? "the tokens have ").orElse
      (fun _ => (sl.dropPrefixLow? "those tokens have ").orElse
        (fun _ => (sl.dropPrefixLow? "the token has ").orElse
          (fun _ => sl.dropPrefixLow? "that token has "))) then
    let cleanedAb := (tokAbRest.trimAscii.copy.replace "\"" "").trimAscii.copy
    if let some ga := parseGrantedAbility? qp cleanedAb "" then
      match prev with
      | .create (.tokens w cnt (.custom sp) m) =>
        let sp' := { sp with abilities := sp.abilities.push ga }
        return some { st with steps := steps.set (steps.size - 1) (v?, .create (.tokens w cnt (.custom sp') m)) (by omega), idx := idx + 1 }
      | _ => pure ()

  -- `"You may choose new targets / a new target for the copy/copies."`
  if sLow == "you may choose new targets for the copy" || sLow == "you may choose new targets for the copies" ||
      sLow == "you may choose a new target for the copy" || sLow == "you may choose a new target for the copies" ||
      sLow == "if you do, you may choose new targets for the copy" ||
      sLow == "if you do, you may choose new targets for the copies" then
    for k in [0 : steps.size] do
      let j := steps.size - 1 - k
      if hj : j < steps.size then
        let (vj?, stj) := steps[j]
        match stj with
        | .stack (.copyStackObject o n _ cp? co nl em? fe? aa gks ft rad addT) =>
          return some { st with steps := steps.set j (vj?, .stack (.copyStackObject o n true cp? co nl em? fe? aa gks ft rad addT)) hj, idx := idx + 1 }
        | .optional w c (.stack (.copyStackObject o n _ cp? co nl em? fe? aa gks ft rad addT)) noI mt =>
          return some { st with steps := steps.set j (vj?, .optional w c (.stack (.copyStackObject o n true cp? co nl em? fe? aa gks ft rad addT)) noI mt) hj, idx := idx + 1 }
        | .ifCond c (.stack (.copyStackObject o n _ cp? co nl em? fe? aa gks ft rad addT)) e =>
          return some { st with steps := steps.set j (vj?, .ifCond c (.stack (.copyStackObject o n true cp? co nl em? fe? aa gks ft rad addT)) e) hj, idx := idx + 1 }
        | .ifCond c (.optional w c2 (.stack (.copyStackObject o n _ cp? co nl em? fe? aa gks ft rad addT)) noI mt) e =>
          return some { st with steps := steps.set j (vj?, .ifCond c (.optional w c2 (.stack (.copyStackObject o n true cp? co nl em? fe? aa gks ft rad addT)) noI mt) e) hj, idx := idx + 1 }
        | .optional w c (.seq xs) noI mt =>
          if hxs : 0 < xs.size then
            match xs[xs.size - 1]'(by omega) with
            | .stack (.copyStackObject o n _ cp? co nl em? fe? aa gks ft rad addT) =>
              let xs' := xs.set (xs.size - 1) (.stack (.copyStackObject o n true cp? co nl em? fe? aa gks ft rad addT)) (by omega)
              return some { st with steps := steps.set j (vj?, .optional w c (.seq xs') noI mt) hj, idx := idx + 1 }
            | _ => pure ()
        | .optional w c (.bind bv s1 (.ifCond c2 (.stack (.copyStackObject o n _ cp? co nl em? fe? aa gks ft rad addT)) e2)) noI mt =>
          return some { st with steps := steps.set j (vj?, .optional w c (.bind bv s1 (.ifCond c2 (.stack (.copyStackObject o n true cp? co nl em? fe? aa gks ft rad addT)) e2)) noI mt) hj, idx := idx + 1 }
        | .installEffect (.createDelayedTrigger spec) =>
          match spec.effect.body with
          | .stack (.copyStackObject o n _ cp? co nl em? fe? aa gks ft rad addT) =>
            let spec' := { spec with effect := { spec.effect with body := .stack (.copyStackObject o n true cp? co nl em? fe? aa gks ft rad addT) } }
            return some { st with steps := steps.set j (vj?, .installEffect (.createDelayedTrigger spec')) hj, idx := idx + 1 }
          | _ => pure ()
        | _ => pure ()

  -- `"The copy gains haste and \"At the beginning of the end step, sacrifice this token.\""` (`Choreographed Sparks`)
  -- and `"If the copy is a permanent spell, it gains haste."` (`Spider-Verse`)
  if let some copyGainsRest := (sl.dropPrefixLow? "the copy gains ").orElse
      (fun _ => sl.dropPrefixLow? "if the copy is a permanent spell, it gains ") then
    let parseCopyEm (rawGains : String) : Option EnterMods := Id.run do
      let items := splitTopLevelList rawGains
      let mut kws : Array KeywordAbility := #[]
      let mut delAct? : Option DelayedTokenAction := none
      let mut ok := !items.isEmpty
      for it in items do
        let itT := it.trimAscii.copy
        let itLow := lower (itT.replace "\"" "")
        if itLow.startsWith "at the beginning of your end step, sacrifice " then
          delAct? := some .sacrificeAtYourEndStep
        else if itLow.startsWith "at the beginning of the end step, sacrifice " then
          delAct? := some .sacrificeAtEndStep
        else if itLow.startsWith "at the beginning of the end step, exile " then
          delAct? := some .exileAtEndStep
        else if let some kw := parseKeywordAbility itT then
          kws := kws.push kw
        else ok := false; break
      if ok && (!kws.isEmpty || delAct?.isSome) then
        return some { grantKeywordsIndefinite := kws, delayedAction? := delAct? }
      else return none
    if let some em := parseCopyEm copyGainsRest then
      match prev with
      | .stack (.copyStackObject o n ct cp? co nl none fe? aa gks ft rad addT) =>
        return some { st with steps := steps.set (steps.size - 1) (v?, .stack (.copyStackObject o n ct cp? co nl (some em) fe? aa gks ft rad addT)) (by omega), idx := idx + 1 }
      | .optional w c (.stack (.copyStackObject o n ct cp? co nl none fe? aa gks ft rad addT)) noI mt =>
        return some { st with steps := steps.set (steps.size - 1) (v?, .optional w c (.stack (.copyStackObject o n ct cp? co nl (some em) fe? aa gks ft rad addT)) noI mt) (by omega), idx := idx + 1 }
      | _ => pure ()

  -- Counter-exile / counter-free-cast / counter-to-battlefield (`Desertion`, `Transcendent Dragon`, `Thranduil's Decree`) modifiers
  let isExileAny := sl.startsWithLow "if that spell is countered this way, exile it"
  let isExilePerm := sl.startsWithLow "if a permanent spell is countered this way, exile it"
  if isExileAny || isExilePerm then
    let castFreeAny := sLow.contains "then you may cast it without paying its mana cost"
    match prev with
    | .unlessPays w c (.stack (.counterStack o _ fc bf? ia af th we _)) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .unlessPays w c (.stack (.counterStack o true fc bf? ia (af || castFreeAny) th we isExilePerm))) (by omega), idx := idx + 1 }
    | .stack (.counterStack o _ fc bf? ia af th we _) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .stack (.counterStack o true fc bf? ia (af || castFreeAny) th we isExilePerm)) (by omega), idx := idx + 1 }
    | _ => pure ()
  if sLow == "if it's a permanent card, you may cast it without paying its mana cost" ||
      sLow == "if it is a permanent card, you may cast it without paying its mana cost" ||
      sLow == "you may cast that card without paying its mana cost for as long as it remains exiled" then
    match prev with
    | .stack (.counterStack o ex _ bf? ia af th we ep) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .stack (.counterStack o ex true bf? ia af th we ep)) (by omega), idx := idx + 1 }
    | _ => pure ()
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (predPart, tailPart) := splitFirstUnquotedCI? ifRest " spell is countered this way, put " then
      if (lower tailPart).contains "onto the battlefield under your control instead of into its owner's graveyard" then
        let pClean := ((dropPrefixCI? predPart "an ").orElse fun _ => dropPrefixCI? predPart "a ") |>.getD predPart
        if let some np := parseNounPhrase pClean then
          match prev with
          | .stack (.counterStack o ex fc none ia af th we ep) =>
            return some { st with steps := steps.set (steps.size - 1) (v?, .stack (.counterStack o ex fc (some np.filter.pred) ia af th we ep)) (by omega), idx := idx + 1 }
          | _ => pure ()

  -- Mysterio / The Watcher on the Road: `"Exile those tokens when this permanent leaves the battlefield."`
  let sSelfLow :=
    if st.ctx.cardName.isEmpty then sLow
    else lower (cleanClause (replaceCardNameOutsideQuotes sl.orig st.ctx.cardName "this permanent"))
  if sSelfLow == "exile those tokens when this permanent leaves the battlefield" ||
      sSelfLow == "exile those tokens when this creature leaves the battlefield" ||
      sSelfLow == "exile them when this permanent leaves the battlefield" ||
      sSelfLow == "exile that token when this permanent leaves the battlefield" ||
      sSelfLow == "exile it when this permanent leaves the battlefield" ||
      sSelfLow == "when this permanent leaves the battlefield, exile those tokens" ||
      sSelfLow == "when this permanent leaves the battlefield, exile that token" then
    match prev with
    | .create (.tokens w c sp m) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .create (.tokens w c sp { m with delayedAction? := some .exileWhenSourceLeaves })) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- Balefang: `"The token is goaded for the rest of the game."`
  if sLow == "the token is goaded for the rest of the game" || sLow == "that token is goaded for the rest of the game" then
    match prev with
    | .create (.tokens w c sp m) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .create (.tokens w c sp { m with goadIndefinitely := true })) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- Selenia / Warping Wail / Eldrazi Scion & Spawn: `"The token(s) / Those tokens / They / It has/have <abilities>."` folding into preceding custom `CreateOp.tokens`
  let tokHasRest? : Option String :=
    (sl.dropPrefixLow? "the token has ").orElse fun _ =>
    (sl.dropPrefixLow? "that token has ").orElse fun _ =>
    (sl.dropPrefixLow? "it has ").orElse fun _ =>
    (sl.dropPrefixLow? "the tokens have ").orElse fun _ =>
    (sl.dropPrefixLow? "those tokens have ").orElse fun _ =>
    sl.dropPrefixLow? "they have "
  if let some abRest := tokHasRest? then
    let patchTokSpec (w : PlayerExpr) (c : ValueExpr) (cs : CustomTokenSpec) (m : EnterMods) : Option Instruction := Id.run do
      let items := splitTopLevelList abRest
      if items.isEmpty then return none
      let tokNm := cs.name?.getD ""
      let mut kws := cs.keywords
      let mut abs := cs.abilities
      let mut allOk := true
      for it in items do
        let itTrim := it.trimAscii.copy
        if itTrim.startsWith "\"" then
          match parseGrantedAbility? qp itTrim tokNm with
          | some ga => abs := abs.push ga
          | none => allOk := false; break
        else if (lower itTrim).startsWith "equip " then
          match parseGrantedAbility? qp itTrim tokNm with
          | some ga => abs := abs.push ga
          | none => allOk := false; break
        else if let some kw := parseKeywordAbility itTrim then
          kws := kws.push kw
        else
          match parseGrantedAbility? qp itTrim tokNm with
          | some ga => abs := abs.push ga
          | none => allOk := false; break
      if allOk then
        return some (.create (.tokens w c (.custom { cs with keywords := kws, abilities := abs }) m))
      else return none
    match prev with
    | .create (.tokens w c (.custom cs) m) =>
      if let some newTok := patchTokSpec w c cs m then
        return some { st with steps := steps.set (steps.size - 1) (v?, newTok) (by omega), idx := idx + 1 }
    | .optional ow oc (.create (.tokens w c (.custom cs) m)) oElse om =>
      if let some newTok := patchTokSpec w c cs m then
        return some { st with steps := steps.set (steps.size - 1) (v?, .optional ow oc newTok oElse om) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- Madcap Jester / Bloodsoaked Insight / Outrageous Robbery:
  -- `"[If you cast a spell this way, ]Mana of any type can be spent to cast ..."`
  -- `"If you cast a spell this way, you may spend mana as though it were mana of any type to cast it"`
  let isAnyManaType := sl.startsWithLow "if you cast a spell this way, you may spend mana as though it were mana of any type"
  if isAnyManaType || sl.startsWithLow "mana of any type can be spent to cast " ||
      sl.startsWithLow "if you cast a spell this way, mana of any type can be spent to cast " then
    let patchGpp (gpp : GrantPlayPermSpec) : GrantPlayPermSpec :=
      if isAnyManaType then { gpp with anyManaType := true } else { gpp with anyManaColor := true }
    match prev with
    | .stack (.mayCastOrPlay o gpp) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .stack (.mayCastOrPlay o (patchGpp gpp))) (by omega), idx := idx + 1 }
    | .moveZone obj .exile .exile mods =>
      if let some gpp := mods.grantPlayPerm? then
        return some { st with steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchGpp gpp) }) (by omega), idx := idx + 1 }
    | _ => pure ()

  -- `"It gains <kws>[ until end of turn]."` folding into preceding `CreateOp.tokens`
  let kwGrantTail? : Option String :=
    (sl.dropPrefixLow? "they gain ").orElse fun _ =>
    (sl.dropPrefixLow? "it gains ").orElse fun _ =>
    (sl.dropPrefixLow? "those tokens gain ").orElse fun _ =>
    (sl.dropPrefixLow? "that token gains ").orElse fun _ =>
    sl.dropPrefixLow? "the token gains "
  if let some kwTail0 := kwGrantTail? then
    let (kwTail1, atkCombat) :=
      match (dropSuffixCI? kwTail0 " and attacks this combat if able").orElse
          (fun _ => dropSuffixCI? kwTail0 " and attack this combat if able") with
      | some a => (a, true)
      | none => (kwTail0, false)
    let (kwTail, isEot) :=
      match dropSuffixCI? kwTail1 " until end of turn" with
      | some a => (a, true)
      | none => (kwTail1, false)
    if let some kws := parseKeywordList? kwTail then
      let addKws (m : EnterMods) : EnterMods :=
        let m1 :=
          if isEot then { m with grantKeywordsUntilEot := m.grantKeywordsUntilEot ++ kws }
          else { m with grantKeywordsIndefinite := m.grantKeywordsIndefinite ++ kws }
        { m1 with attacksThisCombatIfAble := m1.attacksThisCombatIfAble || atkCombat }
      match prev with
      | .create (.tokens w c sp m) =>
        return some { st with steps := steps.set (steps.size - 1) (v?, .create (.tokens w c sp (addKws m))) (by omega), idx := idx + 1 }
      | .forEach it fv (.create (.tokens w c sp m)) =>
        return some { st with steps := steps.set (steps.size - 1) (v?, .forEach it fv (.create (.tokens w c sp (addKws m)))) (by omega), idx := idx + 1 }
      | .optional ow oc (.create (.tokens w c sp m)) oElse om =>
        return some { st with steps := steps.set (steps.size - 1) (v?, .optional ow oc (.create (.tokens w c sp (addKws m))) oElse om) (by omega), idx := idx + 1 }
      | _ => pure ()

  if sLow == "that token attacks this combat if able" || sLow == "those tokens attack this combat if able" ||
      sLow == "it attacks this combat if able" || sLow == "they attack this combat if able" then
    match prev with
    | .create (.tokens w c sp m) =>
      return some { st with steps := steps.set (steps.size - 1) (v?, .create (.tokens w c sp { m with attacksThisCombatIfAble := true })) (by omega), idx := idx + 1 }
    | _ => pure ()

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

  if hsteps : 0 < steps.size then
    let (v?, prev) := steps[steps.size - 1]
    if let some st' := tryFoldInlinePostStepA? steps hsteps v? prev sl st then return some st'
    if let some st' := tryFoldRestPlacement? steps sl st then return some st'
    -- `Kheru Spellsnatcher`: any countered spell exiled + indefinite free cast while exiled
    if sLow == "if that spell is countered this way, exile it instead of putting it into its owner's graveyard" ||
        sLow == "if that spell is countered this way, exile it instead" then
      if let some nextSent := sents[idx + 1]? then
        if lower (cleanClause nextSent) == "you may cast that card without paying its mana cost for as long as it remains exiled" then
          match prev with
          | .stack (.counterStack obj _ fc bf? ia af th _ _) =>
            return some { st with steps := steps.set (steps.size - 1) (v?, .stack (.counterStack obj true fc bf? ia af th true false)) (by omega), idx := idx + 2 }
          | _ => pure ()
    if let some st' := tryFoldInlinePostStepB? qp steps hsteps v? prev sl st then return some st'

    -- `"[Then ]Repeat this process <N> more times / once / X more times."` (`Professor Onyx`, `Another Round`, `Calamity, Galloping Inferno`)
    let repRest? :=
      (sl.dropPrefixLow? "repeat this process ").orElse fun _ =>
        sl.dropPrefixLow? "then repeat this process "
    if let some repRest := repRest? then
      let repLow := lower (cleanClause repRest)
      let countVal? : Option ValueExpr :=
        if repLow == "once" then some (.const 2)
        else if repLow == "x more times" then some (.binary .add .chosenX (.const 1))
        else match dropSuffixCI? repRest " more times" with
          | some nStr => (parseNatWord? nStr).map fun n => .const (Int.ofNat (n + 1))
          | none => none
      if let some cntV := countVal? then
        let (vLoop, ctx1) := ctx.allocLoopVar
        let allBody := assembleBoundSteps steps
        return some { ctx := ctx1, steps := #[(none, .forEach (.repeatTimes cntV) vLoop allBody)], idx := idx + 1 }
    -- `"If <cond>, <extra> and repeat this process."` (`The Tale of Tamiyo`, `Grist, the Hunger Tide`)
    if let some ifRest := sl.dropPrefixLow? "if " then
      if let some condStr := dropSuffixCI? ifRest ", draw a card and repeat this process" then
        let (vLoop, ctx1) := ctx.allocLoopVar
        let condCtx := { ctx1 with lastActionVar? := some vLoop }
        if let some cond := parseInstrCondition? condStr cardName (some condCtx) then
          let stepBody : Instruction :=
            .bind vLoop prev (.ifCond cond (.player (.drawCards .you (.const 1))) .noop)
          return some { ctx := ctx1, steps := steps.set (steps.size - 1) (none, .repeatWhile cond vLoop stepBody false) (by omega), idx := idx + 1 }
      if let some preRep := dropSuffixCI? ifRest " and repeat this process" then
        if let some (condStr, extraStr) := splitFirstUnquotedCI? preRep ", " then
          let (vLoop, ctx1) := ctx.allocLoopVar
          let condCtx := { ctx1 with lastActionVar? := some vLoop }
          if let some cond := parseInstrCondition? condStr cardName (some condCtx) then
            if let some (extraInstr, _, ctx2) := parseSingleClause qp condCtx extraStr then
              let allPrev := flattenInstrSeq (steps.map Prod.snd)
              let stepBody : Instruction := .bind vLoop allPrev (.ifCond cond extraInstr .noop)
              return some { ctx := ctx2, steps := #[(none, .repeatWhile cond vLoop stepBody false)], idx := idx + 1 }
    -- `"If <cond>, repeat this process once."` (`Zimone and Dina`)
    if let some ifRest := sl.dropPrefixLow? "if " then
      if let some condStr := dropSuffixCI? ifRest ", repeat this process once" then
        if let some cond := parseInstrCondition? condStr cardName (some ctx) then
          let allBody := assembleBoundSteps steps
          return some { ctx, steps := #[(none, .seq #[allBody, .ifCond cond allBody .noop])], idx := idx + 1 }
    -- `"If <cond>, repeat this process."` (`Sphinx's Tutelage`, `Hoarder's Greed`)
    if let some ifRest := sl.dropPrefixLow? "if " then
      if let some condStr := dropSuffixCI? ifRest ", repeat this process" then
        let cLow := lower (cleanClause condStr)
        let prevEndsWithFlip : Bool :=
          match prev with
          | .player (.flipCoin ..) => true
          | .seq xs => xs.back?.any (fun | .player (.flipCoin ..) => true | _ => false)
          | _ => false
        if (cLow == "you lose the flip" || cLow == "not (you do)") && prevEndsWithFlip then
          let (vLoop, ctx2) := ctx.allocLoopVar
          let prefixSteps := (steps.extract 0 (steps.size - 1)).map Prod.snd
          let stepBody := flattenInstrSeq (prefixSteps.push prev)
          return some { ctx := ctx2, steps := #[(none, .repeatWhile (.not (.stepSucceeded vLoop)) vLoop stepBody false)], idx := idx + 1 }
        if (cLow == "you win" || cLow == "you win the clash") &&
            (match prev with | .player (.clash ..) => true | _ => false) then
          let (vLoop, ctx2) := ctx.allocLoopVar
          let prefixSteps := (steps.extract 0 (steps.size - 1)).map Prod.snd
          let stepBody := flattenInstrSeq (prefixSteps.push prev)
          return some { ctx := ctx2, steps := #[(none, .repeatWhile (.cmp .ge (.stepMetric .clashWon vLoop) (.const 1)) vLoop stepBody false)], idx := idx + 1 }
        -- Multi-step repeat (e.g. `Sin, Spira's Punishment`: exile a card, then create a copy; if the exiled card is a land, repeat)
        if hge2 : steps.size >= 2 then
          match steps[steps.size - 2]'(by omega), prev with
          | (some vPrev, prevMove@(.moveZone _ .exile .exile _)), .create (.tokens ..) =>
            if instrMentionsVar vPrev prev then
              let condCtx := { ctx with lastActionVar? := some vPrev }
              if let some cond := parseInstrCondition? condStr cardName (some condCtx) then
                let (vLoop, ctx2) := ctx.allocLoopVar
                let body := Instruction.bind vPrev prevMove prev
                let prefixSteps := steps.extract 0 (steps.size - 2)
                return some { ctx := ctx2, steps := prefixSteps.push (none, .repeatWhile cond vLoop body), idx := idx + 1 }
          | _, _ => pure ()
        let (vBind, ctx1) := match v? with
          | some v => (v, ctx)
          | none => ctx.allocVar
        let condCtx := { ctx1 with lastActionVar? := some vBind }
        if let some cond := parseInstrCondition? condStr cardName (some condCtx) then
          return some { ctx := ctx1, steps := steps.set (steps.size - 1) (none, .repeatWhile cond vBind prev) (by omega), idx := idx + 1 }

    -- `"It enters tapped and attacking."` / `"It enters tapped."` / `"It enters attacking."` after `PermanentOp.meld` (`Mishra, Claimed by Gix`)
    if sLow == "it enters tapped and attacking" || sLow == "it enters tapped" || sLow == "it enters attacking" then
      let tapM := sLow.contains "tapped"
      let atkM := sLow.contains "attacking"
      let patchMeld : Instruction → Option Instruction
        | .permanent (.meld pp mc t a) => some (.permanent (.meld pp mc (t || tapM) (a || atkM)))
        | .ifCond c (.permanent (.meld pp mc t a)) e => some (.ifCond c (.permanent (.meld pp mc (t || tapM) (a || atkM))) e)
        | _ => none
      if let some patched := patchMeld prev then
        return some { st with steps := steps.set (steps.size - 1) (v?, patched) (by omega), idx := idx + 1 }

    -- `"A spell cast by an opponent this way costs {N} more to cast."` (`Soul Partition`)
    if let some costTail := sl.dropPrefixLow? "a spell cast by an opponent this way costs " then
      if let some st' := tryFoldExtraGenericCost? steps hsteps v? prev costTail st (opponentOnly := true) then
        return some st'

    -- `"A/Each spell cast this way costs {N} more/less to cast."` / `"Spells [you] cast this way cost {N} less to cast."`
    if let some costTail := (sl.dropPrefixLow? "a spell cast this way costs ").orElse fun _ =>
        (sl.dropPrefixLow? "each spell cast this way costs ").orElse fun _ =>
        (sl.dropPrefixLow? "spells you cast this way cost ").orElse fun _ =>
        sl.dropPrefixLow? "spells cast this way cost " then
      if let some st' := tryFoldExtraGenericCost? steps hsteps v? prev costTail st then
        return some st'

    -- `"If you cast a creature spell this way, it gains haste and ... sacrifice ..."` (`Strago and Relm`)
    if sLow == "if you cast a creature spell this way, it gains haste and \"at the beginning of the end step, sacrifice this creature.\"" ||
        sLow == "if you cast a creature spell this way, it gains haste and \"at the beginning of the end step, sacrifice this creature\"" ||
        sLow == "if you cast a creature spell this way, it gains haste and you sacrifice it at the beginning of the next end step" then
      let patchHasteSac (gpp : GrantPlayPermSpec) : GrantPlayPermSpec :=
        { gpp with grantCreatureHasteAndEndStepSacrifice := true }
      let pInstr? : Option Instruction :=
        match prev with
        | .stack (.mayCastOrPlay o gpp) => some (.stack (.mayCastOrPlay o (patchHasteSac gpp)))
        | .moveZone obj .exile .exile mods =>
          mods.grantPlayPerm?.map fun gpp => .moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchHasteSac gpp) }
        | _ => none
      if let some pInstr := pInstr? then
        return some { st with steps := steps.set (steps.size - 1) (v?, pInstr) (by omega), idx := idx + 1 }

    -- `"Each/A land played this way enters tapped."` (`Lightstall Inquisitor`)
    if sLow == "each land played this way enters tapped" || sLow == "a land played this way enters tapped" then
      let patchLandTapped (gpp : GrantPlayPermSpec) : GrantPlayPermSpec :=
        { gpp with landEntersTapped := true }
      let pInstr? : Option Instruction :=
        match prev with
        | .stack (.mayCastOrPlay o gpp) => some (.stack (.mayCastOrPlay o (patchLandTapped gpp)))
        | .moveZone obj .exile .exile mods =>
          mods.grantPlayPerm?.map fun gpp => .moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchLandTapped gpp) }
        | .optional w none (.moveZone obj .exile .exile mods) .noop =>
          mods.grantPlayPerm?.map fun gpp => .optional w none (.moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchLandTapped gpp) }) .noop
        | .forEach it fv (.moveZone obj .exile .exile mods) =>
          mods.grantPlayPerm?.map fun gpp => .forEach it fv (.moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchLandTapped gpp) })
        | _ => none
      if let some pInstr := pInstr? then
        return some { st with steps := steps.set (steps.size - 1) (v?, pInstr) (by omega), idx := idx + 1 }

    -- `"When you play a card this way, <self> deals N damage to each player."` (`Fires of Mount Doom`)
    if let some playDmgRest := sl.dropPrefixLow? "when you play a card this way, " then
      if let some (srcS, dmgTail) := splitFirstUnquotedCI? playDmgRest " deals " then
        let srcNorm := cleanClause (replaceCardNameOutsideQuotes srcS cardName "this permanent")
        if isSelfObjectPhrase srcNorm then
          if let some nStr := dropSuffixCI? dmgTail " damage to each player" then
            if let some n := parseNatWord? nStr then
              let patchPlayDmg (gpp : GrantPlayPermSpec) : GrantPlayPermSpec :=
                { gpp with dealDamageToEachPlayerOnPlay := n }
              let pInstr? : Option Instruction :=
                match prev with
                | .stack (.mayCastOrPlay o gpp) => some (.stack (.mayCastOrPlay o (patchPlayDmg gpp)))
                | .moveZone obj .exile .exile mods =>
                  mods.grantPlayPerm?.map fun gpp => .moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchPlayDmg gpp) }
                | _ => none
              if let some pInstr := pInstr? then
                return some { st with steps := steps.set (steps.size - 1) (v?, pInstr) (by omega), idx := idx + 1 }

    -- `"If you can't, <fallback>."` / `"If not (you do), <fallback>."` / `"If you don't, <fallback>."` (after conditional optional, e.g. Fishing Gear)
    let cantRest? :=
      (sl.dropPrefixLow? "if you can't, ").orElse fun _ =>
      (sl.dropPrefixLow? "if not (you do), ").orElse fun _ =>
      (match prev with
        | .ifCond _ (.optional ..) .noop => sl.dropPrefixLow? "if you don't, "
        | _ => none).orElse fun _ =>
      (sl.dropPrefixLow? "if you don't draw a card this way, ").orElse fun _ =>
      (sl.dropPrefixLow? "if you didn't draw a card this way, ").orElse fun _ =>
      (sl.dropPrefixLow? "if you don't put a card into your hand this way, ").orElse fun _ =>
      sl.dropPrefixLow? "if you didn't put a card into your hand this way, "
    if let some fbStr := cantRest? then
      if let some st' := tryFoldCantFallback? qp ctx steps hsteps v? prev fbStr st then
        return some st'

    -- `"The token enters with X <k> counters on it, where X is <val>."` (`Printlifter Ooze`)
    if let some tokEntRest := (sl.dropPrefixLow? "the token enters with ").orElse
        (fun _ => (sl.dropPrefixLow? "that token enters with ").orElse
          (fun _ => sl.dropPrefixLow? "those tokens enter with ")) then
      match prev with
      | .create (.tokens w c sp m) =>
        let (ctrPart0, xVal?) : String × Option ValueExpr :=
          match splitLastUnquotedCI? tokEntRest ", where x is " with
          | some (a, b) =>
            let xv? := (parseValueWithCtx ctx b).map fun xv =>
              -- "other creatures you control" on a token's enter-with-counters clause means
              -- creatures other than the entering token (which isn't on the battlefield yet),
              -- not other than the source permanent (CR 614.1c, e.g. Printlifter Ooze).
              let dropOtherThis : ExprTransform := {
                onObjectPred := fun
                  | .all ps => ObjectPred.andAll (ps.filter (· != .otherThan .this))
                  | p => p
              }
              dropOtherThis.mapValueExpr xv
            (a, xv?)
          | none => (tokEntRest, none)
        let ctrPart := ((dropSuffixCI? ctrPart0 " on it").orElse fun _ => dropSuffixCI? ctrPart0 " on them") |>.getD ctrPart0
        if let some (k, v0) := parseCounterSpec? ctrPart then
          let v := match xVal? with | some xv => substValueX xv v0 | none => v0
          return some { st with steps := steps.set (steps.size - 1) (v?, .create (.tokens w c sp { m with counters := m.counters.push (k, v) })) (by omega), idx := idx + 1 }
      | _ => pure ()

    -- Delayed token sacrifice/exile folding
    if let some st' := tryFoldDelayedTokenAction? ctx cardName steps sl st then
      return some st'

    -- Conditional exile-return-exile & delayed end-step return folding
    if let some st' := tryFoldDelayedExileReturn? sents sl steps hsteps v? prev st then
      return some st'

    -- `"Choose one of them. Until ..., you may play that card."` (`Heroes' Hangout`)
    if sLow == "choose one of them" then
      if h1 : idx + 1 < sents.size then
        match prev with
        | .moveZone obj .exile .exile mods =>
          if mods.grantPlayPerm?.isNone then
            if let some (_, gpp, ctx1) := parseGrantPlayPermClause? ctx sents[idx + 1] then
              let gpp1 : GrantPlayPermSpec := { gpp with maxCasts? := some 1 }
              return some { ctx := ctx1, steps := steps.set (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with grantPlayPerm? := some gpp1 }) (by omega), idx := idx + 2 }
        | _ => pure ()

    -- Trailing play-permission sentence folding into preceding exile `MoveZone`
    if let some st' := tryFoldTrailingPlayPerm? ctx sents sent steps hsteps v? prev st then
      return some st'

  tryFoldCopyOrMayCastPair? qp ctx sents sent sLow steps idx

end Mtg.Engine.Parser
