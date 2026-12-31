import Mtg.Engine.Card.Parser.InstructionClause

/-!
# Stage-4b-iii Conditional, Optional & Reflexive Combinators (`InstructionCombinators`)

Sentence-level `instead`/bonus, optional/reflexive, conditional, and
finalization combinators compiling in parallel with `InstructionModal`,
`InstructionIdioms`, and `InstructionPostModifiers`.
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
          if hsteps : 0 < steps.size then
            let (v?, prev) := steps[steps.size - 1]
            match prev with
            | .create (.tokens w c sp m) =>
              let alt := Instruction.create (.tokens w c sp { m with tapped := true, attacking := true })
              return some { st with steps := steps.set (steps.size - 1) (v?, .ifCond cond alt prev) (by omega), idx := idx + 1 }
            | _ => pure ()

  -- Form 0b: `"If <cond>, they enter tapped and attacking"` / `"If <cond>, it enters tapped and attacking"` (`The Last Ronin's Technique`)
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (condStr, enterRest) := splitFirstUnquotedCI? ifRest ", " then
      let eLow := lower enterRest
      if eLow == "they enter tapped and attacking" || eLow == "it enters tapped and attacking" then
        if let some cond := parseInstrCondition? condStr cardName (some { ctx with lastActionVar? := none }) then
          if hsteps : 0 < steps.size then
            let (v?, prev) := steps[steps.size - 1]
            match prev with
            | .create (.tokens w c sp m) =>
              let alt := Instruction.create (.tokens w c sp { m with tapped := true, attacking := true })
              return some { st with steps := steps.set (steps.size - 1) (v?, .ifCond cond alt prev) (by omega), idx := idx + 1 }
            | _ => pure ()

  -- Form 1: `"<alt> instead if <cond>"`
  if let some (altPart, condPart) := sl.splitFirstLow? " instead if " then
    if let some cond := parseInstrCondition? condPart cardName (some ctx) then
      let altRes? : Option (Instruction × TargetSpec) :=
        if !(lower altPart).contains "target" then
          (parseSingleClause qp { ctx with lastActionVar? := none } altPart).map (fun (i, _, _) => (i, .none))
            |>.orElse fun _ =>
              if hsteps : 0 < steps.size then
                match (steps[steps.size - 1]'(by omega)).2 with
                | .damage (.deal prevSrc prevTo _ prevFl) =>
                  let altNorm := cleanClause (replaceCardNameOutsideQuotes altPart cardName "this permanent")
                  match splitFirstUnquotedCI? altNorm " deals " with
                  | some (srcStr, dmgTail) =>
                    match dropSuffixCI? dmgTail " damage" with
                    | some amtStr =>
                      let src? : Option ObjectExpr :=
                        if lower srcStr == "it" || isSelfObjectPhrase srcStr then some prevSrc
                        else (parseObjWithCtx ctx srcStr).map Prod.fst
                      match src?, parseValueWithCtx ctx amtStr with
                      | some src, some amt => some (.damage (.deal src prevTo amt prevFl), .none)
                      | _, _ => none
                    | none => none
                  | none => none
                | _ => none
              else none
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
      let condCtx :=
        if steps.size >= 1 && (steps.back?.bind Prod.fst) == ctx.lastActionVar? then
          { ctx with lastActionVar? := none }
        else ctx
      if let some cond := parseInstrCondition? condStr cardName (some condCtx) then
        let thoseTokensInstead? : Option (Instruction × TargetSpec) :=
          match dropPrefixCI? insteadBody "create ", steps.back?.map Prod.snd with
          | some cRest, some (.create (.tokens w _ sp mods)) =>
            match splitFirstUnquotedCI? cRest " of those tokens, where x is " with
            | some (nStr, xValStr) =>
              if lower (cleanClause nStr) == "x" then
                (parseValueWithCtx ctx xValStr).map fun v => (.create (.tokens w v sp mods), .none)
              else none
            | none =>
              match dropSuffixCI? cRest " of those tokens" with
              | some nStr => (parseCountVal? nStr).map fun nv => (.create (.tokens w nv sp mods), .none)
              | none => none
          | _, _ => none
        let altRes? : Option (Instruction × TargetSpec) :=
          thoseTokensInstead?.orElse fun _ =>
          if !(lower insteadBody).contains "target" then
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
      if hk : k < sents.size then
        if (lower (cleanClause sents[k])).endsWith " instead" then
          insteadIdx? := some k
          break
    if let some endK := insteadIdx? then
      let condCtx :=
        if steps.size >= 1 && (steps.back?.bind Prod.fst) == ctx.lastActionVar? then
          { ctx with lastActionVar? := none }
        else ctx
      let condAndFirst? : Option (Condition × String) :=
        match splitFirstUnquotedCI? ifRest ", " with
        | some (cStr, ft) =>
          match parseInstrCondition? cStr cardName (some condCtx) with
          | some c => some (c, ft)
          | none =>
            match splitLastUnquotedCI? ifRest ", " with
            | some (cStr2, ft2) => (parseInstrCondition? cStr2 cardName (some condCtx)).map (·, ft2)
            | none => none
        | none => none
      if let some (cond, firstThen) := condAndFirst? then
          let mut thenSents : Array String := #[]
          if endK == idx then
            thenSents := #[(dropSuffixCI? firstThen " instead").getD firstThen]
          else
            thenSents := thenSents.push firstThen
            for k in [idx + 1 : endK] do
              if let some sk := sents[k]? then
                thenSents := thenSents.push (cleanClause sk)
            let lastRaw := cleanClause (sents[endK]?.getD "")
            thenSents := thenSents.push ((dropSuffixCI? lastRaw " instead").getD lastRaw)
          let thenJoined := String.intercalate ". " thenSents.toList
          let thoseTokensAlt? : Option (Instruction × TargetSpec) :=
            if thenSents.size == 1 then
              match dropPrefixCI? thenJoined "create ", steps.back?.map Prod.snd with
              | some cRest, some (.create (.tokens w _ sp mods)) =>
                match dropSuffixCI? cRest " of those tokens" with
                | some nStr => (parseCountVal? nStr).map fun nv => (.create (.tokens w nv sp mods), .none)
                | none => none
              | _, _ => none
            else none
          let dealsInsteadAlt? : Option (Instruction × TargetSpec) :=
            if thenSents.size == 1 then
              let tjClean := cleanClause (replaceCardNameOutsideQuotes thenJoined cardName "this permanent")
              let tjSl := LowerSlice.of tjClean
              let amtStr? :=
                ((tjSl.dropPrefixLow? "it deals ").orElse fun _ =>
                  (tjSl.dropPrefixLow? "this permanent deals ").orElse fun _ =>
                  tjSl.dropPrefixLow? "the creature you control deals ").bind fun r =>
                  (dropPrefixCI? r "damage equal to ").orElse fun _ =>
                  (dropSuffixCI? r " damage").orElse fun _ =>
                    (dropSuffixCI? r " damage to that target").orElse fun _ =>
                      (dropSuffixCI? r " damage to itself").orElse fun _ =>
                        dropSuffixCI? r " damage to it"
              match steps[steps.size - 1]? with
              | some (_, .damage (.deal src rec prevAmt fl)) =>
                amtStr?.bind fun aStr =>
                  if lower (cleanClause aStr) == "twice that much" then
                    some (.damage (.deal src rec (.binary .mul (.const 2) prevAmt) fl), .none)
                  else
                    (parseValueWithCtx ctx aStr).map fun v => (.damage (.deal src rec v fl), .none)
              | some (_, .damage (.fight src rec true)) =>
                let twiceFight :=
                  let rLow := lower (cleanClause tjClean)
                  rLow == "it deals damage equal to twice its power to it" ||
                  rLow == "it deals damage equal to twice its power to that target" ||
                  amtStr?.any (fun aStr => lower (cleanClause aStr) == "twice that much")
                if twiceFight then
                  some (.damage (.deal src (.objects rec) (.binary .mul (.const 2) (.objectStat .power src))), .none)
                else none
              | _ => none
            else none
          let searchInsteadAlt? : Option (Instruction × TargetSpec) :=
            if thenSents.size == 1 then
              match steps[steps.size - 1]? with
              | some (_, .player (.searchLibrary sp)) =>
                let tjLow := lower (cleanClause thenJoined)
                if tjLow == "put that card onto the battlefield" ||
                    tjLow == "put that card onto the battlefield under your control" then
                  some (.player (.searchLibrary { sp with dest := .battlefield .controller }), .none)
                else if tjLow == "put that card onto the battlefield tapped" ||
                    tjLow == "put that card onto the battlefield tapped under your control" then
                  some (.player (.searchLibrary { sp with dest := .battlefield .controller, mods := { sp.mods with tapped := true } }), .none)
                else none
              | _ => none
            else none
          let manaInsteadAlt? : Option (Instruction × TargetSpec) :=
            if thenSents.size == 1 then
              match steps[steps.size - 1]? with
              | some (_, .player (.addMana who { spec := .colorAmong pal true, .. })) =>
                let tjSl := LowerSlice.of (cleanClause thenJoined)
                match tjSl.dropPrefixLow? "add " with
                | some addTail =>
                  match dropSuffixCI? addTail " mana of that type" with
                  | some nStr =>
                    (parseNatWord? nStr).map fun n =>
                      (.player (.addMana who { spec := .oneOf pal (.const (Int.ofNat n)) }), .none)
                  | none => none
                | none => none
              | _ => none
            else none
          let basePtInsteadAlt? : Option (Instruction × TargetSpec) :=
            if thenSents.size == 1 then
              match steps[steps.size - 1]? with
              | some (_, .installEffect (.applyContinuous prevDur prevObj (.all prevMods))) =>
                if prevMods.any (fun | .setBasePT .. => true | _ => false) then
                  match parseSingleClause qp { ctx with lastActionVar? := none } thenJoined with
                  | some (.installEffect (.applyContinuous _ altObj (.setBasePT p t)), _, _) =>
                    if altObj == prevObj then
                      let patched := prevMods.map fun
                        | .setBasePT .. => .setBasePT p t
                        | other => other
                      some (.installEffect (.applyContinuous prevDur prevObj (.all patched)), .none)
                    else none
                  | _ => none
                else none
              | _ => none
            else none
          let altBodyAndTargets? : Option (Instruction × TargetSpec) :=
            thoseTokensAlt?.orElse fun _ =>
            dealsInsteadAlt?.orElse fun _ =>
            searchInsteadAlt?.orElse fun _ =>
            manaInsteadAlt?.orElse fun _ =>
            basePtInsteadAlt?.orElse fun _ =>
              let chosenTypeVar? : Option VarId :=
                if steps.size >= 2 then
                  Id.run do
                    let mut found : Option VarId := none
                    for k in [0 : steps.size - 1] do
                      if hk : k < steps.size then
                        match steps[k] with
                        | (some v, .player (.choose _ .creatureType)) => found := some v
                        | _ => pure ()
                    return found
                else none
              let bodyCtx : DiscourseCtx :=
                let subj? := match cond with
                  | .exists (.filter .costPaidObjects _) => some .costPaidObjects
                  | _ => ctx.lastSubject?
                { ctx with lastActionVar? := chosenTypeVar?, lastSubject? := subj? }
              if thenSents.size == 1 && !(lower thenJoined).contains "target" then
                (parseSingleClause qp bodyCtx thenJoined).map fun (i, _, _) => (i, .none)
              else
                (recParse thenJoined { cardName, isTrigger := opts.isTrigger, initLastActionVar? := chosenTypeVar?, initLastSubject? := bodyCtx.lastSubject? }).map fun e => (e.body, e.targets)
          if let some (altBody, altTargets) := altBodyAndTargets? then
            let (steps', ctx') := applyInsteadStep cond altBody altTargets steps ctx
            return some { ctx := ctx', steps := steps', idx := endK + 1 }

  return none

/-- Multi-sentence optional & reflexive pairs (`[Then ]You may ... If/When you do, ...`,
`[Then ]<who> may ... If <who> does/doesn't, ...`) (Section 2g). -/
@[noinline] private def tryParseYouMayPair? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect)
    (sents : Array String) (nxtSl : LowerSlice) (st : EffectLoopState) (mayBody0 : String) :
    Option EffectLoopState := Id.run do
  let idx := st.idx
  let ctx := st.ctx
  let steps := st.steps
  let cardName := opts.cardName
  let (mayBody, maxTimes, parsedCost?, mayBoundX?) : String × Nat × Option CostSpec × Option ValueExpr :=
    match splitLastUnquotedCI? mayBody0 ", where x is " with
    | some (lhs, xStr) =>
      match parseValueWithCtx ctx xStr with
      | some xv =>
        let (mb, mt, pc0?) := parseMayUpToCost cardName lhs
        match pc0? with
        | some c0 =>
          let tr : AstTransform := { expr := { onValueExpr := fun | .chosenX => xv | other => other } }
          (mb, mt, some (tr.mapCostSpec c0), some xv)
        | none =>
          let (mb, mt, pc?) := parseMayUpToCost cardName mayBody0
          (mb, mt, pc?, none)
      | none =>
        let (mb, mt, pc?) := parseMayUpToCost cardName mayBody0
        (mb, mt, pc?, none)
    | none =>
      let (mb, mt, pc?) := parseMayUpToCost cardName mayBody0
      (mb, mt, pc?, none)
  let parsedCost? := parsedCost?.filter fun c0 =>
    !c0.items.any fun | .discard _ .entireHand => true | _ => false
  -- Multi-sentence `"You may search your library ..."` (e.g., `Guidelight Pathmaker`, `Scholar of New Horizons`)
  if (lower mayBody).startsWith "search " &&
      !(nxtSl.startsWithLow "if you do, ") && !(nxtSl.startsWithLow "when you do, ") &&
      !(nxtSl.startsWithLow "if you don't, ") && !(nxtSl.startsWithLow "otherwise, ") &&
      !(nxtSl.startsWithLow "if you search your library this way, ") &&
      !(nxtSl.startsWithLow "if you searched your library this way, ") then
    let fakeSents : Array String := #[mayBody] ++ sents.extract (idx + 1) sents.size
    if let some (searchI, searchConsumed, ctxSearch) := parseSearchLibrarySeq? ctx fakeSents 0 then
      if searchConsumed >= 2 then
        return some {
          ctx := ctxSearch
          steps := steps.push (none, .optional .you none searchI .noop maxTimes)
          idx := idx + searchConsumed
        }
  -- `Armored Kincaller`: `"you may <action>. If you do or [if ]<cond>, <follow>."`
  if let some orIfRest := (nxtSl.dropPrefixLow? "if you do or if ").orElse (fun _ => nxtSl.dropPrefixLow? "if you do or ") then
    if let some (condStr, followStr) := splitFirstUnquotedCI? orIfRest ", " then
      if let some cond := parseInstrCondition? condStr cardName (some ctx) then
        if let some cost0 := parsedCost? then
          let (vOpt, ctxMid) := ctx.allocVar
          if let some (followI, _, ctxFinal) := parseSingleClause qp ctxMid followStr then
            let optI : Instruction := .optional .you (some cost0) .noop .noop maxTimes
            return some {
              ctx := ctxFinal
              steps := steps.push (some vOpt, optI) |>.push (none, .ifCond (.any #[.stepSucceeded vOpt, cond]) followI .noop)
              idx := idx + 2
            }
        else if let some (actInstr, _, ctx1) := parseSingleClause qp ctx mayBody then
          let (vOpt, ctxMid) := ctx1.allocVar
          if let some (followI, _, ctxFinal) := parseSingleClause qp ctxMid followStr then
            let optI : Instruction := .optional .you none actInstr .noop maxTimes
            return some {
              ctx := ctxFinal
              steps := steps.push (some vOpt, optI) |>.push (none, .ifCond (.any #[.stepSucceeded vOpt, cond]) followI .noop)
              idx := idx + 2
            }
  let searchFollow? : Option String :=
    if (lower mayBody).startsWith "search your library" then
      (nxtSl.dropPrefixLow? "if you search your library this way, ").orElse fun _ =>
        nxtSl.dropPrefixLow? "if you searched your library this way, "
    else none
  if let some followStr0 := (if nxtSl.startsWithLow "if you do, when you do, " then none else nxtSl.dropPrefixLow? "if you do, ").orElse
      (fun _ => (nxtSl.dropPrefixLow? "if you pay, ").orElse (fun _ => searchFollow?)) then
    let followStr1 :=
      if searchFollow?.isSome then
        match dropSuffixCI? followStr0 ", then shuffle" with
        | some pre => pre ++ "; shuffle"
        | none => followStr0
      else followStr0
    let followStr :=
      let s1 := (dropPrefixCI? followStr1 "also ").getD followStr1
      s1.replace " also " " "
    let mut onNo : Instruction := .noop
    let mut extraConsumed : Nat := 0
    let fLow := lower followStr
    let mbLow := lower mayBody
    -- `Springheart Nantuko`: `"you may pay <cost> if <cond>. If you do, <onYes>. If you didn't [create a token this way], <onNo>."`
    if let some (payPre, ifCondStr) := splitFirstUnquotedCI? mayBody0 " if " then
      let (_, _, condCost?) := parseMayUpToCost cardName payPre
      if let some cost0 := condCost? then
        if let some cond := parseInstrCondition? ifCondStr cardName (some ctx) then
          let yesCtx : DiscourseCtx :=
            match cond with
            | .exists (.filter .attachedHost _) => { ctx with lastSubject? := some .attachedHost }
            | _ => ctx
          if let some (onYesI, _, ctxYes) := parseSingleClause qp yesCtx followStr then
            let mut onNoI : Instruction := .noop
            let mut ctxEnd := ctxYes
            let mut cons := 2
            if h2 : idx + 2 < sents.size then
              let s2Clean := cleanClause sents[idx + 2]
              let s2Sl := LowerSlice.of s2Clean
              let elseTail? :=
                (s2Sl.dropPrefixLow? "if you didn't create a token this way, ").orElse fun _ =>
                (s2Sl.dropPrefixLow? "if you didn't, ").orElse fun _ =>
                (s2Sl.dropPrefixLow? "if you don't, ").orElse fun _ =>
                s2Sl.dropPrefixLow? "otherwise, "
              if let some elseStr := elseTail? then
                if let some (ei, _, ctxE) := parseSingleClause qp ctxYes elseStr then
                  onNoI := ei; ctxEnd := ctxE; cons := 3
            return some {
              ctx := ctxEnd
              steps := steps.push (none, .ifCond cond (.optional .you (some cost0) onYesI onNoI maxTimes) onNoI)
              idx := idx + cons
            }
    -- `Party Thrasher`: `"you may discard a card. If you do, exile the top N cards of your library, then choose one of them. You may play that card this turn."`
    if let some cost0 := parsedCost? then
      let partyThrasherAmt? : Option ValueExpr :=
        match splitFirstUnquotedCI? followStr ", then choose one of them" with
        | some (exPart, chTail) =>
          if chTail.isEmpty then
            match dropPrefixCI? exPart "exile the top " with
            | some topRest =>
              match (dropSuffixCI? topRest " cards of your library").orElse (fun _ => dropSuffixCI? topRest " card of your library") with
              | some nStr => parseValueWithCtx ctx nStr
              | none => none
            | none => none
          else none
        | none =>
          match splitFirstUnquotedCI? followStr ", then choose a card exiled this way" with
          | some (exPart, chTail) =>
            if chTail.isEmpty then
              match dropPrefixCI? exPart "exile a number of cards from the top of your library equal to " with
              | some nStr => parseValueWithCtx ctx nStr
              | none => none
            else none
          | none => none
      if let some amt := partyThrasherAmt? then
        if h2 : idx + 2 < sents.size then
          let s2 := cleanClause sents[idx + 2]
          let (vEx, ctx1) := ctx.allocVar
          let (vCh, ctx2) := ctx1.allocVar
          if let some (_, gpp, ctx3) := parseGrantPlayPermClause? ctx2 s2 then
            let exI : Instruction := .moveZone (.topOfLibrary .you amt) .exile .exile {}
            let chI : Instruction := .player (.chooseObjects .you (.stepObjects vEx) (.exact (.const 1)))
            let playI : Instruction := .stack (.mayCastOrPlay (.stepObjects vCh) gpp)
            let body := Instruction.bind vEx exI (.bind vCh chI playI)
            return some {
              ctx := ctx3
              steps := steps.push (none, .optional .you (some cost0) body .noop maxTimes)
              idx := idx + 3
            }
    -- `Suppression Ray`: `"You may pay any amount of {E}. If you do, choose up to that many <X>. Put <ctr> on each of them."`
    if let some cost0 := parsedCost? then
      if fLow.startsWith "choose up to that many " && !fLow.contains "target" then
        if h2 : idx + 2 < sents.size then
          let s2Clean := cleanClause sents[idx + 2]
          let s2Sl := LowerSlice.of s2Clean
          if let some putTail := s2Sl.dropPrefixLow? "put " then
            if let some ctrStr := (dropSuffixCI? putTail " on each of them").orElse
                (fun _ => dropSuffixCI? putTail " on them") then
              if let some (k, v) := parseCounterSpec? ctrStr then
                let poolObj : ObjectExpr :=
                  match ctx.lastActionVar? with
                  | some vPrev => .stepObjects vPrev
                  | none => .inZones .battlefield (.hasType .creature)
                let putI : Instruction := .permanent (.modifyCounters (.put k v false) poolObj
                  (some { chooser := .controller, count := .upTo .eventAmount }))
                return some {
                  ctx
                  steps := steps.push (none, .optional .you (some cost0) putI .noop maxTimes)
                  idx := idx + 3
                }
    -- `Jace Reawakened` / `Kellan Joins Up`: `"You may exile <X> from your hand. If you do, it becomes plotted."`
    if fLow == "it becomes plotted" || fLow == "that card becomes plotted" then
      if let some (.moveZone obj .exile .exile mods, _, ctx1) := parseSingleClause qp ctx mayBody then
        return some {
          ctx := ctx1
          steps := steps.push (none, .optional .you none (.moveZone obj .exile .exile { mods with becomesPlotted := true }) .noop maxTimes)
          idx := idx + 2
        }
    -- `"You may look at the top X cards of your library... If you do, put/reveal ..."` (`Cream of the Crop`, `Planar Atlas`)
    if (mbLow.startsWith "look at " || mbLow.startsWith "reveal ") && (fLow.startsWith "put " || fLow.startsWith "reveal ") then
      let fakeSents : Array String := #[mayBody, followStr] ++ sents.extract (idx + 2) sents.size
      if let some (inspI, inspConsumed, ctxInsp) := parseInspectLibrarySeq? ctx fakeSents 0 then
        if inspConsumed >= 2 then
          return some { ctx := ctxInsp, steps := steps.push (none, .optional .you none inspI .noop maxTimes), idx := idx + inspConsumed }
    -- `"You may sacrifice one of them. If you do, reveal cards from the top of your library until ... Put ..."` (`Descendants' Fury`)
    if (mbLow == "sacrifice one of them" || mbLow == "sacrifice one of those creatures") &&
        (fLow.startsWith "reveal " || fLow.startsWith "exile cards ") then
      let (vSac, ctxSac) := ctx.allocVar
      let sacI : Instruction :=
        .moveZone .triggerSubject .graveyard .sacrifice
          { choice? := some { chooser := .controller, count := .exact (.const 1) } }
      let fakeSents : Array String := #[followStr] ++ sents.extract (idx + 2) sents.size
      if let some (inspI, inspConsumed, ctxInsp) := parseInspectLibrarySeq? ctxSac fakeSents 0 then
        return some {
          ctx := ctxInsp
          steps := steps.push (none, .optional .you none (.bind vSac sacI inspI) .noop maxTimes)
          idx := idx + 1 + inspConsumed
        }
    let costIsSacOrBehold := match parsedCost? with
      | some c0 => c0.items.any fun
        | .sacrifice .. | .behold .. | .blight .. => true
        | .exile _ zs _ _ => zs == .yourHand
        | _ => false
      | none => false
    let costIsPayOnly := match parsedCost? with
      | some c0 => !c0.items.isEmpty && c0.items.all fun | .mana _ | .payLife _ | .payGenericValue _ | .payPlayerCounters _ _ => true | _ => false
      | none => false
    let isCreateSemi := fLow.startsWith "create " && fLow.contains "; "
    let refsStepAction := !costIsPayOnly && !isCreateSemi && (fLow.contains "discarded this way" || fLow.contains "one of those objects" ||
      (!costIsSacOrBehold && (fLow.contains "those cards" || fLow.contains "those objects")))
    let isAttachedHostSac :=
      let mbLow := lower mayBody
      mbLow == "sacrifice enchanted or equipped permanent" ||
      mbLow == "sacrifice equipped creature" || mbLow == "sacrifice enchanted creature" ||
      (ctx.attachedHostCtx && mbLow == "sacrifice it")
    let isTargetCounterPut :=
      let mbLow := lower mayBody
      mbLow.startsWith "put " && mbLow.contains " counter" &&
        match ctx.lastSubject? with | some (.target _) | some .allTargets => true | _ => false
    if !refsStepAction && searchFollow?.isNone && !isAttachedHostSac && !isTargetCounterPut then
      if let some cost0Raw := parsedCost? then
        let cost0 : CostSpec :=
          let mbLow := lower mayBody0
          if ctx.isTrigger && !ctx.isSelfTrigger && ctx.lastSubject?.isNone &&
              mbLow.contains "its " && !mbLow.contains "this " then
            let tr : AstTransform := {
              expr := { onValueExpr := fun | .objectStat k .this => .objectStat k .triggerSubject | other => other }
            }
            tr.mapCostSpec cost0Raw
          else
            match ctx.lastSubject? with
            | some (.target slotIdx) =>
              if mbLow.contains "that permanent's" || mbLow.contains "that creature's" || mbLow.contains "that artifact's" then
                let tr : AstTransform := {
                  expr := { onValueExpr := fun | .objectStat k .triggerSubject => .objectStat k (.target slotIdx) | other => other }
                }
                tr.mapCostSpec cost0Raw
              else cost0Raw
            | _ => cost0Raw
        let (cost0, ctxWithCostSlots) : CostSpec × DiscourseCtx := Id.run do
          let mut cCur := ctx
          let mut items' : Array CostItem := #[]
          for it in cost0.items do
            match it with
            | .havePlayerDraw (.target _) cnt =>
              let pf : PlayerFilter :=
                if (lower mayBody).contains "target opponent" then .opponent else .any
              let (slotIdx, cNext) := cCur.pushTargetSlot { domain := .player pf }
              cCur := cNext
              items' := items'.push (.havePlayerDraw (.target slotIdx) cnt)
            | other => items' := items'.push other
          ({ cost0 with items := items' }, cCur)
        let hasExileCost := cost0.items.any fun | .exile _ zs _ _ => zs == .yourHand | _ => false
        let hasSac := hasExileCost || cost0.items.any fun | .sacrifice .. | .blight .. => true | _ => false
        let (vSac?, ctxForYes) :=
          if hasSac then
            let (v, c) := ctxWithCostSlots.allocVar
            (some v, if hasExileCost then { c with lastActionWasExile := true } else c)
          else (none, ctxWithCostSlots)
        let ctxForYes1 := match mayBoundX? with | some xv => { ctxForYes with boundX? := some xv } | none => ctxForYes
        -- Multi-sentence `"copy that ability/spell for each <filter> that [the] ability/spell could target. Each copy targets a different one of those ..."` (`Agrus Kos, Eternal Soldier`)
        if let some (tail, isAb) :=
            ((dropPrefixCI? followStr "copy that ability for each ").map (·, true)).orElse
              (fun _ => (dropPrefixCI? followStr "copy that spell for each ").map (·, false)) then
          let filterStr? :=
            if isAb then
              (dropSuffixCI? tail " that ability could target").orElse fun _ => dropSuffixCI? tail " that the ability could target"
            else
              (dropSuffixCI? tail " that the spell could target").orElse fun _ => dropSuffixCI? tail " that spell could target"
          if let some filterStr := filterStr? then
            if h2 : idx + 2 < sents.size then
              let s2Low := lower (cleanClause sents[idx + 2])
              if s2Low.startsWith "each copy targets a different one of those " then
                if let some np := parseNounPhrase filterStr then
                  let copyI : Instruction := .stack (.copyStackObject .triggerSubject (.const 1) false none false false none (some np.filter) isAb)
                  return some {
                    ctx := ctxForYes1
                    steps := steps.push (none, .optional .you (some cost0) copyI .noop maxTimes)
                    idx := idx + 3
                  }
        -- Multi-sentence library inspection inside `"you may pay <cost>. If you do, look at / reveal ..."` (`Trail of Crumbs`)
        if fLow.startsWith "look at " || fLow.startsWith "reveal " then
          let fakeSents : Array String := #[followStr] ++ sents.extract (idx + 2) sents.size
          if let some (inspI, inspConsumed, ctxInsp) := parseInspectLibrarySeq? ctxForYes1 fakeSents 0 then
            if inspConsumed >= 1 then
              return some {
                ctx := ctxInsp
                steps := steps.push (none, .optional .you (some cost0) inspI .noop maxTimes)
                idx := idx + 1 + inspConsumed
              }
        if let some (onYesRaw, bYes, ctx1) := parseSingleClause qp ctxForYes1 followStr then
          let onYes := match mayBoundX? with | some xv => substInstrX xv onYesRaw | none => onYesRaw
          let (cost, ctxBase) :=
            match vSac? with
            | some v =>
              if instrMentionsVar v onYes then ({ cost0 with bindVar? := some v }, ctx1)
              else (cost0, { ctx1 with lastActionVar? := ctx.lastActionVar?, lastActionWasExile := ctx.lastActionWasExile })
            | none => (cost0, ctx1)
          let mut onYesFinal := onYes
          let mut ctxNext := ctxBase
          let mut bindOuter := bYes
          if h2 : idx + 2 < sents.size then
            let s2 := cleanClause sents[idx + 2]
            let s2Low := lower s2
            if let some elseStr := dropPrefixCI? s2 "otherwise, " then
              if let some (eInstr, _, ctx2) := parseSingleClause qp ctxBase elseStr then
                match onYes with
                | .ifCond ic it .noop =>
                  onYesFinal := .ifCond ic it eInstr; ctxNext := ctx2; extraConsumed := 1
                | _ =>
                  onNo := eInstr; ctxNext := ctx2; extraConsumed := 1
            else if let some elseStr := dropPrefixCI? s2 "if you don't, " then
              if let some (eInstr, _, ctx2) := parseSingleClause qp ctxBase elseStr then
                onNo := eInstr; ctxNext := ctx2; extraConsumed := 1
            else if (match onYes with | .permanent (.setTapped _ true _) => true | _ => false) &&
                (s2Low.contains "don't untap" || s2Low.contains "doesn't untap") then
              if let some (fInstr, _, ctx2) := parseSingleClause qp ctxBase s2 then
                onYesFinal := flattenInstrSeq #[onYes, fInstr]; ctxNext := ctx2; extraConsumed := 1
            else if s2Low == "you may choose new targets for the copy" || s2Low == "you may choose new targets for the copies" then
              match onYes with
              | .stack (.copyStackObject obj cnt _ copier? ch1 nonLeg em ft aa gk fT rad addT) =>
                onYesFinal := .stack (.copyStackObject obj cnt true copier? ch1 nonLeg em ft aa gk fT rad addT)
                extraConsumed := 1
              | _ => pure ()
            else if bYes && (match onYes with | .moveZone _ _ .mill _ => true | _ => false) &&
                (s2Low.contains "from among them" || s2Low.contains "from among those cards" || s2Low.contains "from those cards") then
              let (vMill, ctxMill) := ctxBase.allocVar
              if let some (fInstr, _, ctx2) := parseSingleClause qp ctxMill s2 then
                if instrMentionsVar vMill fInstr then
                  onYesFinal := .bind vMill onYes fInstr
                  ctxNext := ctx2
                  bindOuter := false
                  extraConsumed := 1
          let (v?, ctxA) := if bindOuter then let (v, c) := ctxNext.allocVar; (some v, c) else (none, ctxNext)
          return some { ctx := ctxA, steps := steps.push (v?, .optional .you (some cost) onYesFinal onNo maxTimes), idx := idx + 2 + extraConsumed }
    if let some (actInstr, b1, ctx1) := parseSingleClause qp ctx mayBody then
      let (v1?, ctxMid0) := if b1 || refsStepAction then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
      let ctxMid :=
        match v1?, actInstr with
        | some v, .player (.choose _ .color)
        | some v, .player (.choose _ .colorOrColorless) =>
          { ctxMid0 with lastColorVar? := some v }
        | some v, .moveZone .attachedHost .graveyard .sacrifice _
        | some v, .permanent (.attach _ _ true) =>
          { ctxMid0 with lastSubject? := some (.stepObjects v) }
        | some _, .permanent (.transform .this) =>
          { ctxMid0 with lastSubject? := some .this }
        | _, _ => ctxMid0
      if fLow.startsWith "reveal " || fLow.startsWith "look at " || fLow.startsWith "exile cards " then
        let fakeSents : Array String := #[followStr] ++ sents.extract (idx + 2) sents.size
        if let some (inspI, inspConsumed, ctxInsp) := parseInspectLibrarySeq? ctxMid fakeSents 0 then
          if inspConsumed >= 1 then
            let combined :=
              match v1?, actInstr with
              | some v, .moveZone .this .exile .exile _ =>
                .bind v actInstr (.ifCond (.stepSucceeded v) inspI .noop)
              | _, _ => assembleBoundSteps #[(v1?, actInstr), (none, inspI)]
            return some {
              ctx := ctxInsp
              steps := steps.push (none, .optional .you none combined .noop maxTimes)
              idx := idx + 1 + inspConsumed
            }
      if let some (onYes0, bYes, ctx2) := parseSingleClause qp ctxMid followStr then
        let onYes := match ctx1.boundX? with | some xv => substInstrX xv onYes0 | none => onYes0
        let mut combined :=
          match v1?, actInstr with
          | some v, .player (.schemeAction true)
          | some v, .permanent (.transform _) =>
            .bind v actInstr (.ifCond (.stepSucceeded v) onYes .noop)
          | _, _ =>
            assembleBoundSteps #[(v1?, actInstr), (none, onYes)]
        let mut onNoAct : Instruction := .noop
        let mut ctxFinal := ctx2
        let mut extraTokConsumed : Nat := 0
        if h2 : idx + 2 < sents.size then
          let s2 := cleanClause sents[idx + 2]
          let s2Low := lower s2
          if let some elseStr := (dropPrefixCI? s2 "otherwise, ").orElse (fun _ => dropPrefixCI? s2 "if you don't, ") then
            if let some (eInstr, _, ctx3) := parseSingleClause qp ctx2 elseStr then
              onNoAct := eInstr
              ctxFinal := ctx3
              extraTokConsumed := 1
          else if bYes && (match onYes with | .create (.tokens ..) => true | _ => false) &&
              (s2Low.contains "the exiled card" || s2Low.contains "that exiled card") then
            let (vTok, ctxTok0) := ctx2.allocVar
            let s2Norm :=
              match actInstr with
              | .moveZone (.target _) .exile .exile _ =>
                s2.replace "the exiled card's" "target's" |>.replace "The exiled card's" "Target's"
                  |>.replace "that exiled card's" "target's" |>.replace "That exiled card's" "Target's"
              | _ => s2
            let ctxTok := { ctxTok0 with lastSubject? := some (.stepObjects vTok), lastActionVar? := v1? }
            if let some (s2Instr, _, ctx3) := parseSingleClause qp ctxTok s2Norm then
              combined := assembleBoundSteps #[(v1?, actInstr), (some vTok, onYes), (none, s2Instr)]
              ctxFinal := ctx3
              extraTokConsumed := 1
        return some { ctx := ctxFinal, steps := steps.push (none, .optional .you none combined onNoAct maxTimes), idx := idx + 2 + extraTokConsumed }
  else if let some reflStr := nxtSl.dropPrefixLow? "when you do, " then
    -- Conditional optional pay + reflexive (`Ezio Auditore da Firenze`: `"you may pay <cost> if <cond>. When you do, <refl>"`)
    if let some (payPre, ifCondStr) := splitFirstUnquotedCI? mayBody0 " if " then
      let (_, _, condCost?) := parseMayUpToCost cardName payPre
      if let some cost0 := condCost? then
        if let some cond := parseInstrCondition? ifCondStr cardName (some ctx) then
          if let some reflEff := recParse reflStr {
            cardName, isTrigger := true, isSelfTrigger := opts.isSelfTrigger,
            initLastPlayer? := ctx.lastPlayer?, initLastSubject? := ctx.lastSubject?,
            initTriggerPlayerRole? := ctx.triggerPlayerRole?,
            initNextVarIdx := ctx.nextVarIdx
          } then
            return some {
              st with
              steps := steps.push (none, .ifCond cond (.optional .you (some cost0) (mkReflexiveWhenYouDo reflEff) .noop maxTimes) .noop)
              idx := idx + 2
            }
    let reflFull :=
      if h2 : idx + 2 < sents.size then
        let s2Clean := cleanClause sents[idx + 2]
        let s2Low := lower s2Clean
        if s2Low.startsWith "if excess damage " || s2Low.startsWith "if the excess damage " ||
            s2Low.startsWith "that creature " || s2Low.startsWith "that permanent " ||
            s2Low.startsWith "it becomes " || s2Low.startsWith "it gains " || s2Low.startsWith "it gets " ||
            s2Low.startsWith "that card " || s2Low.startsWith "if that creature " ||
            s2Low.startsWith "if that spell would be put into a graveyard" ||
            s2Low.startsWith "if a spell cast this way would be put into a graveyard" ||
            s2Low.startsWith "if that permanent " || s2Low.startsWith "if it would leave the battlefield" ||
            s2Low.startsWith "return it to the battlefield" || s2Low.startsWith "return it onto the battlefield" ||
            s2Low.startsWith "return them to the battlefield" || s2Low.startsWith "return them onto the battlefield" ||
            s2Low.startsWith "return that card to the battlefield" || s2Low.startsWith "return that card onto the battlefield" ||
            s2Low.startsWith "return those cards to the battlefield" || s2Low.startsWith "return those cards onto the battlefield" ||
            s2Low.startsWith "sacrifice it at the beginning of the next end step" ||
            s2Low.startsWith "sacrifice them at the beginning of the next end step" ||
            s2Low.startsWith "sacrifice that token at the beginning of the next end step" ||
            s2Low.startsWith "sacrifice those tokens at the beginning of the next end step" then
          reflStr ++ ". " ++ s2Clean
        else reflStr
      else reflStr
    let extraR := if reflFull != reflStr then 1 else 0
    if let some cost0 := parsedCost? then
      let costProducesObj := cost0.items.any fun
        | .sacrifice .. | .exile .. | .discard .. | .behold .. => true
        | _ => false
      let reflLow := lower reflFull
      let costNeedsBindVar := costProducesObj &&
        (reflLow.contains "sacrificed this way" || reflLow.contains "exiled this way" ||
         reflLow.contains "discarded this way" || reflLow.contains "changed zones this way" ||
         reflLow.contains "those cards" ||
         reflLow.contains "those objects" || reflLow.contains "those creatures" ||
         reflLow.contains "the total power" || reflLow.contains "their total power")
      let (vCost?, ctxForRefl) :=
        if costNeedsBindVar then
          let (v, c) := ctx.allocVar
          (some v, c)
        else (none, ctx)
      if let some reflEff := recParse reflFull {
        cardName, isTrigger := true, isSelfTrigger := opts.isSelfTrigger && !costProducesObj,
        initLastActionVar? := vCost?,
        initTriggerPlayerRole? := ctx.triggerPlayerRole?,
        initLastPlayer? := ctx.lastPlayer?,
        initNextVarIdx := ctxForRefl.nextVarIdx
      } then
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
              let boundCost := match vCost? with
                | some vc => if instrMentionsVar vc reflEff.body then { cost0 with bindVar? := some vc } else cost0
                | none => cost0
              (boundCost, mkReflexiveWhenYouDo reflEff)
          | _ =>
            let boundCost := match vCost? with
              | some vc => if instrMentionsVar vc reflEff.body then { cost0 with bindVar? := some vc } else cost0
              | none => cost0
            (boundCost, mkReflexiveWhenYouDo reflEff)
        return some { st with steps := steps.push (none, .optional .you (some cost) reflInstr .noop maxTimes), idx := idx + 2 + extraR }
    if let some (actInstr, b1, ctx1) := parseSingleClause qp ctx mayBody then
      let (v1?, ctx2) := if b1 then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
      if let some reflEff := recParse reflFull {
        cardName, isTrigger := true, isSelfTrigger := opts.isSelfTrigger,
        initLastSubject? := ctx2.lastSubject?, initNextVarIdx := ctx2.nextVarIdx
      } then
        let combined :=
          match v1?, actInstr with
          | some v, .permanent (.transform _) =>
            .bind v actInstr (mkReflexiveWhenYouDo reflEff)
          | _, _ =>
            assembleBoundSteps #[(v1?, actInstr), (none, mkReflexiveWhenYouDo reflEff)]
        return some { ctx := ctx2, steps := steps.push (none, .optional .you none combined .noop maxTimes), idx := idx + 2 + extraR }
  else if !(lower mayBody).contains " if " then
    if let some elseStr := (nxtSl.dropPrefixLow? "if you don't, ").orElse (fun _ => nxtSl.dropPrefixLow? "otherwise, ") then
      if let some (actInstr, _, ctx1) := parseSingleClause qp ctx mayBody then
        if let some (elseInstr, eb, ctx2) := parseSingleClause qp ctx1 elseStr then
          let (v?, ctxA) := if eb then let (v, c) := ctx2.allocVar; (some v, c) else (none, ctx2)
          return some { ctx := ctxA, steps := steps.push (v?, .optional .you none actInstr elseInstr maxTimes), idx := idx + 2 }
      if let some cost0 := parsedCost? then
        if let some (elseInstr, eb, ctx2) := parseSingleClause qp ctx elseStr then
          let (v?, ctxA) := if eb then let (v, c) := ctx2.allocVar; (some v, c) else (none, ctx2)
          return some { ctx := ctxA, steps := steps.push (v?, .optional .you (some cost0) .noop elseInstr maxTimes), idx := idx + 2 }
  return none

@[noinline] private def tryParseOtherMayPair? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (sents : Array String) (nxtSl : LowerSlice) (st : EffectLoopState) (whoStr mayAct0 : String) :
    Option EffectLoopState := Id.run do
  let idx := st.idx
  let ctx := st.ctx
  let steps := st.steps
  let cardName := opts.cardName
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
        let ml := lower mayAct
        let costNorm := replaceCardNameOutsideQuotes ((dropPrefixCI? mayAct "pay ").getD mayAct) cardName "this permanent"
        let parsedPayCost? : Option CostSpec :=
          if ml.startsWith "pay " then parseCostSpec mayAct |>.orElse (fun _ => parseCostSpec costNorm)
          else none
        if let some payCost := parsedPayCost? then
          if let some (onYes, _, ctx2) := parseSingleClause qp { ctx1 with lastPlayer? := some who } afterIfDo then
            let mut onNo : Instruction := .noop
            let mut extra := 0
            let mut ctxNext := ctx2
            if h2 : idx + 2 < sents.size then
              let s2 := cleanClause sents[idx + 2]
              let s2Sl := LowerSlice.of s2
              let eStr? : Option String :=
                (s2Sl.dropPrefixLow? "otherwise, ").orElse fun _ =>
                (s2Sl.dropPrefixLow? "if they don't, ").orElse fun _ =>
                s2Sl.dropPrefixLow? "if that player doesn't, "
              if let some eStr := eStr? then
                if let some (eI, _, ctx3) := parseSingleClause qp ctx2 eStr then
                  onNo := eI; ctxNext := ctx3; extra := 1
            return some { ctx := ctxNext, steps := steps.push (none, .optional who (some payCost) onYes onNo), idx := idx + 2 + extra }
        if let some (actInstr0, b1, ctx2) := parseSingleClause qp { ctx1 with lastPlayer? := some who } mayAct then
          let actInstr := match actInstr0 with
            | .player (.drawCards .you n) => .player (.drawCards who n)
            | other => other
          let (v1?, ctxMid) := if b1 then let (v, c) := ctx2.allocVar; (some v, c) else (none, ctx2)
          if let some (onYes, _, ctx3) := parseSingleClause qp ctxMid afterIfDo then
            let mut onNo : Instruction := .noop
            let mut extra := 0
            let mut ctxNext := ctx3
            if h2 : idx + 2 < sents.size then
              let s2 := cleanClause sents[idx + 2]
              let s2Sl := LowerSlice.of s2
              let eStr? : Option String :=
                (s2Sl.dropPrefixLow? "otherwise, ").orElse fun _ =>
                (s2Sl.dropPrefixLow? "if they don't, ").orElse fun _ =>
                (s2Sl.dropPrefixLow? "if that player doesn't, ").orElse fun _ =>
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
          if let some cost := (parseCostSpec mayAct).orElse (fun _ => parseCostSpec costNorm) then
            if let some (onNo, _, ctx2) := parseSingleClause qp { ctx1 with lastPlayer? := some who } afterIfDont then
              let instr :=
                if ml.startsWith "pay " then Instruction.unlessPays who cost onNo
                else Instruction.optional who (some cost) .noop onNo
              return some { ctx := ctx2, steps := steps.push (none, instr), idx := idx + 2 }
        if let some (actInstr, _, ctx2) := parseSingleClause qp { ctx1 with lastPlayer? := some who } mayAct then
          if let some (onNo, _, ctx3) := parseSingleClause qp ctx2 afterIfDont then
            return some { ctx := ctx3, steps := steps.push (none, .optional who none actInstr onNo), idx := idx + 2 }
  return none

def tryParseOptionalPair? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let idx := st.idx
  let some nxtRaw := sents[idx + 1]? | return none
  let sentNoThenMay := (sl.dropPrefixLow? "then ").getD sent
  let smSl := LowerSlice.of sentNoThenMay
  let nxtSl := LowerSlice.of (cleanClause nxtRaw)
  if let some mayBody0 := smSl.dropPrefixLow? "you may " then
    if let some res := tryParseYouMayPair? qp opts recParse sents nxtSl st mayBody0 then
      return some res
  if let some (preStr, mayBody0) := smSl.splitFirstLow? ", then you may " then
    if let some (preI, bPre, ctxPre) := parseSingleClause qp st.ctx preStr then
      let (vPre?, ctxAfterPre) :=
        if bPre then let (v, c) := ctxPre.allocVar; (some v, c) else (none, ctxPre)
      let stPre : EffectLoopState := { st with ctx := ctxAfterPre, steps := st.steps.push (vPre?, preI) }
      if let some res := tryParseYouMayPair? qp opts recParse sents nxtSl stPre mayBody0 then
        return some res
  if let some (whoStr, mayAct0) := smSl.splitFirstLow? " may " then
    if lower whoStr != "you" then
      if let some res := tryParseOtherMayPair? qp opts sents nxtSl st whoStr mayAct0 then
        return some res
  return none

/-- Multi-sentence conditional & search/inspect-inside-conditional pairs (Sections 2h, 2i, 2j). -/
def tryParseConditionalPair? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let cardName := opts.cardName

  -- 2h. `"[Then ]If <cond>, <then>. Otherwise, <else>."` AND `"<then> if <cond>.[ Otherwise, <else>.]"`
  if let some ifRest := (sl.dropPrefixLow? "then if ").orElse (fun _ => sl.dropPrefixLow? "if ") then
    if h1 : idx + 1 < sents.size then
      let nxt := cleanClause sents[idx + 1]
      if let some elseStr := dropPrefixCI? nxt "otherwise, " then
        if let some (condStr, thenStr) := splitFirstUnquotedCI? ifRest ", " then
          if let some cond := parseInstrCondition? condStr cardName (some ctx) then
            if h2 : idx + 2 < sents.size then
              let s2Clean := cleanClause sents[idx + 2]
              if (lower s2Clean).startsWith "otherwise, " && (lower thenStr).startsWith "you may " then
                let ifElseStr := (dropPrefixCI? s2Clean "otherwise, ").getD ""
                let mayAct := (dropPrefixCI? thenStr "you may ").getD thenStr
                match parseSingleClause qp ctx mayAct,
                      parseSingleClause qp ctx elseStr,
                      parseSingleClause qp ctx ifElseStr with
                | some (aI, _, _), some (bI, _, _), some (cI, _, ctx3) =>
                  return some { ctx := ctx3, steps := steps.push (none, .ifCond cond (.optional .you none aI bI) cI), idx := idx + 3 }
                | _, _, _ => pure ()
            if let some (tInstr, _, ctx1) := parseSingleClause qp ctx thenStr then
              if h2 : idx + 2 < sents.size then
                let s2Clean := cleanClause sents[idx + 2]
                let s2Low := lower s2Clean
                if s2Low.startsWith "when you do, " || s2Low.startsWith "if you do, " then
                  if let some effE := recParse (elseStr ++ ". " ++ s2Clean) {
                    cardName, isTrigger := opts.isTrigger, isSelfTrigger := opts.isSelfTrigger,
                    initLastSubject? := ctx1.lastSubject?, initLastPlayer? := ctx1.lastPlayer?,
                    initNextVarIdx := ctx1.nextVarIdx
                  } then
                    if effE.targets.slots.isEmpty then
                      return some { ctx := ctx1, steps := steps.push (none, .ifCond cond tInstr effE.body), idx := idx + 3 }
              if let some (eInstr0, _, ctx2) := parseSingleClause qp ctx1 elseStr then
                let eInstr :=
                  match tInstr, eInstr0 with
                  | .life (.lose _ v), .life (.lose who .eventAmount) => .life (.lose who v)
                  | _, other => other
                return some { ctx := ctx2, steps := steps.push (none, .ifCond cond tInstr eInstr), idx := idx + 2 }
  let nextIsOtherwise := sents[idx + 1]?.any fun nxt => (lower (cleanClause nxt)).startsWith "otherwise, "
  if !sl.startsWithLow "if " && !sl.startsWithLow "at the beginning of " && !sl.low.contains " on it if it's " &&
      (!sl.low.contains ", then " || nextIsOtherwise) then
    if let some (thenPart, condPart) := sl.splitLastLow? " if " then
      let isCondGrantPlay : Bool :=
        match parseGrantPlayPermClause? ctx sl.orig with
        | some (_, perm, _) => perm.condition?.isSome && !perm.castNow
        | none => false
      if lower condPart != "able" && !isCondGrantPlay then
        if let some (tInstr, bT, ctx1Raw) := parseSingleClause qp ctx thenPart then
          let ctx1 : DiscourseCtx :=
            match tInstr with
            | .optional .you none (.moveZone (.linkedExile .this) ..) .noop _ =>
              { ctx1Raw with lastSubject? := some (.linkedExile .this) }
            | .moveZone (.linkedExile .this) .. =>
              { ctx1Raw with lastSubject? := some (.linkedExile .this) }
            | _ => ctx1Raw
          if let some cond := parseInstrCondition? condPart cardName (some ctx1) then
            let mut eInstr : Instruction := .noop
            let mut ctxOut := ctx1
            let mut consumed := 1
            if h1 : idx + 1 < sents.size then
              let nxtClean := cleanClause sents[idx + 1]
              let elseStr? : Option String :=
                (dropPrefixCI? nxtClean "otherwise, ").orElse fun _ =>
                (dropPrefixCI? nxtClean "if it doesn't, ").orElse fun _ =>
                (dropPrefixCI? nxtClean "if you don't put it onto the battlefield, ").orElse fun _ =>
                (if (match tInstr with | .optional .you none _ .noop _ => true | _ => false) then
                   dropPrefixCI? nxtClean "if you don't, "
                 else none).orElse fun _ =>
                  match cond with
                  | .exists (.filter _ (.controlledBy .you)) =>
                    (dropPrefixCI? nxtClean "if you don't control it, ").orElse fun _ =>
                      dropPrefixCI? nxtClean "if you don't control that creature, "
                  | _ => none
              if let some elseStr := elseStr? then
                let retAndIts? : Option (Instruction × DiscourseCtx) :=
                  match (splitFirstUnquotedCI? elseStr " and it's ").orElse
                      (fun _ => splitFirstUnquotedCI? elseStr " and it is ") with
                  | some (retPart, animPart) =>
                    match parseSingleClause qp ctx1 retPart with
                    | some (retI@(.moveZone _ (.battlefield _) _ _), _, ctxRet) =>
                      let (vRet, ctxBind) := ctxRet.allocVar
                      let animCtx := { ctxBind with lastSubject? := some (.stepObjects vRet) }
                      match parseSingleClause qp animCtx ("it is " ++ animPart) with
                      | some (.installEffect (.applyContinuous dur o cm), _, ctxAnim) =>
                        let patchKeepCorr : ContinuousModification → ContinuousModification := fun m =>
                          let items := match m with | .all ms => ms | x => #[x]
                          let patched := items.map fun
                            | .modifyTypes tm =>
                              .modifyTypes { tm with mode := if tm.mode == .set then .setKeepCorrelatedNoncreature else tm.mode }
                            | other => other
                          match patched.toList with | [x] => x | _ => .all patched
                        some (.bind vRet retI (.installEffect (.applyContinuous dur o (patchKeepCorr cm))), ctxAnim)
                      | _ => none
                    | _ => none
                  | none => none
                match retAndIts? with
                | some (ei, ctx2) =>
                  eInstr := ei; ctxOut := ctx2; consumed := 2
                | none =>
                  let multiElse? : Option (Instruction × DiscourseCtx × Nat) :=
                    if h2 : idx + 2 < sents.size then
                      let s2Clean := cleanClause sents[idx + 2]
                      let s2Low := lower s2Clean
                      if s2Low.startsWith "when you do, " || s2Low.startsWith "if you do, " then
                        match recParse (elseStr ++ ". " ++ s2Clean) {
                          cardName, isTrigger := opts.isTrigger, isSelfTrigger := opts.isSelfTrigger,
                          initLastSubject? := ctx1.lastSubject?, initLastPlayer? := ctx1.lastPlayer?,
                          initNextVarIdx := ctx1.nextVarIdx
                        } with
                        | some effE =>
                          if effE.targets.slots.isEmpty then some (effE.body, ctx1, 3) else none
                        | none => none
                      else none
                    else none
                  match multiElse? with
                  | some (ei, ctx2, cons) =>
                    eInstr := ei; ctxOut := ctx2; consumed := cons
                  | none =>
                    if let some (ei0, _, ctx2) := parseSingleClause qp ctx1 elseStr then
                      let ei :=
                        match tInstr, ei0 with
                        | .life (.lose _ v), .life (.lose who .eventAmount) => .life (.lose who v)
                        | _, other => other
                      eInstr := ei; ctxOut := ctx2; consumed := 2
            let (v?, ctxA) := if bT then let (v, c) := ctxOut.allocVar; (some v, c) else (none, ctxOut)
            let ifInstr : Instruction :=
              match tInstr with
              | .optional .you none inner .noop m =>
                if eInstr != .noop &&
                    (sents[idx + 1]?.any fun s =>
                      let sl1 := lower (cleanClause s)
                      sl1.startsWith "if you don't put it onto the battlefield, " || sl1.startsWith "if you don't, ") then
                  .ifCond cond (.optional .you none inner eInstr m) eInstr
                else .ifCond cond tInstr eInstr
              | _ => .ifCond cond tInstr eInstr
            return some { ctx := ctxA, steps := steps.push (v?, ifInstr), idx := idx + consumed }

  -- 2i. `"If you do, search ..."` spanning multiple sentences
  if let some followStr := sl.dropPrefixLow? "if you do, " then
    if (lower followStr).startsWith "search " then
      let fakeSents : Array String := #[followStr] ++ sents.extract (idx + 1) sents.size
      if let some (searchI, consumed, ctx1) := parseSearchLibrarySeq? ctx fakeSents 0 then
        let cond := Condition.stepSucceeded (ctx.lastActionVar?.getD ⟨0⟩)
        return some { ctx := ctx1, steps := steps.push (none, .ifCond cond searchI .noop), idx := idx + consumed }

  -- 2j. `"[Then ]If <cond>, <InspectLibrarySeq>[. Otherwise, <InspectLibrarySeq>]"` spanning multiple sentences
  let sentNoThen := (sl.dropPrefixLow? "then ").getD sent
  if let some ifRest := dropPrefixCI? sentNoThen "if " then
    if let some (condStr, afterIf) := splitFirstUnquotedCI? ifRest ", " then
      let aLow := lower afterIf
      if aLow.startsWith "reveal " || aLow.startsWith "look at " || aLow.startsWith "exile cards " then
        if let some cond := parseInstrCondition? condStr cardName (some ctx) then
          let fakeSents : Array String := #[afterIf] ++ sents.extract (idx + 1) sents.size
          if let some (inspI, consumed, ctx1) := parseInspectLibrarySeq? ctx fakeSents 0 then
            if hElse : idx + consumed < sents.size then
              let elseRaw := cleanClause sents[idx + consumed]
              if let some elseAfter := dropPrefixCI? elseRaw "otherwise, " then
                let eLow := lower elseAfter
                if eLow.startsWith "reveal " || eLow.startsWith "look at " || eLow.startsWith "exile cards " then
                  let fakeElse : Array String := #[elseAfter] ++ sents.extract (idx + consumed + 1) sents.size
                  if let some (elseInspI, consumed2, ctx2) := parseInspectLibrarySeq? ctx1 fakeElse 0 then
                    return some { ctx := ctx2, steps := steps.push (none, .ifCond cond inspI elseInspI), idx := idx + consumed + consumed2 }
            return some { ctx := ctx1, steps := steps.push (none, .ifCond cond inspI .noop), idx := idx + consumed }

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
    | .bind v (.seq #[a, b@(.stack (.copyStackObject ..))]) c =>
      .seq #[a, .bind v b c]
    | _ => body0
  match body0' with
  | .seq #[.installEffect (.applyContinuous dur1 aff1 m1), .installEffect (.applyContinuous dur2 aff2 m2)] =>
    let isCtrlMod : ContinuousModification → Bool
      | .gainControl _ | .exchangeControl _ => true
      | _ => false
    let flattenMods : ContinuousModification → Array ContinuousModification
      | .all xs => xs
      | other => #[other]
    if dur1 == dur2 && aff1 == aff2 && !isCtrlMod m1 && !isCtrlMod m2 then
      .installEffect (.applyContinuous dur1 aff1 (.all (flattenMods m1 ++ flattenMods m2)))
    else body0'
  | _ => body0'

end Mtg.Engine.Parser
