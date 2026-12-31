import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.TokenEmblemGrammar
import Mtg.Engine.Card.Parser.RefObjCore
import Mtg.Engine.Card.Parser.RefObjValue

/-!
# Stage-4b Atomic Instruction Grammar — Permanents, Tokens & Counters (`AtomicInstr/PermanentCounter`)

Lead-verb and subject-verb handlers for permanent/token/counter instructions:
- Lead verbs: `create`, `put` (counters), `distribute`, `remove`, `move` (counters),
  `double` (counters), `assimilate`, `tap`, `untap`, `attach`, `transform`,
  `turn` (face up), `goad`, `harness`.
- Subject-verb forms: `<obj> explores`, `<obj> connives`, `<obj> phases out`,
  `<obj> becomes prepared/unprepared/your ring-bearer`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

@[noinline] private def resolvePutCountersCount (ctx1 : DiscourseCtx) (baseCnt : ValueExpr)
    (divEvery? : Option (Nat × ValueExpr)) (eachMult? : Option String) :
    ValueExpr × DiscourseCtx :=
  match divEvery?, eachMult? with
  | some (d, numV), _ =>
    let q := ValueExpr.binary .divFloor numV (.const (Int.ofNat d))
    (if baseCnt == .const 1 then q else .binary .mul baseCnt q, ctx1)
  | none, none => (baseCnt, ctx1)
  | none, some eachStr =>
    let eLow := lower eachStr
    let (mult, cMult) : ValueExpr × DiscourseCtx :=
      if eLow == "card you've discarded this turn" || eLow == "card you discarded this turn" then
        (ValueExpr.playerMetric .cardsDiscardedThisTurn .you, ctx1)
      else if eLow == "card in your hand" || eLow == "cards in your hand" then
        (ValueExpr.playerMetric .handSize .you, ctx1)
      else if eLow == "spell you've cast this turn other than the first" ||
          eLow == "spell you cast this turn other than the first" ||
          eLow == "spells you've cast this turn other than the first" then
        (.binary .max (.const 0) (.binary .sub (.playerMetric .spellsCastThisTurn .you) (.const 1)), ctx1)
      else if eLow.endsWith " that entered the battlefield under your control this turn" ||
          eLow.endsWith " that entered under your control this turn" ||
          eLow.endsWith " that left the battlefield under your control this turn" ||
          eLow.endsWith " that left under your control this turn" ||
          eLow.endsWith " that left the battlefield this turn" then
        let v0 := (parseValueWithCtx ctx1 ("the number of " ++ eachStr)).getD (.const 1)
        let v :=
          if ctx1.isTrigger && !ctx1.isSelfTrigger then
            ({ onObjectPred := fun | .otherThan .this => .otherThan .triggerSubject | p => p } : ExprTransform).mapValueExpr v0
          else v0
        (v, ctx1)
      else
        match splitFirstUnquotedCI? eachStr " counter on " with
        | some (kPart, srcPart) =>
          match CounterKind.ofPrefix ((splitWordsRaw kPart).toList.map lower), parseObjWithCtx ctx1 srcPart with
          | some (ek, _), some (srcObj, cS) => (ValueExpr.counterCount (some ek) srcObj, cS)
          | _, _ => (.const 1, ctx1)
        | none =>
          match parseObjWithCtx ctx1 eachStr with
          | some (eachObj0, cE) =>
            let eachObj :=
              if ctx1.isTrigger && !ctx1.isSelfTrigger then
                ({ onObjectPred := fun
                    | .combatRole (.blockingObject .this) => .combatRole (.blockingObject .triggerSubject)
                    | p => p } : ExprTransform).mapObjectExpr eachObj0
              else eachObj0
            (ValueExpr.aggregate .count .one eachObj, cE)
          | none =>
            if let some np := parseNounPhrase eachStr then
              let pred :=
                if ctx1.isTrigger && !ctx1.isSelfTrigger then
                  ({ onObjectPred := fun
                      | .combatRole (.blockingObject .this) => .combatRole (.blockingObject .triggerSubject)
                      | p => p } : ExprTransform).mapObjectPred np.filter.pred
                else np.filter.pred
              (ValueExpr.aggregate .count .one (.inZones np.filter.zones pred), ctx1)
            else
              let v := (parseValueWithCtx ctx1 ("for each " ++ eachStr)).orElse
                (fun _ => (parseValueWithCtx ctx1 ("the number of " ++ eachStr)).orElse
                  (fun _ => parseValueWithCtx ctx1 eachStr)) |>.getD (.const 1)
              (v, ctx1)
    (if baseCnt == .const 1 then mult else .binary .mul baseCnt mult, cMult)

@[noinline] private def parsePutCounterSpecWithCtx? (ctx : DiscourseCtx) (ctrPart0 : String) :
    Option (CounterKind × ValueExpr) :=
  let ctrPart :=
    (dropPrefixCI? ctrPart0 "an additional ").map ("a " ++ ·)
    |>.orElse (fun _ => (dropPrefixCI? ctrPart0 "additional ").map ("a " ++ ·))
    |>.getD (ctrPart0.replace " additional " " ")
  let rebindTurnCount (k : CounterKind) (v0 : ValueExpr) : CounterKind × ValueExpr :=
    let v :=
      if ctx.isTrigger && !ctx.isSelfTrigger then
        match v0 with
        | .countTurnEvents .. =>
          ({ onObjectPred := fun | .otherThan .this => .otherThan .triggerSubject | p => p } : ExprTransform).mapValueExpr v0
        | _ => v0
      else v0
    (k, v)
  ((parseCounterSpec? ctrPart).map fun (k, v) => rebindTurnCount k v).orElse fun _ => Id.run do
    let cNoWord := ((dropSuffixCI? ctrPart " counters").orElse fun _ => dropSuffixCI? ctrPart " counter") |>.getD ""
    if cNoWord.isEmpty then return none
    let cws := splitWordsRaw cNoWord
    if cws.size < 2 then return none
    for kLen in #[1, 2] do
      if cws.size > kLen then
        let kWords := (cws.extract (cws.size - kLen) cws.size).toList.map lower
        if let some (k, consumed) := CounterKind.ofPrefix kWords then
          if consumed == kLen then
            let cntStr := String.intercalate " " (cws.extract 0 (cws.size - kLen)).toList
            let cntLow := lower (cleanClause cntStr)
            if cntLow == "that number of" && ctx.isTrigger && !ctx.isSelfTrigger then
              return some (k, .counterCount none .triggerSubject)
            if let some v0 := parseValueWithCtx ctx cntStr then
              let v :=
                if ctx.isTrigger && !ctx.isSelfTrigger then
                  match v0 with
                  | .countTurnEvents .. =>
                    ({ onObjectPred := fun | .otherThan .this => .otherThan .triggerSubject | p => p } : ExprTransform).mapValueExpr v0
                  | _ => v0
                else v0
              return some (k, v)
    return none

@[noinline] private def parsePutCountersSpecial? (ctx : DiscourseCtx) (ctrPart0 onRest0 : String) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let ctr0Low := lower ctrPart0
  if ctr0Low == "each keyword counter" then
    if let some (dstStr, kwSrcTail) := splitFirstUnquotedCI? onRest0 " for each keyword " then
      let srcStr := (dropSuffixCI? kwSrcTail " has").getD kwSrcTail
      match parseObjWithCtx ctx dstStr, parseObjWithCtx ctx srcStr with
      | some (dstObj, _), some (srcObj, c2) =>
        return some (.permanent (.modifyCounters (.copyMissingKeywords srcObj) dstObj), false, c2)
      | _, _ => pure ()
  if ctr0Low == "the same number and kind of counters" || ctr0Low == "the same number and kinds of counters" then
    if let some (dstObj, ctx1) := parseObjWithCtx ctx onRest0 then
      return some (.permanent (.modifyCounters (.putEventCounters false) dstObj), true, ctx1)
  if ctr0Low == "one of each of those kinds of counters" then
    if let some (dstObj, ctx1) := parseObjWithCtx ctx onRest0 then
      return some (.permanent (.modifyCounters (.putEventCounters true) dstObj), true, ctx1)
  if ctr0Low == "its counters" || ctr0Low == "those counters" ||
      ctr0Low == "this creature's counters" || ctr0Low == "this permanent's counters" then
    if let some (dstObj, ctx1) := parseObjWithCtx ctx onRest0 then
      let srcObj :=
        if ctr0Low == "this creature's counters" || ctr0Low == "this permanent's counters" then ObjectExpr.this
        else if (ctr0Low == "those counters" || ctr0Low == "its counters") && ctx.isTrigger && !ctx.isSelfTrigger then ObjectExpr.triggerSubject
        else ctx.lastSubject?.getD .this
      return some (.permanent (.modifyCounters (.copyFromLki srcObj) dstObj), false, ctx1)
  if let some kindTail := dropPrefixCI? ctrPart0 "its " then
    if let some kindCore := (dropSuffixCI? kindTail " counters").orElse (fun _ => dropSuffixCI? kindTail " counter") then
      let kWords := (splitWordsRaw kindCore).toList.map lower
      if let some (k, consumed) := CounterKind.ofPrefix kWords then
        if consumed == kWords.length then
          if let some (dstObj, ctx1) := parseObjWithCtx ctx onRest0 then
            let srcObj := if ctx.isTrigger then ObjectExpr.this else ctx.lastSubject?.getD .this
            return some (.permanent (.modifyCounters (.put k (.counterCount (some k) srcObj)) dstObj), true, ctx1)
  return none

@[noinline] private def parsePutCountersCompound? (hooks : AtomicInstrHooks) (ctx : DiscourseCtx)
    (ctrPart0 onRest0 onRest : String) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  -- `Forge of Heroes`: `"put <c1> on <obj> if it's <p1> and <c2> on it if it's <p2>"`
  if let some (lhsCond, rhsCond) := splitFirstUnquotedCI? onRest0 " and " then
    if let some (objStr, p1Str) := splitFirstUnquotedCI? lhsCond " if it's " then
      if let some (c2Str, p2Str) := splitFirstUnquotedCI? rhsCond " on it if it's " then
        match parsePutCounterSpecWithCtx? ctx ctrPart0, parseObjWithCtx ctx objStr,
              parseNounPhrase p1Str, parsePutCounterSpecWithCtx? ctx c2Str, parseNounPhrase p2Str with
        | some (k1, v1), some (obj, ctx1), some np1, some (k2, v2), some np2 =>
          return some (.seq #[
            .ifCond (.exists (.filter obj np1.filter.pred)) (.permanent (.modifyCounters (.put k1 v1) obj)) .noop,
            .ifCond (.exists (.filter obj np2.filter.pred)) (.permanent (.modifyCounters (.put k2 v2) obj)) .noop
          ], true, ctx1)
        | _, _, _, _, _ => pure ()
  -- Joven and Chandler: `"put a number of <k> counters equal to <val> on <obj>"`
  if let some (ctrHead, vStr) := splitFirstUnquotedCI? ctrPart0 " equal to " then
    if let some kindPart := dropPrefixCI? ctrHead "a number of " then
      let kCore := ((dropSuffixCI? kindPart " counters").orElse fun _ => dropSuffixCI? kindPart " counter") |>.getD kindPart
      if let some (kind, _) := CounterKind.ofPrefix ((splitWordsRaw kCore).toList.map lower) then
        if let some (obj, ctx1) := parseObjWithCtx ctx onRest0 then
          if let some amt := (parseValueWithCtx ctx vStr).orElse (fun _ => parseValueWithCtx ctx1 vStr) then
            return some (.permanent (.modifyCounters (.put kind amt) obj), true, { ctx1 with lastCounterKind? := some kind })
  let (ctrPart, eqVal?) :=
    match splitFirstUnquotedCI? onRest " equal to " with
    | some (o1, vStr) => (ctrPart0, some (o1, vStr))
    | none => (ctrPart0, none)
  if let some (o1, vStr) := eqVal? then
    let kindPart := (dropPrefixCI? ctrPart "a number of ").getD ctrPart
    let kCore := ((dropSuffixCI? kindPart " counters").orElse fun _ => dropSuffixCI? kindPart " counter") |>.getD kindPart
    if let some (kind, _) := CounterKind.ofPrefix ((splitWordsRaw kCore).toList.map lower) then
      if let some (obj, ctx1) := parseObjWithCtx ctx o1 then
        let amt? : Option ValueExpr :=
          if lower (cleanClause vStr) == "the difference" then
            ctx1.lastCmpDiff?.map fun (a, b) => .binary .sub a b
          else parseValueWithCtx ctx1 vStr
        if let some amt := amt? then
          return some (.permanent (.modifyCounters (.put kind amt) obj), true, { ctx1 with lastCounterKind? := some kind })
  -- Multi-clause counter placement (`"put a -1/-1 counter on target creature, two -1/-1 counters on another target creature, and three -1/-1 counters on a third target creature"`, `Incremental Blight`)
  if (lower onRest0).contains ", " && ((lower onRest0).contains " counter on " || (lower onRest0).contains " counters on ") then
    let fullPut := "put " ++ ctrPart0 ++ " on " ++ onRest0
    let rawParts := splitTopLevelList (dropPrefixCI? fullPut "put " |>.getD fullPut)
    if rawParts.size >= 2 && rawParts.all (fun p => (lower p).contains " counter on " || (lower p).contains " counters on ") then
      let mut curCtx := ctx
      let mut acc : Array Instruction := #[]
      let mut allOk := true
      for part in rawParts do
        match hooks.parseAtomic curCtx ("put " ++ part) with
        | some (pi, _, nextCtx) =>
          acc := acc.push pi
          curCtx := nextCtx
        | none => allOk := false; break
      if allOk && !acc.isEmpty then
        return some (flattenInstrSeq acc, true, curCtx)
  if let some (o1Part, secondPart) := splitFirstUnquotedCI? onRest0 " and " then
    let secLow := lower secondPart
    if secLow.contains " counter on " || secLow.contains " counters on " then
      match hooks.parseAtomic ctx ("put " ++ ctrPart0 ++ " on " ++ o1Part) with
      | some (i1, _, c1) =>
        match hooks.parseAtomic c1 ("put " ++ secondPart) with
        | some (i2, _, c2) => return some (flattenInstrSeq #[i1, i2], true, c2)
        | none => pure ()
      | none => pure ()
  -- Multiple counters on the same target (`"put a +1/+1 counter and an indestructible counter on ..."`,
  -- `"put a flying counter, a first strike counter, and a lifelink counter on that creature"`)
  let ctrItems := splitTopLevelList ctrPart
  if ctrItems.size >= 2 then
    let parsedCtrs := ctrItems.filterMap parseCounterSpec?
    if parsedCtrs.size == ctrItems.size then
      let onTarget := (dropPrefixCI? onRest "each of ").getD onRest
      if let some (obj, ctx1) := parseObjWithCtx ctx onTarget then
        let lastSubj' :=
          match obj with
          | .this | .target _ | .attachedHost => some obj
          | _ => ctx1.lastSubject?
        let putSteps := parsedCtrs.map fun (k, v) =>
          Instruction.permanent (.modifyCounters (.put k v) obj)
        return some (.seq putSteps, true, { ctx1 with lastSubject? := lastSubj' })
  return none

/-- Counter-placement portion of `"put ..."` (runs before `parsePutZoneMove?`). -/
def parsePutCounters? (hooks : AtomicInstrHooks) (ctx : DiscourseCtx) (_norm : String) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let some rest := sl.dropPrefixLow? "put " | return none
  let rSl := LowerSlice.of rest
  let counterOnSplit? : Option (String × String) :=
    if rSl.startsWithLow "the number of " then rSl.splitLastLow? " on "
    else rSl.splitFirstLow? " on "
  let some (ctrPart0, onRest0) := counterOnSplit? | return none
  -- `"put <ctr> on <obj> or remove one from it"` (`Sigurd, Jarl of Ravensthorpe`)
  if let some (objBeforeOr, remTail) := splitFirstUnquotedCI? onRest0 " or remove " then
    let remLow := lower (cleanClause remTail)
    if remLow == "one from it" || remLow == "a counter from it" || remLow == "one of those counters from it" then
      if let some (kind, baseCnt) := parsePutCounterSpecWithCtx? ctx ctrPart0 then
        if let some (obj, ctx1) := parseObjWithCtx ctx objBeforeOr then
          let modes : Array Effect := #[
            { body := .permanent (.modifyCounters (.put kind baseCnt) obj) },
            { body := .permanent (.modifyCounters (.remove (some kind) (.exact (.const 1))) obj) }
          ]
          return some (.chooseModes { chooseAtResolution := true, modes }, false, ctx1)
  if let some res := parsePutCountersSpecial? ctx ctrPart0 onRest0 then
    return some res
  -- `"for every <N> cards in your graveyard"` (`Recursive Recruitment`)
  let (onRest1, divEvery?) : String × Option (Nat × ValueExpr) :=
    match splitFirstUnquotedCI? onRest0 " for every " with
    | some (a, b) =>
      let bws := splitWordsRaw b
      if hbws : bws.size >= 2 then
        match parseNatWord? bws[0] with
        | some d =>
          let rem := String.intercalate " " (bws.extract 1 bws.size).toList
          let numV :=
            if lower rem == "cards in your graveyard" then .playerMetric .graveyardSize .you
            else (parseNounPhrase rem).map (fun np => .aggregate .count .one (.inZones np.filter.zones np.filter.pred)) |>.getD (.const 0)
          (a, some (d, numV))
        | none => (onRest0, none)
      else (onRest0, none)
    | none => (onRest0, none)
  let (onRest, eachMult?) :=
    match splitFirstUnquotedCI? onRest1 " for each " with
    | some (a, b) =>
      let aLow := lower a
      if aLow.endsWith "each of" || aLow.isEmpty then (onRest1, none)
      else (a, some b)
    | none => (onRest1, none)
  if let some res := parsePutCountersCompound? hooks ctx ctrPart0 onRest0 onRest then
    return some res
  -- `"put [your choice of ]a counter from among <k1>, <k2>, ..., and <kn> on <obj>"` (`Aragorn, Company Leader`)
  let ctrChoiceStr := (dropPrefixCI? ctrPart0 "your choice of ").getD ctrPart0
  if let some listStr := dropPrefixCI? ctrChoiceStr "a counter from among " then
    let normList := listStr.replace ", and " ", " |>.replace " and " ", " |>.replace ", or " ", " |>.replace " or " ", "
    let items := (normList.splitOn ",").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    if items.length >= 2 then
      let kinds := items.filterMap fun it =>
        let ws := (splitWordsRaw it).toList.map lower
        match CounterKind.ofPrefix ws with
        | some (k, consumed) => if consumed == ws.length then some k else none
        | none => none
      if kinds.length == items.length then
        let onTarget0 := (dropPrefixCI? onRest "each of ").getD onRest
        if let some (obj, ctx1) := parseObjWithCtx ctx onTarget0 then
          let lastSubj' :=
            match obj with
            | .this | .target _ | .attachedHost => some obj
            | _ => ctx1.lastSubject?
          return some (.permanent (.modifyCounters (.putChoiceOf kinds.toArray) obj), true, { ctx1 with lastSubject? := lastSubj' })
  -- `"put [your choice of ]a <k1>, <k2>, or <k3> counter on <obj>"` (`Reluctant Role Model`, `Assaultron Dominator`, `T-45 Power Armor`)
  if let some afterArt := (dropPrefixCI? ctrChoiceStr "an ").orElse (fun _ => dropPrefixCI? ctrChoiceStr "a ") then
    if let some ctrListStr := dropSuffixCI? afterArt " counter" then
      if (lower ctrListStr).contains " or " then
        let normList := ctrListStr.replace ", or " ", " |>.replace " or " ", "
        let items := (normList.splitOn ",").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
        if items.length >= 2 then
          let kinds := items.filterMap fun it =>
            let ws := (splitWordsRaw it).toList.map lower
            match CounterKind.ofPrefix ws with
            | some (k, consumed) => if consumed == ws.length then some k else none
            | none => none
          if kinds.length == items.length then
            let onTarget0 := (dropPrefixCI? onRest "each of ").getD onRest
            if let some (obj, ctx1) := parseObjWithCtx ctx onTarget0 then
              let lastSubj' :=
                match obj with
                | .this | .target _ | .attachedHost => some obj
                | _ => ctx1.lastSubject?
              return some (.permanent (.modifyCounters (.putChoiceOf kinds.toArray) obj), true, { ctx1 with lastSubject? := lastSubj' })
  -- `"put your choice of <ctr1> or <ctr2> on <obj>"` (`Inspirit, Flagship Vessel`)
  if let some choiceRest := dropPrefixCI? ctrPart0 "your choice of " then
    if let some (c1Str, c2Str) := splitFirstUnquotedCI? choiceRest " or " then
      match parsePutCounterSpecWithCtx? ctx c1Str, parsePutCounterSpecWithCtx? ctx c2Str with
      | some (k1, v1), some (k2, v2) =>
        let onTarget0 := (dropPrefixCI? onRest "each of ").getD onRest
        if let some (obj, ctx1) := parseObjWithCtx ctx onTarget0 then
          let lastSubj' :=
            match obj with
            | .this | .target _ | .attachedHost => some obj
            | _ => ctx1.lastSubject?
          let modes : Array Effect := #[
            { body := .permanent (.modifyCounters (.put k1 v1) obj) },
            { body := .permanent (.modifyCounters (.put k2 v2) obj) }
          ]
          return some (.chooseModes { chooseAtResolution := true, modes }, false, { ctx1 with lastSubject? := lastSubj' })
      | _, _ => pure ()
  let (ctrPart1, isUpToCtr) :=
    match dropPrefixCI? ctrPart0 "up to " with
    | some r => (r, true)
    | none => (ctrPart0, false)
  if let some (kind, baseCnt) := parsePutCounterSpecWithCtx? ctx ctrPart1 then
    let onTarget0 := (dropPrefixCI? onRest "each of ").getD onRest
    let (explicitCh?, onTarget) : Option MoveChoiceSpec × String :=
      match splitFirstUnquotedCI? onTarget0 " among " with
      | some (chS, poolS) =>
        let cntR := (parseExprCountRange? (chS ++ " card")).map Prod.fst |>.getD (.exact (.const 1))
        (some { chooser := .controller, count := cntR }, poolS)
      | none =>
        match (dropPrefixCI? onTarget0 "one of ").orElse (fun _ => dropPrefixCI? onTarget0 "either of ") with
        | some poolS => (some { chooser := .controller, count := .exact (.const 1) }, poolS)
        | none =>
          if !(lower onTarget0).contains "target " && (lower onTarget0).startsWith "up to " then
            match parseExprCountRange? onTarget0 with
            | some (cntR, restObj) => (some { chooser := .controller, count := cntR }, restObj)
            | none => (none, onTarget0)
          else (none, onTarget0)
    let resolvedTarget? : Option (ObjectExpr × DiscourseCtx) :=
      (parseObjWithCtx ctx onTarget).orElse fun _ =>
        match splitFirstUnquotedCI? onTarget " and " with
        | some (t1, t2) =>
          if (lower t1).contains "target " && (lower t2).contains "target " then
            match parseObjWithCtx ctx t1 with
            | some (o1, c1) =>
              match parseObjWithCtx c1 t2 with
              | some (o2, c2) => some (.union #[o1, o2], c2)
              | none => none
            | none => none
          else none
        | none => none
    if let some (obj, ctx1) := resolvedTarget? then
      let (finalCnt, ctxOut) := resolvePutCountersCount ctx1 baseCnt divEvery? eachMult?
      let otLow := lower onTarget
      let ch? : Option MoveChoiceSpec :=
        explicitCh?.orElse fun _ =>
          if !otLow.contains "target " && (otLow.startsWith "a " || otLow.startsWith "an ") &&
              (match obj with | .inZones _ _ => true | _ => false) then
            some { chooser := .controller, count := .exact (.const 1) }
          else none
      let lastSubj' :=
        if ch?.isSome then
          match obj with | .target _ => some obj | _ => none
        else match obj with
        | .this | .target _ | .attachedHost | .inZones _ _ => some obj
        | _ => ctxOut.lastSubject?
      return some (.permanent (.modifyCounters (.put kind finalCnt isUpToCtr) obj ch?), true, { ctxOut with lastCounterKind? := some kind, lastSubject? := lastSubj' })
  if let some srcRaw := dropPrefixCI? ctrPart0 "counters matching " then
    let srcStr := (dropSuffixCI? srcRaw "'s counters").getD srcRaw
    match parseObjWithCtx ctx srcStr, parseObjWithCtx ctx onRest with
    | some (srcObj, _), some (dstObj, c2) =>
      return some (.permanent (.modifyCounters (.copyFromLki srcObj) dstObj), false, c2)
    | _, _ => pure ()
  return none

/-- Counter-movement portion of `"move ..."` (runs before `parseMoveZone?`). -/
def parseMoveCounters? (ctx : DiscourseCtx) (_norm : String) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let some rest := sl.dropPrefixLow? "move " | return none
  if let some (whatPart, ontoPart0) := splitFirstUnquotedCI? rest " onto " then
    if let some (ctrPart, fromPart) := splitFirstUnquotedCI? whatPart " from " then
      if let some (srcObj, c1) := parseObjWithCtx ctx fromPart then
        let (ontoPart1, sameCtrl) :=
          match (dropSuffixCI? ontoPart0 " with the same controller").orElse
              (fun _ => dropSuffixCI? ontoPart0 " controlled by the same player") with
          | some b => (b, true)
          | none => (ontoPart0, false)
        let dstRes? : Option (ObjectExpr × DiscourseCtx) :=
          match srcObj, (dropPrefixCI? ontoPart1 "another ").orElse (fun _ => dropPrefixCI? ontoPart1 "a second ") with
          | .target i0, some tgtPart =>
            if (lower tgtPart).contains "target " then
              (parseTargetSlot tgtPart).map fun slot =>
                let (i1, c2a) := c1.pushTargetSlot slot
                let c2b := { c2a with crossConstraints := c2a.crossConstraints.push { slots := #[i0, i1], relation := .distinct } }
                let c2c := if sameCtrl then { c2b with crossConstraints := c2b.crossConstraints.push { slots := #[i0, i1], relation := .group .sameController } } else c2b
                (.target i1, c2c)
            else parseObjWithCtx c1 ontoPart1
          | _, _ => parseObjWithCtx c1 ontoPart1
        if let some (dstObj, c2) := dstRes? then
          let cl := lower ctrPart
          if cl.startsWith "a counter of each kind not on " then
            return some (.permanent (.modifyCounters (.moveOneOfEachMissingKind srcObj) dstObj), true, c2)
          else if cl.startsWith "one or more " then
            let rem := (dropPrefixCI? ctrPart "one or more ").getD "" |>.trimAscii.copy
            let kCore :=
              if lower rem == "counters" || lower rem == "counter" then ""
              else ((dropSuffixCI? rem " counters").orElse fun _ => dropSuffixCI? rem " counter") |>.getD rem |>.trimAscii.copy
            if kCore.isEmpty then
              return some (.permanent (.modifyCounters (.moveAnyNumber srcObj none true) dstObj), true, c2)
            else if let some (k, _) := CounterKind.ofPrefix ((splitWordsRaw kCore).toList.map lower) then
              return some (.permanent (.modifyCounters (.moveAnyNumber srcObj (some k) true) dstObj), true, c2)
          else if cl.startsWith "any number of " then
            let rem := (dropPrefixCI? ctrPart "any number of ").getD "" |>.trimAscii.copy
            let kCore :=
              if lower rem == "counters" || lower rem == "counter" then ""
              else ((dropSuffixCI? rem " counters").orElse fun _ => dropSuffixCI? rem " counter") |>.getD rem |>.trimAscii.copy
            if kCore.isEmpty then
              return some (.permanent (.modifyCounters (.moveAnyNumber srcObj none) dstObj), true, c2)
            else if let some (k, _) := CounterKind.ofPrefix ((splitWordsRaw kCore).toList.map lower) then
              return some (.permanent (.modifyCounters (.moveAnyNumber srcObj (some k)) dstObj), true, c2)
          else if cl.startsWith "all " then
            let rem := (dropPrefixCI? ctrPart "all ").getD ""
            let kCore := ((dropSuffixCI? rem " counters").orElse fun _ => dropSuffixCI? rem " counter") |>.getD rem
            let kind? := if kCore.isEmpty then none else (CounterKind.ofPrefix ((splitWordsRaw kCore).toList.map lower)).map Prod.fst
            return some (.permanent (.modifyCounters (.moveAll srcObj kind?) dstObj), true, c2)
          else if cl == "a counter" || cl == "one counter" then
            return some (.permanent (.modifyCounters (.moveAnyOne srcObj) dstObj), true, c2)
          else if let some (k, v) := parseCounterSpec? ctrPart then
            if v == .const 1 then
              return some (.permanent (.modifyCounters (.moveOne srcObj k) dstObj), true, c2)
            else
              return some (.permanent (.modifyCounters (.moveCount srcObj k v) dstObj), true, c2)
  return none

@[noinline] private def applyCreateTokenEachMult (eachMult? : Option String) (baseCnt : ValueExpr)
    (c : DiscourseCtx) : ValueExpr :=
  match eachMult? with
  | none => baseCnt
  | some eachStr =>
    let eLow := lower eachStr
    let mult :=
      if eLow.contains "of that type" then
        let v := c.lastActionVar?.getD ⟨0⟩
        ValueExpr.aggregate .count .one (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .hasSubtype (.fromStep v)]))
      else if eLow == "dilemma you've faced this turn" || eLow == "dilemma you faced this turn" then
        ValueExpr.playerMetric .dilemmasFacedThisTurn .you
      else if eLow == "opponent you have" || eLow == "opponents you have" then
        ValueExpr.playerMetric .opponentsCount .you
      else if eLow == "creature dealt damage this way" || eLow == "creatures dealt damage this way" ||
          eLow == "permanent dealt damage this way" || eLow == "permanents dealt damage this way" then
        match c.lastActionVar? with
        | some v => ValueExpr.aggregate .count .one (.stepObjects v)
        | none => .eventAmount
      else if eLow == "opponent dealt damage" || eLow == "opponent dealt damage this way" then
        ValueExpr.playerMetric .one (.triggerPlayer .damagedPlayer)
      else if let some amongStr := dropPrefixCI? eachStr "card type among " then
        match parseObjWithCtx c amongStr with
        | some (obj, _) => ValueExpr.cardTypeCount obj
        | none => .const 1
      else if let some amongStr := dropPrefixCI? eachStr "color among " then
        match parseObjWithCtx c amongStr with
        | some (obj, _) => ValueExpr.colorCountAmong obj
        | none => .const 1
      else if eLow.endsWith " this way" then
        match parseStepWayCountValue? c eachStr with
        | some v => v
        | none =>
          match parseObjWithCtx c eachStr with
          | some (obj@(.filter ..), _) => ValueExpr.aggregate .count .one obj
          | _ =>
            let m := if isCardZoneCountPhrase eachStr then StepMetric.movedCardsCount else .movedCount
            match c.lastActionVar? with | some v => .stepMetric m v | none => .eventAmount
      else if let some (kPart, srcPart) := splitFirstUnquotedCI? eachStr " counter on " then
        match CounterKind.ofPrefix ((splitWordsRaw kPart).toList.map lower), parseObjWithCtx c srcPart with
        | some (ek, _), some (srcObj, _) => ValueExpr.counterCount (some ek) srcObj
        | _, _ => (parseValueWithCtx c ("the number of " ++ eachStr)).orElse (fun _ => parseValueWithCtx c eachStr) |>.getD (.const 1)
      else if let some np := parseNounPhrase eachStr then
        let pred0 :=
          match c.lastColorVar? with
          | some v =>
            ({ onObjectPred := fun
                | .hasColor .chosenOnSource => .hasColor (.fromStep v)
                | p => p } : ExprTransform).mapObjectPred np.filter.pred
          | none => np.filter.pred
        let (zones, pred) :=
          match c.lastPlayer? with
          | some lp =>
            let z := match np.filter.zones.owner with
              | .matching { relation := .anyPlayer, pred := .thatPlayer } =>
                { np.filter.zones with owner := .ofPlayer lp }
              | _ => np.filter.zones
            let p := ({ onObjectPred := fun
                | .controlledBy { relation := .anyPlayer, pred := .thatPlayer } => .controlledBy (.ofExpr lp)
                | .ownedBy { relation := .anyPlayer, pred := .thatPlayer } => .ownedBy (.ofExpr lp)
                | p => p } : ExprTransform).mapObjectPred pred0
            (z, p)
          | none => (np.filter.zones, pred0)
        ValueExpr.aggregate .count .one (.inZones zones pred)
      else (parseValueWithCtx c ("for each " ++ eachStr)).orElse (fun _ => (parseValueWithCtx c ("the number of " ++ eachStr)).orElse (fun _ => parseValueWithCtx c eachStr)) |>.getD (.const 1)
    if baseCnt == .const 1 then mult else .binary .mul baseCnt mult

@[noinline] private def parseCreateLead? (qp : QuotedAbilityParsers) (hooks : AtomicInstrHooks)
    (ctx : DiscourseCtx) (norm : String) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some copyObjStr := sl.dropPrefixLow? "create a copy of " then
    if let some (obj, ctx1) := parseObjWithCtx ctx copyObjStr then
      return some (.stack (.copyStackObject obj (.const 1) false), true, ctx1)
  if let some numRest := sl.dropPrefixLow? "create a number of " then
    if let some (tokPart0, eqValPartRaw) := splitLastUnquotedCI? numRest " equal to " then
      let (tokPart, eqValPart0) : String × String :=
        match dropSuffixCI? eqValPartRaw " until end of turn" with
        | some beforeEot =>
          match splitLastUnquotedCI? beforeEot " with " with
          | some (valHead, kwPart) =>
            if (parseKeywordList? kwPart).isSome then
              (tokPart0 ++ " with " ++ kwPart ++ " until end of turn", valHead)
            else (tokPart0, eqValPartRaw)
          | none => (tokPart0, eqValPartRaw)
        | none => (tokPart0, eqValPartRaw)
      let eqLow := lower eqValPart0
      let (eqValPart, ctxVal, pushedTarget?) : String × DiscourseCtx × Option Nat :=
        if eqLow.contains "target player" then
          let (idx, c1) := ctx.pushTargetSlot { domain := .player .any }
          (eqValPart0.replace "target player" "that player", { c1 with lastPlayer? := some (.target idx) }, some idx)
        else if eqLow.contains "target opponent" then
          let (idx, c1) := ctx.pushTargetSlot { domain := .player .opponent }
          (eqValPart0.replace "target opponent" "that player", { c1 with lastPlayer? := some (.target idx) }, some idx)
        else (eqValPart0, ctx, none)
      if let some cnt0 := parseValueWithCtx ctxVal eqValPart then
        let cnt1 :=
          match pushedTarget? with
          | some idx =>
            ({ onObjectPred := fun
                | .controlledBy { relation := .anyPlayer, pred := .thatPlayer } => .controlledBy (.ofExpr (.target idx))
                | .ownedBy { relation := .anyPlayer, pred := .thatPlayer } => .ownedBy (.ofExpr (.target idx))
                | p => p } : ExprTransform).mapValueExpr cnt0
          | none => cnt0
        let cnt :=
          match ctxVal.lastColorVar? with
          | some v =>
            if (eqLow.contains "of the chosen color" || eqLow.contains "of that color") &&
                !eqLow.contains "those objects" then
              ({ onObjectPred := fun
                  | .hasColor .chosenOnSource => .hasColor (.fromStep v)
                  | p => p } : ExprTransform).mapValueExpr cnt1
            else cnt1
          | none => cnt1
        if let some (spec, mods, ctx1) := parseTokenDesc? qp ctxVal tokPart parseObjWithCtx then
          return some (.create (.tokens .you cnt spec mods), true, ctx1)
  if let some (lhsC, rhsC) := sl.splitFirstLow? " or create " then
    match hooks.parseAtomic ctx lhsC, hooks.parseAtomic ctx ("create " ++ rhsC) with
    | some (i1, _, c1), some (i2, _, _) =>
      return some (.chooseModes {
        minModes := .const 1
        maxModes := .const 1
        modes := #[{ targets := c1.toTargetSpec, body := i1 }, { targets := .none, body := i2 }]
        chooseAtResolution := true
      }, true, ctx)
    | _, _ => pure ()
  if let some (lhsC, rhsC) := (sl.splitFirstLow? " token or a ").orElse (fun _ => sl.splitFirstLow? " token or an ") then
    let rhsTok := (if norm.contains " token or an " then "create an " else "create a ") ++ rhsC
    match hooks.parseAtomic ctx (lhsC ++ " token"), hooks.parseAtomic ctx rhsTok with
    | some (i1, _, c1), some (i2, _, _) =>
      return some (.chooseModes {
        minModes := .const 1
        maxModes := .const 1
        modes := #[{ targets := c1.toTargetSpec, body := i1 }, { targets := .none, body := i2 }]
        chooseAtResolution := true
      }, true, ctx)
    | _, _ => pure ()
  if let some rest0 := sl.dropPrefixLow? "create " then
    let (rest, eachMult?) :=
      match splitLastUnquotedCI? rest0 " for each " with
      | some (a, b) => (a, some b)
      | none => (rest0, none)
    let applyMult := applyCreateTokenEachMult eachMult?
    -- `"create half <val> <token>, rounded up/down"` (`The Goose Mother`)
    if let some halfRest := dropPrefixCI? rest "half " then
      let roundOpt? : Option (Bool × String) :=
        ((dropSuffixCI? halfRest ", rounded up").orElse fun _ => dropSuffixCI? halfRest " rounded up").map (true, ·)
        |>.orElse fun _ =>
        ((dropSuffixCI? halfRest ", rounded down").orElse fun _ => dropSuffixCI? halfRest " rounded down").map (false, ·)
      if let some (roundUp, inner) := roundOpt? then
        let iws := splitWordsRaw inner
        if hiws : iws.size >= 2 then
          if let some v := parseValueWithCtx ctx iws[0] then
            let descStr := String.intercalate " " (iws.extract 1 iws.size).toList
            if let some (spec, mods, ctx1) := parseTokenDesc? qp ctx descStr parseObjWithCtx then
              let halfV : ValueExpr := .binary (if roundUp then .divCeil else .divFloor) v (.const 2)
              return some (.create (.tokens .you (applyMult halfV ctx1) spec mods), true, ctx1)
    if let some choiceRest := dropPrefixCI? rest "your choice of " then
      let rawItems : Array String :=
        if choiceRest.contains ',' then
          (splitTopLevelList choiceRest).map fun it =>
            let itC := it.trimAscii.copy
            ((dropPrefixCI? itC "or ").getD itC).trimAscii.copy
        else match splitFirstUnquotedCI? choiceRest " or " with
          | some (a, b) => #[a.trimAscii.copy, b.trimAscii.copy]
          | none => #[]
      if rawItems.size ≥ 2 then
        let mut modes : Array Effect := #[]
        let mut ctxCur := ctx
        let mut allOk := true
        for item in rawItems do
          let itemCore := ((dropPrefixCI? item "an ").orElse fun _ => dropPrefixCI? item "a ") |>.getD item
          if let some (sp, md, cNext) := parseTokenDesc? qp ctxCur itemCore parseObjWithCtx then
            modes := modes.push { body := .create (.tokens .you (applyMult (.const 1) cNext) sp md) }
            ctxCur := cNext
          else
            allOk := false
        if allOk && modes.size ≥ 2 then
          return some (.chooseModes { modes, chooseAtResolution := true }, true, ctxCur)
    if let some (spec, mods, ctx1) := parseTokenDesc? qp ctx rest parseObjWithCtx then
      return some (.create (.tokens .you (applyMult (.const 1) ctx1) spec mods), true, ctx1)
    -- Multi-token simultaneous creation (`Triplicate Titan`, `Wurmcoil Larva`: `"create <tok1>, <tok2>, and <tok3>"` or `"create <tok1> and a <tok2>"`)
    let tokItems? : Option (Array String) :=
      if eachMult?.isSome then none
      else if rest.contains ',' then
        let xs := splitTopLevelList rest
        if xs.size ≥ 2 then some xs else none
      else if let some (a, b) := splitFirstUnquotedCI? rest " and a " then
        some #[a, "a " ++ b]
      else if let some (a, b) := splitFirstUnquotedCI? rest " and an " then
        some #[a, "an " ++ b]
      else if let some (a, b) := splitFirstUnquotedCI? rest " and " then
        if (lower a).contains "token" && (lower b).contains "token" then some #[a, b] else none
      else none
    if let some tokItems := tokItems? then
      if tokItems.size ≥ 2 then
        let mut counts : Array ValueExpr := #[]
        let mut specs : Array TokenSpec := #[]
        let mut ctxCur := ctx
        let mut sharedMods : Option EnterMods := none
        let mut allOk := true
        for item in tokItems do
          let itemClean := item.trimAscii.copy
          if let some (sp, md, cNext) := parseTokenDesc? qp ctxCur itemClean parseObjWithCtx then
            match sharedMods with
            | none => sharedMods := some md
            | some sm => if sm != md then allOk := false
            counts := counts.push (.const 1)
            specs := specs.push sp
            ctxCur := cNext
          else
            let iws := splitWordsRaw itemClean
            if hiws : iws.size ≥ 2 then
              if let some cnt := parseCountVal? iws[0] then
                let dStr := String.intercalate " " (iws.extract 1 iws.size).toList
                if let some (sp, md, cNext) := parseTokenDesc? qp ctxCur dStr parseObjWithCtx then
                  match sharedMods with
                  | none => sharedMods := some md
                  | some sm => if sm != md then allOk := false
                  counts := counts.push cnt
                  specs := specs.push sp
                  ctxCur := cNext
                else allOk := false
              else allOk := false
            else allOk := false
        if allOk && specs.size ≥ 2 then
          return some (.create (.multiTokens .you counts specs (sharedMods.getD {})), true, ctxCur)
    let rws := splitWordsRaw rest
    if hrws : rws.size >= 2 then
      if let some cnt := parseCountVal? rws[0] then
        let descStr := String.intercalate " " (rws.extract 1 rws.size).toList
        if let some (spec, mods, ctx1) := parseTokenDesc? qp ctx descStr parseObjWithCtx then
          return some (.create (.tokens .you (applyMult cnt ctx1) spec mods), true, ctx1)
      for off in [0 : rws.size - 2] do
        let splitIdx := rws.size - 1 - off
        let cntStr := String.intercalate " " (rws.extract 0 splitIdx).toList
        let cntLow := lower cntStr
        if cntStr.contains '/' || (cntLow.contains "this way" && !cntLow.endsWith "this way") then
          continue
        let descStr := String.intercalate " " (rws.extract splitIdx rws.size).toList
        if let some cnt := parseValueWithCtx ctx cntStr then
          if let some (spec, mods, ctx1) := parseTokenDesc? qp ctx descStr parseObjWithCtx then
            return some (.create (.tokens .you (applyMult cnt ctx1) spec mods), true, ctx1)
  return none

@[noinline] private def parseRemoveLead? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if sl.low == "remove those counters" ||
      ((sl.low == "remove them" || sl.low == "remove them all") && ctx.lastCounterKind?.isSome) then
    let host := ctx.lastSubject?.getD .this
    return some (.permanent (.modifyCounters (.remove ctx.lastCounterKind? .anyNumber true) host), false, { ctx with lastSubject? := some host })
  let some rest := sl.dropPrefixLow? "remove " | return none
  -- Nivea / Illusionist's Gambit: `"remove <obj> from combat"`
  if let some objStr := dropSuffixCI? rest " from combat" then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.permanent (.removeFromCombat obj), true, { ctx1 with lastSubject? := some obj })
  -- CR 701.69a: `"remove all damage [already dealt to | marked on | from | on] <obj>"`
  -- or `"remove <amt> damage [already dealt to | marked on | from | on] <obj>"`
  for pfx in #["all damage already dealt to ", "all damage marked on ", "all damage from ", "all damage on "] do
    if let some objStr := dropPrefixCI? rest pfx then
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.permanent (.healDamage obj none false), true, { ctx1 with lastSubject? := some obj })
  for sep in #[" damage already dealt to ", " damage marked on ", " damage from ", " damage on "] do
    if let some (amtStr, objStr) := splitFirstUnquotedCI? rest sep then
      if let some amt := parseValueWithCtx ctx amtStr then
        if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
          return some (.permanent (.healDamage obj (some amt) false), true, { ctx1 with lastSubject? := some obj })
  if let some (ctrPart, fromPart0) := splitFirstUnquotedCI? rest " from " then
    if let some poolStr := dropPrefixCI? fromPart0 "among " then
      if let some (poolObj, ctx1) := parseObjWithCtx ctx poolStr then
        let ctrLow := lower ctrPart
        if ctrLow == "any number of counters" then
          return some (.permanent (.modifyCounters (.removeAnyAmong none none) poolObj), true, { ctx1 with lastSubject? := some poolObj })
        if let some anyRest := dropPrefixCI? ctrPart "any number of " then
          let kCore := ((dropSuffixCI? anyRest " counters").orElse fun _ => dropSuffixCI? anyRest " counter") |>.getD anyRest
          if let some (k, _) := CounterKind.ofPrefix ((splitWordsRaw kCore).toList.map lower) then
            return some (.permanent (.modifyCounters (.removeAnyAmong (some k) none) poolObj), true, { ctx1 with lastSubject? := some poolObj })
        if let some (k, v) := parseCounterSpec? ctrPart then
          return some (.permanent (.modifyCounters (.removeAnyAmong (some k) (some v) true) poolObj), true, { ctx1 with lastSubject? := some poolObj })
        if let some (cntR, kindRest) := parseExprCountRange? ctrPart then
          let kCore := ((dropSuffixCI? kindRest " counter(s)").orElse fun _ =>
            (dropSuffixCI? kindRest " counters").orElse fun _ => dropSuffixCI? kindRest " counter") |>.getD kindRest
          let kind? :=
            if kCore.isEmpty then none
            else (CounterKind.ofPrefix ((splitWordsRaw kCore).toList.map lower)).map Prod.fst
          if kCore.isEmpty || kind?.isSome then
            match cntR with
            | .upTo maxV =>
              return some (.permanent (.modifyCounters (.removeAnyAmong kind? (some maxV) false) poolObj), true, { ctx1 with lastSubject? := some poolObj })
            | .exact v =>
              return some (.permanent (.modifyCounters (.removeAnyAmong kind? (some v) true) poolObj), true, { ctx1 with lastSubject? := some poolObj })
            | _ => pure ()
    let (ch?, fromPart) : Option MoveChoiceSpec × String :=
      match splitFirstUnquotedCI? fromPart0 " among " with
      | some (chS, poolS) =>
        let cntR := (parseExprCountRange? (chS ++ " card")).map Prod.fst |>.getD (.exact (.const 1))
        (some { chooser := .controller, count := cntR }, poolS)
      | none => (none, fromPart0)
    if let some (obj0, ctx1) := parseObjWithCtx ctx fromPart then
      let ctx1 := { ctx1 with lastSubject? := some obj0 }
      let fl := lower fromPart
      let isSingleIndefPool := ch?.isNone && (fl.startsWith "a " || fl.startsWith "an ") && !fl.contains "target "
      let refinePool (kind? : Option CounterKind) : ObjectExpr × Option MoveChoiceSpec :=
        if isSingleIndefPool then
          match obj0 with
          | .inZones zs pred =>
            let ctrPred := ObjectPred.counterCount kind? .ge (.const 1)
            let pred' :=
              match pred with
              | .all ps => if ps.contains ctrPred then pred else .all (ps.push ctrPred)
              | p => if p == ctrPred then p else .all #[p, ctrPred]
            (.inZones zs pred', some { chooser := .controller, count := .exact (.const 1) })
          | _ => (obj0, ch?)
        else (obj0, ch?)
      if lower ctrPart == "all counters" then
        let targetsMayBePlayer : Bool :=
          match obj0 with
          | .target slotIdx =>
            ctx1.slots[slotIdx]?.any fun sl =>
              match sl.domain with
              | .player _ => true
              | .anyOf ds => ds.any (fun | .player _ => true | _ => false)
              | _ => false
          | _ => false
        if targetsMayBePlayer then
          match obj0 with
          | .target slotIdx =>
            return some (.permanent (.removeAllCountersFromTarget slotIdx), true, ctx1)
          | _ => pure ()
        let (obj, ch) := refinePool none
        return some (.permanent (.modifyCounters (.remove none .anyNumber true) obj ch), true, ctx1)
      if let some butRest := dropPrefixCI? ctrPart "all but " then
        if let some (k, .const n) := parseCounterSpec? butRest then
          if n > 0 then
            let (obj, ch) := refinePool (some k)
            return some (.permanent (.modifyCounters (.remove (some k) .anyNumber true n.toNat) obj ch), true, ctx1)
        else
          let ws := splitWordsRaw butRest
          if hws : ws.size >= 2 then
            if let some n := parseNatWord? ws[0] then
              let tailStr := String.intercalate " " (ws.extract 1 ws.size).toList
              let kCore := ((dropSuffixCI? tailStr " counter(s)").orElse fun _ =>
                (dropSuffixCI? tailStr " counters").orElse fun _ => dropSuffixCI? tailStr " counter") |>.getD tailStr
              let kind? :=
                if kCore.isEmpty then none
                else (CounterKind.ofPrefix ((splitWordsRaw kCore).toList.map lower)).map Prod.fst
              if n > 0 && (kCore.isEmpty || kind?.isSome) then
                let (obj, ch) := refinePool kind?
                return some (.permanent (.modifyCounters (.remove kind? .anyNumber true n) obj ch), true, ctx1)
      if let some allRest := dropPrefixCI? ctrPart "all " then
        let kCore := ((dropSuffixCI? allRest " counters").orElse fun _ => dropSuffixCI? allRest " counter") |>.getD allRest
        if let some (k, _) := CounterKind.ofPrefix ((splitWordsRaw kCore).toList.map lower) then
          let (obj, ch) := refinePool (some k)
          return some (.permanent (.modifyCounters (.remove (some k) .anyNumber true) obj ch), true, ctx1)
      if let some (k, v) := parsePutCounterSpecWithCtx? ctx ctrPart then
        let (obj, ch) := refinePool (some k)
        return some (.permanent (.modifyCounters (.remove (some k) (.exact v)) obj ch), true, ctx1)
      if let some (cntR, kindRest) := parseExprCountRange? ctrPart then
        let kCore := ((dropSuffixCI? kindRest " counter(s)").orElse fun _ =>
          (dropSuffixCI? kindRest " counters").orElse fun _ => dropSuffixCI? kindRest " counter") |>.getD kindRest
        let kind? :=
          if kCore.isEmpty then none
          else (CounterKind.ofPrefix ((splitWordsRaw kCore).toList.map lower)).map Prod.fst
        let (obj, ch) := refinePool kind?
        return some (.permanent (.modifyCounters (.remove kind? cntR) obj ch), true, ctx1)
    else if lower ctrPart == "all counters" then
      if let some slot := parseTargetSlot fromPart then
        let (slotIdx, ctx1) := ctx.pushTargetSlot slot
        return some (.permanent (.removeAllCountersFromTarget slotIdx), true, ctx1)
    else if let some slot := parseTargetSlot fromPart then
      let isPlayerOrMixed : Bool :=
        match slot.domain with
        | .player _ => true
        | .anyOf ds => ds.any (fun | .player _ => true | _ => false)
        | _ => false
      if isPlayerOrMixed then
        if let some (k, v) := parseCounterSpec? ctrPart then
          let (slotIdx, ctx1) := ctx.pushTargetSlot slot
          return some (.permanent (.removeCountersFromTarget slotIdx (some k) (.exact v)), true, ctx1)
        if let some (cntR, kindRest) := parseExprCountRange? ctrPart then
          let kCore := ((dropSuffixCI? kindRest " counter(s)").orElse fun _ =>
            (dropSuffixCI? kindRest " counters").orElse fun _ => dropSuffixCI? kindRest " counter") |>.getD kindRest
          let kind? :=
            if kCore.isEmpty then none
            else (CounterKind.ofPrefix ((splitWordsRaw kCore).toList.map lower)).map Prod.fst
          if kCore.isEmpty || kind?.isSome then
            let (slotIdx, ctx1) := ctx.pushTargetSlot slot
            return some (.permanent (.removeCountersFromTarget slotIdx kind? cntR), true, ctx1)
  return none

@[noinline] private def parseTapUntapAttachLead? (ctx : DiscourseCtx) (sl : LowerSlice)
    (lead : String) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  match lead with
  | "tap" =>
    if let some restTU := sl.dropPrefixLow? "tap or untap " then
      if let some (obj, ctx1) := parseObjWithCtx ctx restTU then
        return some (.permanent (.tapOrUntap obj), false, { ctx1 with lastSubject? := some obj })
    if let some rest := sl.dropPrefixLow? "tap " then
      if let some anyRest0 := dropPrefixCI? rest "any number of " then
        let anyRest := (dropPrefixCI? anyRest0 "among ").getD anyRest0
        if let some (obj, ctx1) := parseObjWithCtx ctx anyRest then
          let ch : MoveChoiceSpec := { chooser := .controller, count := .anyNumber }
          return some (.permanent (.setTapped obj true (some ch)), true, ctx1)
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        let ctx2 :=
          match obj with
          | .attachedHost | .target _ | .triggerSubject | .allTargets => { ctx1 with lastSubject? := some obj }
          | .this => if ctx1.lastSubject?.isNone then { ctx1 with lastSubject? := some .this } else ctx1
          | _ => ctx1
        return some (Instruction.tap obj, false, ctx2)
    return none
  | "untap" =>
    if let some rest := sl.dropPrefixLow? "untap " then
      if !(lower rest).contains "target " then
        if let some (chPart, poolPart) := splitFirstUnquotedCI? rest " among " then
          if !(lower chPart).contains ", where " then
            if let some (poolObj, ctx1) := parseObjWithCtx ctx poolPart then
              let cntR := (parseExprCountRange? (chPart ++ " card")).map Prod.fst |>.getD (.upTo (.const 1))
              return some (.permanent (.setTapped poolObj false (some { chooser := .controller, count := cntR })), false, ctx1)
        if let some upRest := dropPrefixCI? rest "up to " then
          if let some (xObjPart, wherePart) := splitFirstUnquotedCI? upRest ", where x is " then
            if let some objStr := dropPrefixCI? xObjPart "x " then
              if let some (poolObj, ctx1) := parseObjWithCtx ctx objStr then
                if let some xVal := parseValueWithCtx ctx1 wherePart then
                  return some (.permanent (.setTapped poolObj false (some { chooser := .controller, count := .upTo xVal })), false, ctx1)
          let uws := splitWordsRaw upRest
          if huws : uws.size >= 2 then
            let cntVal? : Option ValueExpr :=
              if lower uws[0] == "x" then some .chosenX
              else (parseNatWord? uws[0]).map fun n => .const (Int.ofNat n)
            if let some cntVal := cntVal? then
              let objStr := String.intercalate " " (uws.extract 1 uws.size).toList
              if let some (poolObj, ctx1) := parseObjWithCtx ctx objStr then
                return some (.permanent (.setTapped poolObj false (some { chooser := .controller, count := .upTo cntVal })), false, ctx1)
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (Instruction.untap obj, false, { ctx1 with lastSubject? := some obj })
    return none
  | "attach" =>
    if sl.low == "attach target aura attached to a permanent to another permanent with the same controller" ||
        sl.low == "attach target aura attached to permanent to another permanent with the same controller" then
      let (idx, ctx1) := ctx.pushTargetSlot {
        domain := .object .battlefield (.all #[.hasSubtype (.literal .aura), .attachedTo (.inZones .battlefield .anyObject)])
      }
      return some (.permanent (.moveAuraToAnotherSameController (.target idx)), true, ctx1)
    if let some rest := sl.dropPrefixLow? "attach " then
      let attachSplit? : Option (String × String) :=
        match splitFirstUnquotedCI? rest " to up to " with
        | some (a, b) => some (a, "up to " ++ b)
        | none =>
          match splitLastUnquotedCI? rest " to " with
          | some (a, b) =>
            let aLow := lower a
            if aLow.endsWith " up" || aLow == "up" then splitFirstUnquotedCI? rest " to "
            else some (a, b)
          | none => none
      if let some (aRaw0, bRaw0) := attachSplit? then
        let (explicitPool, aRaw) :=
          match dropSuffixCI? aRaw0 " (chosen)" with
          | some x => (true, x)
          | none => (false, aRaw0)
        let (bRaw, atRand) :=
          match dropSuffixCI? bRaw0 " chosen at random" with
          | some x => (x, true)
          | none => (bRaw0, false)
        let prevSlotCount := ctx.slots.size
        if let some (aObj0, ctx1) := parseObjWithCtx ctx aRaw then
          let bCtx := { ctx1 with lastSubject? := ctx.lastSubject?, attachedHostCtx := ctx.attachedHostCtx }
          if lower bRaw == "another one of your opponents" then
            let excl : PlayerExpr := .enchantedPlayer
            return some (.permanent (.attachToPlayer aObj0 (.matching .opponent (.not (.matchesExpr excl))) atRand), true, ctx1)
          if let some (bPlayer, ctx2) := parsePlayerWithCtx bCtx bRaw then
            return some (.permanent (.attachToPlayer aObj0 bPlayer atRand), true, ctx2)
          if let some (bObj, ctx2) := parseObjWithCtx bCtx bRaw then
            let aObj :=
              if aObj0 == .allTargets && ctx2.slots.size > ctx1.slots.size then .target prevSlotCount
              else aObj0
            let isAllA := (lower aRaw).startsWith "all "
            let choosePool := explicitPool || (!isAllA && (match aObj with | .inZones _ _ => true | _ => false))
            return some (.permanent (.attach aObj bObj choosePool), true, ctx2)
    return none
  | "unattach" =>
    if let some rest := sl.dropPrefixLow? "unattach " then
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.permanent (.unattach obj), false, ctx1)
    return none
  | _ => return none

@[noinline] private def parseSimplePermLead? (ctx : DiscourseCtx) (sl : LowerSlice)
    (lead : String) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  match lead with
  | "indicate" =>
    if let some rest := sl.dropPrefixLow? "indicate " then
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.permanent (.indicate obj), false, ctx1)
    return none
  | "distribute" =>
    if let some rest := sl.dropPrefixLow? "distribute " then
      if let some (ctrPart0, amongRaw) := splitFirstUnquotedCI? rest " among " then
        let (ctrPart, isUpTo) : String × Bool :=
          match dropPrefixCI? ctrPart0 "up to " with
          | some pre => (pre, true)
          | none => (ctrPart0, false)
        let (amongPart, whereX?) : String × Option ValueExpr :=
          match splitFirstUnquotedCI? amongRaw ", where x is " with
          | some (a, wRaw) =>
            let wClean := (dropSuffixCI? (cleanClause wRaw) " as you cast this spell").getD (cleanClause wRaw)
            (a, parseValueWithCtx ctx wClean)
          | none => (amongRaw, none)
        if let some (k, amt0) := parseCounterSpec? ctrPart then
          let amt := match whereX? with | some xv => substValueX xv amt0 | none => amt0
          if let some slot := parseTargetSlot amongPart then
            let (idx, ctx1) := ctx.pushTargetSlot { slot with division? := some (.counters k isUpTo, amt) }
            let obj : ObjectExpr := if idx > 0 then .target idx else .allTargets
            return some (.permanent (.modifyCounters (.distribute k amt isUpTo) obj), true, ctx1)
          let (poolRaw, distCh?) : String × Option MoveChoiceSpec :=
            match dropPrefixCI? amongPart "any number of " with
            | some rest => (rest, some { chooser := .player .you, count := .anyNumber })
            | none =>
              match dropPrefixCI? amongPart "one, two, or three " with
              | some rest => (rest, some { chooser := .player .you, count := .between (.const 1) (.const 3) })
              | none =>
                match dropPrefixCI? amongPart "one or two " with
                | some rest => (rest, some { chooser := .player .you, count := .between (.const 1) (.const 2) })
                | none => (amongPart, none)
          if let some (poolObj, ctx1) := parseObjWithCtx ctx poolRaw then
            return some (.permanent (.modifyCounters (.distribute k amt isUpTo) poolObj distCh?), true, ctx1)
    return none
  | "double" =>
    if let some rest := sl.dropPrefixLow? "double the number of " then
      if let some (ctrPart, onPart) := splitFirstUnquotedCI? rest " on " then
        if let some (obj, ctx1) := parseObjWithCtx ctx onPart then
          let kCore := ((dropSuffixCI? ctrPart " counters").orElse fun _ => dropSuffixCI? ctrPart " counter") |>.getD ctrPart
          let kind? := if kCore.isEmpty then none else (CounterKind.ofPrefix ((splitWordsRaw kCore).toList.map lower)).map Prod.fst
          return some (.permanent (.modifyCounters (.double kind?) obj), false, ctx1)
      if let some preHave := (dropSuffixCI? rest " have").orElse (fun _ => dropSuffixCI? rest " has") then
        if let some whoStr := dropPrefixCI? preHave "each kind of counter " then
          if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
            return some (.player (.doubleCounters who none), false, ctx1)
        if let some (ctrPart, whoStr) := (splitFirstUnquotedCI? preHave " counters ").orElse
            (fun _ => splitFirstUnquotedCI? preHave " counter ") then
          if let some (k, _) := CounterKind.ofPrefix ((splitWordsRaw ctrPart).toList.map lower) then
            if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
              return some (.player (.doubleCounters who (some k)), false, ctx1)
    return none
  | "assimilate" =>
    if let some rest0 := sl.dropPrefixLow? "assimilate " then
      let (rest, linkSrc) :=
        match (dropSuffixCI? rest0 " (linked to this permanent)").orElse
            (fun _ => dropSuffixCI? rest0 " linked to this permanent") with
        | some b => (b, true)
        | none => (rest0, false)
      if let some (chPart, poolPart) := splitFirstUnquotedCI? rest " among " then
        if let some (poolObj, ctx1) := parseObjWithCtx ctx poolPart then
          let cntR := (parseExprCountRange? (chPart ++ " card")).map Prod.fst |>.getD (.exact (.const 1))
          let ch : MoveChoiceSpec := { chooser := .controller, count := cntR }
          return some (.permanent (.assimilate poolObj (some ch) linkSrc), true, ctx1)
      let rl := lower rest
      let isIndef := !rl.contains "target " && (rl.startsWith "a " || rl.startsWith "an ")
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        let ch? : Option MoveChoiceSpec :=
          if isIndef then some { chooser := .controller, count := .exact (.const 1) } else none
        return some (.permanent (.assimilate obj ch? linkSrc), true, ctx1)
    return none
  | "transform" | "convert" =>
    if let some rest := (sl.dropPrefixLow? "transform ").orElse (fun _ => sl.dropPrefixLow? "convert ") then
      if let some objStr := dropSuffixCI? rest " at end of combat" then
        if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
          return some (.installEffect (.createDelayedTrigger {
            pattern := .stepBegins .endOfCombat (.player .any)
            duration := .untilEndOfTurn
            oneShot := true
            effect := { targets := .none, body := .permanent (.transform obj) }
          }), false, ctx1)
      if lower (cleanClause rest) == "it" && (ctx.lastSubject? == some .this || (ctx.lastSubject?.isNone && ctx.isSelfTrigger)) then
        return some (.permanent (.transform .this), true, ctx)
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.permanent (.transform obj), true, ctx1)
    return none
  | "turn" =>
    if let some rest := sl.dropPrefixLow? "turn " then
      if let some objStr0 := dropSuffixCI? rest " face up" then
        let (objStr, fromChoice?) : String × Option MoveChoiceSpec :=
          match dropPrefixCI? objStr0 "one from " with
          | some poolStr => (poolStr, some { chooser := .controller, count := .exact (.const 1) })
          | none => (objStr0, none)
        let rl := lower objStr
        let isIndef := fromChoice?.isNone && !rl.contains "target " && (rl.startsWith "a " || rl.startsWith "an ")
        if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
          let ch? : Option MoveChoiceSpec :=
            fromChoice?.orElse fun _ =>
              if isIndef then some { chooser := .controller, count := .exact (.const 1) } else none
          return some (.permanent (.turnFaceUp obj ch?), false, ctx1)
      if let some objStr := dropSuffixCI? rest " face down" then
        if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
          return some (.permanent (.turnFaceDown obj), false, ctx1)
    return none
  | "goad" =>
    if let some rest := sl.dropPrefixLow? "goad " then
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.permanent (.setDesignation obj .goaded true), false, ctx1)
    return none
  | "harness" =>
    if let some rest := sl.dropPrefixLow? "harness " then
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.permanent (.setDesignation obj .harnessed true), false, ctx1)
    return none
  | "suspect" =>
    if let some rest := sl.dropPrefixLow? "suspect " then
      if lower (cleanClause rest) == "one of the other creatures" then
        let (v, ctx1) := ctx.allocVar
        return some (.bind v (.player (.chooseObjects .you .triggerSubject (.exact (.const 1))))
          (.permanent (.setDesignation (.stepObjects v) .suspected true)), true, ctx1)
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.permanent (.setDesignation obj .suspected true), false, ctx1)
    return none
  | "note" =>
    if sl.low == "note the type of mana spent to pay this activation cost" then
      return some (.permanent (.noteActivationManaType .this), false, ctx)
    return none
  | "monstrosity" =>
    if let some amtStr := sl.dropPrefixLow? "monstrosity " then
      if let some amt := parseValueWithCtx ctx amtStr then
        return some (.permanent (.monstrosity .this amt), true, ctx)
    return none
  | "regenerate" =>
    if let some rest := sl.dropPrefixLow? "regenerate " then
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.permanent (.regenerate obj), false, ctx1)
    return none
  | "detain" =>
    if let some rest := sl.dropPrefixLow? "detain " then
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.permanent (.detain obj), false, ctx1)
    return none
  | "exert" =>
    -- CR 701.43a–c: `"exert <objs>"` (one-shot exert by the spell/ability's controller).
    if let some rest := sl.dropPrefixLow? "exert " then
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.permanent (.exert obj none), true, { ctx1 with lastSubject? := some obj })
    return none
  | "heal" =>
    -- CR 701.69a: `"heal all damage [already dealt to | marked on | on | from] <obj>"`
    -- or `"heal <amt> damage [already dealt to | marked on | on | from] <obj>"`
    if let some rest := sl.dropPrefixLow? "heal " then
      for pfx in #["all damage already dealt to ", "all damage marked on ", "all damage on ", "all damage from "] do
        if let some objStr := dropPrefixCI? rest pfx then
          if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
            return some (.permanent (.healDamage obj none false), true, { ctx1 with lastSubject? := some obj })
      for sep in #[" damage already dealt to ", " damage marked on ", " damage on ", " damage from "] do
        if let some (amtStr, objStr) := splitFirstUnquotedCI? rest sep then
          if let some amt := parseValueWithCtx ctx amtStr then
            if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
              return some (.permanent (.healDamage obj (some amt) false), true, { ctx1 with lastSubject? := some obj })
    return none
  | "unlock" | "lock" =>
    let modeAndObj? : Option (DoorChangeMode × String) :=
      (sl.dropPrefixLow? "lock or unlock a door of ").map (.lockOrUnlock, ·)
      |>.orElse (fun _ => (sl.dropPrefixLow? "unlock a locked door of ").map (.unlock, ·))
      |>.orElse (fun _ => (sl.dropPrefixLow? "unlock a door of ").map (.unlock, ·))
      |>.orElse (fun _ => (sl.dropPrefixLow? "lock an unlocked door of ").map (.lock, ·))
      |>.orElse (fun _ => (sl.dropPrefixLow? "lock a door of ").map (.lock, ·))
    if let some (mode, objStr) := modeAndObj? then
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.permanent (.changeRoomDoor obj mode), true, ctx1)
    return none
  | _ => return none

@[noinline] private def parseConjureLead? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let some rest0 := sl.dropPrefixLow? "conjure " | return none
  let r0Sl := LowerSlice.of rest0
  let (rest1, shuffleAfter) :=
    match r0Sl.dropSuffixLow? ", then shuffle" with
    | some pre => (pre, true)
    | none =>
      match r0Sl.dropSuffixLow? " then shuffle" with
      | some pre => (pre, true)
      | none => (rest0, false)
  let (rest1b, reveal) :=
    match (LowerSlice.of rest1).dropSuffixLow? " and reveal it" with
    | some pre => (pre, true)
    | none => (rest1, false)
  let r1Sl := LowerSlice.of rest1b
  let (rest2, attachTo?, ctx1) : String × Option ObjectExpr × DiscourseCtx :=
    match r1Sl.splitLastLow? " attached to " false with
    | some (pre, hostStr) =>
      match parseObjWithCtx ctx hostStr with
      | some (host, c1) => (pre, some host, c1)
      | none => (rest1b, none, ctx)
    | none => (rest1b, none, ctx)
  let r2Sl := LowerSlice.of rest2
  let destAndCore? : Option (String × DestZoneSpec × DiscourseCtx) :=
    (r2Sl.dropSuffixLow? " into your hand").map (fun pre => (pre, .hand .controller, ctx1))
    |>.orElse (fun _ => (r2Sl.dropSuffixLow? " into your library").map (fun pre => (pre, .library .controller .shuffledIn false, ctx1)))
    |>.orElse (fun _ => (r2Sl.dropSuffixLow? " onto the battlefield").map (fun pre => (pre, .battlefield .controller, ctx1)))
    |>.orElse (fun _ => (r2Sl.dropSuffixLow? " into your graveyard").map (fun pre => (pre, .graveyard, ctx1)))
    |>.orElse (fun _ => (r2Sl.dropSuffixLow? " into exile").map (fun pre => (pre, .exile, ctx1)))
    |>.orElse fun _ =>
      match r2Sl.splitLastLow? " into " false with
      | some (pre, destTail) =>
        if let some whoStr := dropSuffixCI? destTail " hand" then
          (parsePossessivePlayerWithCtx ctx1 whoStr).map fun (p, c2) => (pre, .hand (.player p), c2)
        else if let some whoStr := dropSuffixCI? destTail " library" then
          (parsePossessivePlayerWithCtx ctx1 whoStr).map fun (p, c2) => (pre, .library (.player p) .shuffledIn false, c2)
        else none
      | none => none
  let some (core, dest, ctx2) := destAndCore? | return none
  let cLow := lower (cleanClause core)
  let mods : EnterMods := { attachTo? }
  if cLow == "the power nine" then
    return some (.create (.conjure .you (.const 1) .powerNine dest mods shuffleAfter reveal), true, ctx2)
  if let some (cntPart, namePart0) := splitFirstCI? core " named " then
    if let some randNames := dropSuffixCI? namePart0 " at random" then
      let normalized := randNames.replace ", or " ", " |>.replace " or " ", "
      let namePieces := normalized.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
      let cards := namePieces.filterMap NamedConjuredCard.ofOracle? |>.toArray
      if !cards.isEmpty && cards.size == namePieces.length then
        return some (.create (.conjure .you (.const 1) (.randomOf cards) dest mods shuffleAfter reveal), true, ctx2)
    if let some card := NamedConjuredCard.ofOracle? namePart0 then
      let cntLow := lower (cleanClause cntPart)
      let cnt? : Option ValueExpr :=
        if cntLow == "a card" || cntLow == "an card" || cntLow == "one card" || cntLow == "1 card" then
          some (.const 1)
        else
          let nStr := ((dropSuffixCI? cntPart " cards").orElse fun _ => dropSuffixCI? cntPart " card") |>.getD cntPart
          parseValueWithCtx ctx2 nStr
      if let some cnt := cnt? then
        return some (.create (.conjure .you cnt (.namedCard card) dest mods shuffleAfter reveal), true, ctx2)
  return none

/-- Lead-verb dispatcher for token/permanent/counter verbs (`create`, `conjure`, `distribute`,
`remove`, `double`, `assimilate`, `tap`, `untap`, `attach`, `transform`, `turn`,
`goad`, `harness`, `suspect`, `note`). -/
def parsePermCounterLead? (qp : QuotedAbilityParsers) (hooks : AtomicInstrHooks) (ctx : DiscourseCtx)
    (norm : String) (sl : LowerSlice) (lead : String) :
    Option (Instruction × Bool × DiscourseCtx) :=
  match lead with
  | "create" => parseCreateLead? qp hooks ctx norm sl
  | "conjure" => parseConjureLead? ctx sl
  | "remove" => parseRemoveLead? ctx sl
  | "tap" | "untap" | "attach" | "unattach" => parseTapUntapAttachLead? ctx sl lead
  | "indicate" | "distribute" | "double" | "assimilate" | "transform" | "convert" | "turn" | "goad" | "harness" | "suspect" | "note" | "monstrosity" | "regenerate" | "detain" | "unlock" | "lock" | "heal" | "exert" =>
    parseSimplePermLead? ctx sl lead
  | _ => none

/-- Subject-verb permanent operations (Section 15f):
`"<obj> explores"`, `"<obj> connives"`, `"<obj> phases out [until ...]"`,
`"<obj> becomes prepared/unprepared/solved/your Ring-bearer"`. -/
def parseSubjectPermOp? (ctx : DiscourseCtx) (_norm : String) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some (objStr, entersTail) := (sl.splitFirstLow? " enters with ").orElse (fun _ => sl.splitFirstLow? " enter with ") then
    if let some (ctrOnPart, eachStr) := splitFirstUnquotedCI? entersTail " for each " then
      if let some ctrPart0 := (dropSuffixCI? ctrOnPart " on it").orElse (fun _ => dropSuffixCI? ctrOnPart " on them") then
        let withoutAdd := (ctrPart0.replace " additional " " ").replace "Additional " "" |>.trimAscii.copy
        let withoutAdd := (dropPrefixCI? withoutAdd "an additional ").map ("a " ++ ·)
          |>.orElse (fun _ => (dropPrefixCI? withoutAdd "additional ").map id) |>.getD withoutAdd
        if let some (k, baseAmt) := parseCounterSpec? withoutAdd then
          if let some mult := (parseValueWithCtx ctx ("for each " ++ eachStr)).orElse (fun _ => parseValueWithCtx ctx eachStr) then
            if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
              let total := if baseAmt == .const 1 then mult else .binary .mul baseAmt mult
              return some (.permanent (.spellEntersWithCounters obj #[k] (some total)), false, ctx1)
    if let some ctrPart0 := (dropSuffixCI? entersTail " on it").orElse (fun _ => dropSuffixCI? entersTail " on them") then
      let cLow := lower ctrPart0
      if cLow.contains "additional " then
        let withoutAdd := (ctrPart0.replace " additional " " ").replace "Additional " "" |>.trimAscii.copy
        let withoutAdd := (dropPrefixCI? withoutAdd "an additional ").map ("a " ++ ·)
          |>.orElse (fun _ => (dropPrefixCI? withoutAdd "additional ").map id) |>.getD withoutAdd
        if let some (k, amt) := parseCounterSpec? withoutAdd then
          if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
            let cntOpt? := if amt == .const 1 then none else some amt
            return some (.permanent (.spellEntersWithCounters obj #[k] cntOpt?), false, ctx1)
        if let some preCtrs := (dropSuffixCI? withoutAdd " counters").orElse (fun _ => dropSuffixCI? withoutAdd " counter") then
          let ws := splitWordsRaw preCtrs
          for kLen in #[2, 1] do
            if ws.size > kLen then
              let kWords := (ws.extract (ws.size - kLen) ws.size).toList.map lower
              if let some (k, consumed) := CounterKind.ofPrefix kWords then
                if consumed == kLen then
                  let valStr := String.intercalate " " (ws.extract 0 (ws.size - kLen)).toList
                  if let some amt := parseValueWithCtx ctx valStr then
                    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
                      return some (.permanent (.spellEntersWithCounters obj #[k] (some amt)), false, ctx1)
  if let some (objStr, timesRest) := (sl.splitFirstLow? " explores ").orElse (fun _ => sl.splitFirstLow? " explore ") then
    if let some nStr := dropSuffixCI? timesRest " times" then
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        if let some v := parseValueWithCtx ctx1 nStr then
          return some (.player (.explore obj v), true, ctx1)
  if let some objStr := (sl.dropSuffixLow? " explores again").orElse
      (fun _ => (sl.dropSuffixLow? " explore again").orElse
        (fun _ => (sl.dropSuffixLow? " explores").orElse (fun _ => sl.dropSuffixLow? " explore"))) then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.player (.explore obj), true, ctx1)
  if let some objStr := (sl.dropSuffixLow? " connives").orElse (fun _ => sl.dropSuffixLow? " connive") then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.player (.connive obj (.const 1)), true, ctx1)
  if let some (objStr, amtStr) := (sl.splitFirstLow? " connives ").orElse (fun _ => sl.splitFirstLow? " connive ") then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      if let some amt := parseValueWithCtx ctx1 amtStr then
        return some (.player (.connive obj amt), true, ctx1)
  if let some (objStr, amtStr) := (sl.splitFirstLow? " endures ").orElse (fun _ => sl.splitFirstLow? " endure ") then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      if let some amt := parseValueWithCtx ctx1 amtStr then
        return some (.permanent (.endure obj amt), false, ctx1)
  if let some (objStr, phaseTail) := (sl.splitFirstLow? " phases out").orElse (fun _ => sl.splitFirstLow? " phase out") then
    let ptTrim := phaseTail.trimAscii.copy
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let ptLow := lower ptTrim
      let untilLeaves :=
        ptLow == "until this permanent leaves the battlefield" ||
        ptLow == "until this enchantment leaves the battlefield" ||
        ptLow == "until this artifact leaves the battlefield" ||
        ptLow == "until this creature leaves the battlefield" ||
        ptLow == "until this leaves the battlefield"
      if untilLeaves then
        return some (.permanent (.phaseOut obj none true), true, ctx1)
      if ptLow == "until a player planeswalks" then
        return some (.permanent (.phaseOut obj none false true), true, ctx1)
      let untilP? : Option PlayerExpr :=
        match dropPrefixCI? ptTrim "until " with
        | some r =>
          match dropSuffixCI? r " next turn" with
          | some wStr => (parsePossessivePlayerWithCtx ctx1 wStr).map Prod.fst
          | none => none
        | none => none
      if ptTrim.isEmpty || untilP?.isSome then
        return some (.permanent (.phaseOut obj untilP?), true, ctx1)
  if let some objStr := (sl.dropSuffixLow? " phases in").orElse (fun _ => sl.dropSuffixLow? " phase in") then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.permanent (.phaseIn obj), false, ctx1)
  if let some (objStr, defStr) := (sl.splitFirstLow? " is attacking ").orElse (fun _ => sl.splitFirstLow? " are attacking ") then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      if let some (defP, ctx2) := parsePlayerWithCtx ctx1 defStr then
        return some (.permanent (.setAttacking obj defP), false, ctx2)
  if let some objStr := (sl.dropSuffixLow? " becomes saddled until end of turn").orElse
      (fun _ => (sl.dropSuffixLow? " become saddled until end of turn").orElse
        (fun _ => (sl.dropSuffixLow? " becomes saddled").orElse
          (fun _ => sl.dropSuffixLow? " become saddled"))) then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.permanent (.setDesignation obj .saddled true), false, ctx1)
  if let some objStr := sl.dropSuffixLow? " becomes prepared" then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.permanent (.setDesignation obj .prepared true), false, ctx1)
  if let some objStr := sl.dropSuffixLow? " becomes unprepared" then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.permanent (.setDesignation obj .prepared false), false, ctx1)
  if let some objStr := sl.dropSuffixLow? " becomes solved" then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.permanent (.setDesignation obj .solved true), false, ctx1)
  if let some objStr := sl.dropSuffixLow? " is no longer solved" then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.permanent (.setDesignation obj .solved false), false, ctx1)
  if sl.low == "it's no longer suspected" || sl.low == "they're no longer suspected" then
    let obj := ctx.lastSubject?.orElse (fun _ => ctx.lastActionVar?.map .stepObjects) |>.getD
      (if ctx.attachedHostCtx then .attachedHost else if ctx.isTrigger && !ctx.isSelfTrigger then .triggerSubject else .this)
    return some (.permanent (.setDesignation obj .suspected false), false, ctx)
  if let some objStr0 := (sl.dropSuffixLow? " is no longer suspected").orElse
      (fun _ => (sl.dropSuffixLow? " are no longer suspected").orElse
        (fun _ => (sl.dropSuffixLow? " become no longer suspected").orElse
          (fun _ => sl.dropSuffixLow? " becomes no longer suspected"))) then
    let objStr := (dropPrefixCI? objStr0 "have ").getD objStr0
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.permanent (.setDesignation obj .suspected false), false, ctx1)
  if let some objStr0 := (sl.dropSuffixLow? " is no longer goaded").orElse
      (fun _ => sl.dropSuffixLow? " are no longer goaded") then
    let objStr := (dropPrefixCI? objStr0 "have ").getD objStr0
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.permanent (.setDesignation obj .goaded false), false, ctx1)
  if let some objStr := sl.dropSuffixLow? " becomes renowned" then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.permanent (.setDesignation obj .renowned true), false, ctx1)
  if let some objStr := sl.dropSuffixLow? " is no longer renowned" then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.permanent (.setDesignation obj .renowned false), false, ctx1)
  if let some objStr := sl.dropSuffixLow? " becomes your ring-bearer" then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.permanent (.setDesignation obj .ringBearer true), false, ctx1)
  -- CR 701.69a: Passive `"is healed"` phrasing (permanent's controller removes marked damage):
  -- `"[all] damage [already dealt to | marked on | on] <obj> is healed"`
  -- or `"<amt> damage [already dealt to | marked on | on] <obj> is healed"`
  if let some head := sl.dropSuffixLow? " is healed" then
    for pfx in #["all damage already dealt to ", "all damage marked on ", "all damage on ",
        "damage already dealt to ", "damage marked on "] do
      if let some objStr := dropPrefixCI? head pfx then
        if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
          return some (.permanent (.healDamage obj none true), true, { ctx1 with lastSubject? := some obj })
    for sep in #[" damage already dealt to ", " damage marked on ", " damage on "] do
      if let some (amtStr, objStr) := splitFirstUnquotedCI? head sep then
        if let some amt := parseValueWithCtx ctx amtStr then
          if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
            return some (.permanent (.healDamage obj (some amt) true), true, { ctx1 with lastSubject? := some obj })
  return none

end Mtg.Engine.Parser
