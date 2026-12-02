import Std.Data.HashMap
import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprGrammar
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.CostKeywordGrammar
import Mtg.Engine.Card.Parser.ManaGrammar
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.TokenEmblemGrammar
import Mtg.Engine.Card.Parser.RefObjGrammar

/-!
# Stage-4b Atomic Instruction Grammar — Damage, Life, Player & Stack (`AtomicInstr/DamageLifePlayer`)

Lead-verb, standalone-idiom, and subject-verb handlers for damage, life,
player, turn, and stack instructions:
- `parseStandaloneIdiom?` (`Std.HashMap` for fixed idioms: `recruit`, `investigate`,
  `proliferate`, `the ring tempts you`, `monarch`, `win/lose the game`,
  `city's blessing`, `enduring story`, `shuffle`, `choose ...`, `legend rule`,
  extra combat/turn, plus `incubate` / `double` / `becomes prepared`).
- `parseDamageLifePlayerLead?`: `reselect`, `add`, `draw`, `scry`, `surveil`,
  `discover`, `proliferate`, `amass`, `empower`, `look`, `counter`, `copy`,
  `choose`, `gain`, `exchange`, `lose`, `take`, `prevent`, `deals`, `you`.
- `parseSubjectDamageFight?`: `<src> each deal / deals <amt> damage`, `<a> fights <b>`,
  `<obj> connives`.
- `parseSubjectPlayerAction?`: `<player> has/gains protection / life total / reveals /
  draws / discards / mills / gains / loses / creates / sacrifices / amasses /
  scries / surveils / shuffles`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

private def standaloneIdiomMap : Std.HashMap String (Instruction × Bool) :=
  Std.HashMap.ofList [
    ("recruit", (Instruction.recruit .you, true)),
    ("you recruit", (Instruction.recruit .you, true)),
    ("investigate", (Instruction.createTokensFixed .clue 1 .you, true)),
    ("investigate twice", (Instruction.createTokensFixed .clue 2 .you, true)),
    ("proliferate", (.player (.proliferate .you), false)),
    ("proliferate twice", (.player (.proliferate .you (.const 2)), false)),
    ("the ring tempts you", (.player (.temptWithRing .you), false)),
    ("you become the monarch", (.player (.becomeMonarch .you), false)),
    ("you win the game", (.player (.setStatus .you .winGame), false)),
    ("you lose the game", (.player (.setStatus .you .loseGame), false)),
    ("you get the city's blessing", (.player (.setPlayerDesignation .you .citysBlessing), false)),
    ("you get the city's blessing for the rest of the game", (.player (.setPlayerDesignation .you .citysBlessing), false)),
    ("you get enduring story", (.player (.setPlayerDesignation .you .enduringStory), false)),
    ("you get enduring story for the rest of the game", (.player (.setPlayerDesignation .you .enduringStory), false)),
    ("shuffle", (.player (.shuffle .you), false)),
    ("shuffle your library", (.player (.shuffle .you), false)),
    ("choose a creature type", (.player (.choose .you .creatureType), true)),
    ("choose a color", (.player (.choose .you .color), true)),
    ("choose odd or even", (.player (.choose .you .oddOrEven), true)),
    ("choose a player with the most life or tied for most life", (.player (.choose .you .playerWithMostLife), true)),
    ("you may play an additional land this turn", (.installEffect (.applyRule .untilEndOfTurn (.player (.additionalLands .you 1))), false)),
    ("the \"legend rule\" doesn't apply to permanents you control this turn", (.installEffect (.applyRule .untilEndOfTurn (.game (.legendRuleDisabled .you))), false)),
    ("the legend rule doesn't apply to permanents you control this turn", (.installEffect (.applyRule .untilEndOfTurn (.game (.legendRuleDisabled .you))), false)),
    ("the legend rule doesn't apply to permanents you control until end of turn", (.installEffect (.applyRule .untilEndOfTurn (.game (.legendRuleDisabled .you))), false)),
    ("the legend rule doesn't apply to permanents you control", (.installEffect (.applyRule .untilEndOfTurn (.game (.legendRuleDisabled .you))), false)),
    ("after this main phase, there is an additional combat phase followed by an additional main phase", (.turn (.extraPhase .combat true none true false), false)),
    ("after this phase, there is an additional combat phase followed by an additional main phase", (.turn (.extraPhase .combat true none true false), false)),
    ("after the second main phase this turn, there's an additional combat phase followed by an additional main phase", (.turn (.extraPhase .combat false (some .postcombatMain) true false), false)),
    ("after the second main phase this turn, there is an additional combat phase followed by an additional main phase", (.turn (.extraPhase .combat false (some .postcombatMain) true false), false)),
    ("after this phase, there is an additional combat phase", (.turn (.extraPhase .combat true), false)),
    ("after this main phase, there is an additional combat phase", (.turn (.extraPhase .combat true), false)),
    ("there is an additional combat phase after this phase", (.turn (.extraPhase .combat true), false)),
    ("there is an additional combat phase", (.turn (.extraPhase .combat false), false)),
    ("end the combat phase", (.turn (.endPhase .combat), false)),
    ("take an extra turn after this one", (.turn (.extraTurn .you none), false))
  ]

/-- Section 0 standalone idioms (`Std.HashMap`) and short pre-verb forms (`investigates`,
`for each kind of counter`, `becomes prepared`, `incubate`, `double`). -/
def parseStandaloneIdiom? (ctx : DiscourseCtx) (_norm : String) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some (instr, bindable) := standaloneIdiomMap.get? sl.low then
    return some (instr, bindable, ctx)
  if let some invWho := sl.dropSuffixLow? " investigates" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx invWho then
      return some (Instruction.createTokensFixed .clue 1 who, true, ctx1)
  if let some prRest := sl.dropPrefixLow? "for each kind of counter on " then
    if let some (tgtStr, _) := splitFirstUnquotedCI? prRest ", give " then
      if let some (obj, ctx1) := parseObjWithCtx ctx tgtStr then
        return some (.player (.proliferate .you (.const 1) (some obj)), false, ctx1)
  if let some prepObjStr := (sl.dropSuffixLow? " becomes prepared").orElse (fun _ => sl.dropSuffixLow? " become prepared") then
    if let some (obj, ctx1) := parseObjWithCtx ctx prepObjStr then
      return some (.permanent (.setDesignation obj .prepared true), false, ctx1)
  if let some incRest := sl.dropPrefixLow? "incubate " then
    if let some v := parseValueWithCtx ctx incRest then
      return some (.create (.tokens .you (.const 1) (.predefined .incubator) { counters := #[(.plusOnePlusOne, v)] }), true, ctx)
  if let some dblRest := sl.dropPrefixLow? "double " then
    if lower dblRest == "your life total" then
      return some (.life (.set .you (.binary .mul (.playerMetric .life .you) (.const 2))), true, ctx)
    let (dblCore, dur?) := peelTrailingDuration dblRest (some ctx)
    let dcSl := LowerSlice.of dblCore
    if let some objStr0 := (dcSl.dropSuffixLow? "'s power and toughness").orElse
        (fun _ => dcSl.dropSuffixLow? " power and toughness") then
      let objStr := if lower objStr0 == "its" then "it" else objStr0
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.modifyPT (.objectStat .power obj) (.objectStat .toughness obj))), false, ctx1)
    if let some objStr0 := (dcSl.dropSuffixLow? "'s power").orElse
        (fun _ => dcSl.dropSuffixLow? " power") then
      let objStr := if lower objStr0 == "its" then "it" else objStr0
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.modifyPT (.objectStat .power obj) (.const 0))), false, ctx1)
  return none

/-- Lead-verb dispatcher for player, draw, scry, mana, life, stack, and `"you ..."` verbs. -/
def parseDamageLifePlayerLead? (qp : QuotedAbilityParsers) (hooks : AtomicInstrHooks)
    (ctx : DiscourseCtx) (norm : String) (sl : LowerSlice) (lead : String) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  match lead with
  | "reselect" =>
    if let some rest := sl.dropPrefixLow? "reselect which player or permanent " then
      if let some objStr := (dropSuffixCI? rest " is attacking").orElse (fun _ => dropSuffixCI? rest " are attacking") then
        if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
          return some (.permanent (.reselectAttackTarget obj false), false, ctx1)
    return none

  | "add" =>
    let addNorm :=
      match sl.dropPrefixLow? "add an additional " with
      | some r => "Add " ++ r
      | none => norm
    if let some mp := parseManaProductionSpec #[addNorm] ctx.cardName then
      return some (.player (.addMana .you mp), false, ctx)
    return none

  | "draw" =>
    if let some rest := sl.dropPrefixLow? "draw " then
      let rSl := LowerSlice.of rest
      if rSl.low == "an additional card" then
        return some (.player (.drawCards .you (.const 1)), false, ctx)
      if let some eqStr := rSl.dropPrefixLow? "cards equal to " then
        if lower eqStr == "the difference" then
          return some (.player (.drawCards .you (.binary .max (.const 0) (.binary .sub (.const 10) (.playerMetric .handSize .you)))), true, ctx)
        if let some v := parseValueWithCtx ctx eqStr then
          return some (.player (.drawCards .you v), true, ctx)
      if let some everyStr := rSl.dropPrefixLow? "a card for every " then
        if let some v := parseValueExpr ("for every " ++ everyStr) then
          return some (.player (.drawCards .you v), true, ctx)
      if let some eachStr := rSl.dropPrefixLow? "a card for each " then
        let eSl := LowerSlice.of eachStr
        if eSl.low == "card you've discarded this turn" || eSl.low == "card you discarded this turn" then
          return some (.player (.drawCards .you (.playerMetric .cardsDiscardedThisTurn .you)), true, ctx)
        if let some amongStr := eSl.dropPrefixLow? "color among " then
          if let some (obj, ctx1) := parseObjWithCtx ctx amongStr then
            return some (.player (.drawCards .you (.colorCountAmong obj)), true, ctx1)
        if let some amongStr := eSl.dropPrefixLow? "card type among " then
          if let some (obj, ctx1) := parseObjWithCtx ctx amongStr then
            return some (.player (.drawCards .you (.cardTypeCount obj)), true, ctx1)
        if let some gyRest := eSl.dropPrefixLow? "graveyard with " then
          if let some nStr := dropSuffixCI? gyRest " or more cards in it" then
            if let some n := parseNatWord? nStr then
              let amt := ValueExpr.playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const (Int.ofNat n))))
              return some (.player (.drawCards .you amt), false, ctx)
        if eSl.endsWithLow " tapped this way" || eSl.endsWithLow " destroyed this way" ||
            eSl.endsWithLow " exiled this way" || eSl.endsWithLow " sacrificed this way" ||
            eSl.endsWithLow " discarded this way" then
          let amt := match ctx.lastActionVar? with | some v => ValueExpr.stepMetric .movedCount v | none => .eventAmount
          return some (.player (.drawCards .you amt), false, ctx)
        if let some (kPart, srcPart) := eSl.splitFirstLow? " counter on " then
          match CounterKind.ofPrefix ((splitWordsRaw kPart).toList.map lower), parseObjWithCtx ctx srcPart with
          | some (ek, _), some (srcObj, ctx1) =>
            return some (.player (.drawCards .you (.counterCount (some ek) srcObj)), true, ctx1)
          | _, _ => pure ()
        if let some np := parseNounPhrase eachStr then
          let amt := ValueExpr.aggregate .count .one (.inZones np.filter.zones np.filter.pred)
          return some (.player (.drawCards .you amt), false, ctx)
      if let some nStr0 := (rSl.dropSuffixLow? " cards").orElse (fun _ => rSl.dropSuffixLow? " card") then
        let n0Low := lower nStr0
        let (nStr, ctxD) : String × DiscourseCtx :=
          if n0Low.contains "target player's" then
            let (idx, c1) := ctx.pushTargetSlot { domain := .player .any }
            (nStr0.replace "target player's" "that player's", { c1 with lastPlayer? := some (.target idx) })
          else if n0Low.contains "target opponent's" then
            let (idx, c1) := ctx.pushTargetSlot { domain := .player .opponent }
            (nStr0.replace "target opponent's" "that player's", { c1 with lastPlayer? := some (.target idx) })
          else (nStr0, ctx)
        if let some v := parseValueWithCtx ctxD nStr then
          let isBindable := match v with | .const 1 | .stepMetric _ _ => false | _ => true
          return some (.player (.drawCards .you v), isBindable, ctxD)
    return none

  | "scry" =>
    if let some nStr := sl.dropPrefixLow? "scry " then
      if let some v := parseValueWithCtx ctx nStr then
        return some (.player (.scry .you v), false, ctx)
    return none

  | "surveil" =>
    if let some nStr := sl.dropPrefixLow? "surveil " then
      if let some v := parseValueWithCtx ctx nStr then
        return some (.player (.surveil .you v), true, ctx)
    return none

  | "discover" =>
    if let some nStr := sl.dropPrefixLow? "discover " then
      if let some v := parseValueWithCtx ctx nStr then
        return some (.player (.discover .you v), true, ctx)
    return none

  | "proliferate" =>
    if let some rest := sl.dropPrefixLow? "proliferate " then
      if let some (cntStr, tgtStr?) :=
          match splitFirstUnquotedCI? rest " times on " with
          | some (a, b) => some (a, some b)
          | none => (dropSuffixCI? rest " times").map (·, none) then
        if let some v := parseValueWithCtx ctx cntStr then
          match tgtStr? with
          | none => return some (.player (.proliferate .you v none), false, ctx)
          | some ts =>
            if let some (obj, ctx1) := parseObjWithCtx ctx ts then
              return some (.player (.proliferate .you v (some obj)), false, ctx1)
    return none

  | "amass" =>
    if let some rest := sl.dropPrefixLow? "amass " then
      let aws := splitWordsRaw rest
      if aws.size >= 2 then
        let subW := (dropSuffixCI? aws[0]! "s").getD aws[0]!
        let amtStr := String.intercalate " " (aws.extract 1 aws.size).toList
        match CardSubtype.ofOracle? subW, parseValueWithCtx ctx amtStr with
        | some sub, some amt => return some (.player (.amass .you sub amt), true, ctx)
        | _, _ => pure ()
    return none

  | "empower" =>
    if let some rest := sl.dropPrefixLow? "empower " then
      let ews := splitWordsRaw rest
      if ews.size >= 2 then
        let amtStr := String.intercalate " " (ews.extract 1 ews.size).toList
        match CardSubtype.ofOracle? ews[0]!, parseValueWithCtx ctx amtStr with
        | some sub, some amt => return some (.player (.empowerPlaneswalker sub amt), true, ctx)
        | _, _ => pure ()
    return none

  | "look" =>
    if let some rest := sl.dropPrefixLow? "look at " then
      if let some whoRaw := dropSuffixCI? rest " hand" then
        if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
          return some (.player (.reveal who (.inZones (.handOf who) .anyObject)), false, { ctx1 with lastPlayer? := some who })
    return none

  | "counter" =>
    if let some rest := sl.dropPrefixLow? "counter " then
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.stack (.counterStack obj false false), false, ctx1)
    return none

  | "copy" =>
    if let some rest := sl.dropPrefixLow? "copy " then
      let (objStr, copies) : String × ValueExpr :=
        match dropSuffixCI? rest " twice" with
        | some b => (b, .const 2)
        | none =>
          match dropSuffixCI? rest " times" with
          | some b =>
            let bws := splitWordsRaw b
            if bws.size >= 2 then
              match parseCountVal? bws[bws.size - 1]! with
              | some v => (String.intercalate " " (bws.extract 0 (bws.size - 1)).toList, v)
              | none => (rest, .const 1)
            else (rest, .const 1)
          | none => (rest, .const 1)
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.stack (.copyStackObject obj copies false), true, ctx1)
    return none

  | "choose" =>
    if let some rest := sl.dropPrefixLow? "choose " then
      if let some (pickStr, _) := splitFirstUnquotedCI? rest ", then destroy the rest" then
        if let some (cntR, predRaw) := parseExprCountRange? pickStr then
          if let some np := parseNounPhrase predRaw then
            let ch : MoveChoiceSpec := { chooser := .controller, count := cntR, invertSelection := true }
            return some (.moveZone (.inZones .battlefield np.filter.pred) .graveyard .destroy { choice? := some ch }, true, ctx)
      if let some (lhs, rhs) := splitFirstUnquotedCI? rest " and " then
        if (lower lhs).contains "target " && (lower rhs).contains "target " then
          match parseTargetSlot lhs, parseTargetSlot rhs with
          | some s1, some s2 =>
            let (_, ctx1) := ctx.pushTargetSlot s1
            let (_, ctx2) := ctx1.pushTargetSlot s2
            return some (.noop, false, ctx2)
          | _, _ => pure ()
      if (lower rest).contains "target " then
        if let some slot := parseTargetSlot rest then
          let (idx, ctx1) := ctx.pushTargetSlot slot
          let ctx2 :=
            match slot.domain with
            | .player _ => { ctx1 with lastPlayer? := some (.target idx) }
            | _ => { ctx1 with lastSubject? := some (if slot.count == .exact 1 || slot.count == .upTo 1 then .target idx else .allTargets) }
          return some (.noop, false, ctx2)
    return none

  | "gain" =>
    if let some ctrlRest := sl.dropPrefixLow? "gain control of " then
      let (objStr, dur?) := peelTrailingDuration ctrlRest (some ctx)
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        let ctx2 := { ctx1 with lastSubject? := some obj, lastPlayer? := ctx1.lastPlayer?.orElse (fun _ => some (.controllerOf obj)) }
        return some (.installEffect (.applyContinuous (dur?.getD .indefinite) obj (.gainControl .you)), false, ctx2)
    if let some rest := sl.dropPrefixLow? "gain " then
      if let some nStr := dropSuffixCI? rest " life" then
        if let some v := parseValueWithCtx ctx nStr then
          return some (.life (.gain .you v), true, ctx)
    return none

  | "exchange" =>
    if let some rest := sl.dropPrefixLow? "exchange control of " then
      let (exCore, dur?) := peelTrailingDuration rest (some ctx)
      if let some (aStr, bStr) := splitFirstUnquotedCI? exCore " and " then
        let bLow := lower bStr
        if bLow == "target 2" || bLow == "target 1" then
          if let some slot := parseTargetSlot aStr then
            let (_, ctx1) := ctx.pushTargetSlot slot
            return some (.installEffect (.applyContinuous (dur?.getD .indefinite) (.target 0) (.exchangeControl (.target 1))), false, ctx1)
        if let some (aObj, ctx1) := parseObjWithCtx ctx aStr then
          if let some (bObj, ctx2) := parseObjWithCtx ctx1 bStr then
            return some (.installEffect (.applyContinuous (dur?.getD .indefinite) aObj (.exchangeControl bObj)), false, ctx2)
      if let some slot := parseTargetSlot exCore then
        let (_, ctx1) := ctx.pushTargetSlot slot
        return some (.installEffect (.applyContinuous (dur?.getD .indefinite) (.target 0) (.exchangeControl (.target 1))), false, ctx1)
    return none

  | "lose" =>
    if let some rest := sl.dropPrefixLow? "lose " then
      if let some nStr := dropSuffixCI? rest " life" then
        if let some v := parseValueWithCtx ctx nStr then
          return some (.life (.lose .you v), true, ctx)
    return none

  | "take" =>
    if sl.startsWithLow "take an extra turn" then
      let rule? : Option RuleModification :=
        if sl.low.contains "can't activate power-up abilities" then
          some (.player (.forbidAbilityActivation .any .powerUp))
        else none
      return some (.turn (.extraTurn .you rule?), false, ctx)
    return none

  | "prevent" =>
    if sl.startsWithLow "prevent all combat damage that would be dealt this turn" then
      return some (.installEffect (.applyReplacement .untilEndOfTurn (.preventDamage (.matching { zones := .battlefield, pred := .hasType .creature }) none)), false, ctx)
    if let some rest := sl.dropPrefixLow? "prevent all damage that would be dealt to " then
      let (whoStr, dur?) := peelTrailingDuration rest (some ctx)
      let pf : PlayerFilter :=
        if lower whoStr == "you" then .you
        else (parsePlayerFilter? whoStr).getD .you
      return some (.installEffect (.applyReplacement (dur?.getD .untilEndOfTurn) (.preventDamageToPlayer pf none)), false, ctx)
    if let some rest := sl.dropPrefixLow? "prevent all damage that would be dealt by " then
      let (subjStr, dur?) := peelTrailingDuration rest (some ctx)
      let (subj, ctxOut) : StaticSubject × DiscourseCtx :=
        if DiscourseCtx.isSelfPhrase subjStr then (.self, ctx)
        else if (lower subjStr).contains "target " then
          match parseObjWithCtx ctx subjStr with
          | some (.target idx, c1) => (.matching { zones := .battlefield, pred := .sameAs (.target idx) }, c1)
          | some (.allTargets, c1) => (.matching { zones := .battlefield, pred := .sameAs (.target (c1.lastTargetSlot?.getD 0)) }, c1)
          | _ => (.self, ctx)
        else match parseNounPhrase subjStr with
          | some np => (.matching np.filter, ctx)
          | none => (.self, ctx)
      return some (.installEffect (.applyReplacement (dur?.getD .untilEndOfTurn) (.preventDamage subj none)), false, ctxOut)
    if let some rest := sl.dropPrefixLow? "prevent the next " then
      if let some (amtStr, toPart) := splitFirstUnquotedCI? rest " damage that would be dealt to " then
        let (subjStr, dur?) := peelTrailingDuration toPart (some ctx)
        if let some amt := parseValueWithCtx ctx amtStr then
          let subj : StaticSubject :=
            if DiscourseCtx.isSelfPhrase subjStr then .self
            else match parseNounPhrase subjStr with
              | some np => .matching np.filter
              | none => .self
          return some (.installEffect (.applyReplacement (dur?.getD .untilEndOfTurn) (.preventDamage subj (some amt))), false, ctx)
    return none

  | "deals" =>
    return hooks.parseAtomic ctx ("this permanent " ++ norm)

  | "you" =>
    if let some rest := sl.dropPrefixLow? "you may reselect which player or permanent " then
      if let some objStr := (dropSuffixCI? rest " is attacking").orElse (fun _ => dropSuffixCI? rest " are attacking") then
        if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
          return some (.permanent (.reselectAttackTarget obj true), false, ctx1)
    if sl.low == "you may have the chosen creatures fight each other" && ctx.slots.size >= 2 then
      return some (.optional .you none (.damage (.fight (.target 0) (.target 1) false)) .noop, true, ctx)
    if let some rest := sl.dropPrefixLow? "you create " then
      if let some res := hooks.parseAtomic ctx ("create " ++ rest) then return some res
    if let some rest := sl.dropPrefixLow? "you put " then
      if let some res := hooks.parseAtomic ctx ("put " ++ rest) then return some res
    if let some rest := sl.dropPrefixLow? "you surveil " then
      if let some res := hooks.parseAtomic ctx ("surveil " ++ rest) then return some res
    if let some rest := sl.dropPrefixLow? "you scry " then
      if let some res := hooks.parseAtomic ctx ("scry " ++ rest) then return some res
    if let some rest := sl.dropPrefixLow? "you copy " then
      if let some res := hooks.parseAtomic ctx ("copy " ++ rest) then return some res
    if let some rest := sl.dropPrefixLow? "you gain " then
      if let some (lifePart, eachPart) := splitFirstUnquotedCI? rest " life for each " then
        if let some baseV := parseValueWithCtx ctx lifePart then
          let eLow := lower eachPart
          let mult :=
            if let some amongStr := dropPrefixCI? eachPart "card type among " then
              match parseObjWithCtx ctx amongStr with
              | some (obj, _) => ValueExpr.cardTypeCount obj
              | none => .const 1
            else if let some amongStr := dropPrefixCI? eachPart "color among " then
              match parseObjWithCtx ctx amongStr with
              | some (obj, _) => ValueExpr.colorCountAmong obj
              | none => .const 1
            else if eLow.endsWith " destroyed this way" ||
                eLow.endsWith " exiled this way" ||
                eLow.endsWith " tapped this way" ||
                eLow.endsWith " discarded this way" then
              match ctx.lastActionVar? with | some v => ValueExpr.stepMetric .movedCount v | none => .eventAmount
            else if let some np := parseNounPhrase eachPart then
              ValueExpr.aggregate .count .one (.inZones np.filter.zones np.filter.pred)
            else (parseValueWithCtx ctx eachPart).getD (.const 1)
          let amt := if baseV == .const 1 then mult else .binary .mul baseV mult
          return some (.life (.gain .you amt), true, ctx)
      if let some eqPart := dropPrefixCI? rest "life equal to " then
        if let some v := parseValueWithCtx ctx eqPart then
          return some (.life (.gain .you v), true, ctx)
      if let some nStr := dropSuffixCI? rest " life" then
        if let some v := parseValueWithCtx ctx nStr then
          return some (.life (.gain .you v), true, ctx)
    if let some rest := sl.dropPrefixLow? "you lose " then
      if let some (lifePart, eachPart) := splitFirstUnquotedCI? rest " life for each " then
        if let some baseV := parseValueWithCtx ctx lifePart then
          let mult :=
            match splitFirstUnquotedCI? eachPart " counter on " with
            | some (kPart, srcPart) =>
              match CounterKind.ofPrefix ((splitWordsRaw kPart).toList.map lower), parseObjWithCtx ctx srcPart with
              | some (ek, _), some (srcObj, _) => ValueExpr.counterCount (some ek) srcObj
              | _, _ => .const 1
            | none =>
              if let some np := parseNounPhrase eachPart then
                ValueExpr.aggregate .count .one (.inZones np.filter.zones np.filter.pred)
              else (parseValueWithCtx ctx eachPart).getD (.const 1)
          let amt := if baseV == .const 1 then mult else .binary .mul baseV mult
          return some (.life (.lose .you amt), true, ctx)
      if let some eqPart := dropPrefixCI? rest "life equal to " then
        if let some v := parseValueWithCtx ctx eqPart then
          return some (.life (.lose .you v), true, ctx)
      if let some nStr := dropSuffixCI? rest " life" then
        if let some v := parseValueWithCtx ctx nStr then
          return some (.life (.lose .you v), true, ctx)
    if let some rest := sl.dropPrefixLow? "you mill " then
      if let some res := hooks.parseAtomic ctx ("mill " ++ rest) then return some res
    if let some rest := sl.dropPrefixLow? "you sacrifice " then
      if let some res := hooks.parseAtomic ctx ("sacrifice " ++ rest) then return some res
    if let some rest := sl.dropPrefixLow? "you draw " then
      if let some nStr := (dropSuffixCI? rest " cards").orElse (fun _ => dropSuffixCI? rest " card") then
        if let some v := parseValueWithCtx ctx nStr then
          return some (.player (.drawCards .you v), true, ctx)
    if let some rest := sl.dropPrefixLow? "you get " then
      if let some emb := parseEmblemSpec? qp rest then
        return some (.create (.emblem .you emb), false, ctx)
    if let some rest := sl.dropPrefixLow? "you control " then
      let (ctrlCore, dur?) := peelTrailingDuration rest (some ctx)
      if let some whoStr := dropSuffixCI? ctrlCore " during their next turn" then
        if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
          return some (.installEffect (.applyRule (dur?.getD (.untilNextTurnOf who)) (.player (.controlPlayer { relation := .anyPlayer, pred := .matchesExpr who }))), false, ctx1)
    if let some rest := sl.dropPrefixLow? "you may activate loyalty abilities of " then
      let (loyCore, dur?) := peelTrailingDuration rest (some ctx)
      if let some subPart0 := (dropSuffixCI? loyCore " on any player's turn any time you could cast an instant").orElse
          (fun _ => dropSuffixCI? loyCore " any time you could cast an instant") then
        let subPart := (dropSuffixCI? subPart0 " you control").getD subPart0
        let subPart := (dropSuffixCI? subPart " planeswalkers").getD subPart
        let pred : ObjectPred :=
          match CardSubtype.ofOracle? subPart with
          | some sub => .hasSubtype (.literal sub)
          | none => (parseNounPhrase subPart).map (·.filter.pred) |>.getD (.hasType .planeswalker)
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.play (.activateLoyaltyAsInstant .you pred))), false, ctx)
    if let some rest := sl.dropPrefixLow? "you may choose new targets for " then
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.stack (.chooseNewTargets obj true), false, ctx1)
    if let some (obj, perm, ctx1) := parseGrantPlayPermClause? ctx norm then
      return some (.stack (.mayCastOrPlay obj perm), false, ctx1)
    if let some rest := (sl.dropPrefixLow? "you have protection from ").orElse
        (fun _ => (sl.dropPrefixLow? "you has protection from ").orElse
          (fun _ => sl.dropPrefixLow? "you gain protection from ")) then
      let (qStr, dur?) := peelTrailingDuration rest (some ctx)
      if let some q := parseProtectionQuality? qStr then
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.protectionFrom .you q))), false, ctx)
    if let some rest := (sl.dropPrefixLow? "you have hexproof").orElse
        (fun _ => sl.dropPrefixLow? "you gain hexproof") then
      let (_, dur?) := peelTrailingDuration rest (some ctx)
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.hexproof .you none))), false, ctx)
    if let some rest := sl.dropPrefixLow? "you have no maximum hand size" then
      let (_, dur?) := peelTrailingDuration ("x " ++ rest) (some ctx)
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.maxHandSize .you none))), false, ctx)
    if let some haveRest := sl.dropPrefixLow? "you may have " then
      let normalizedHave :=
        haveRest.replace " deal " " deals " |>.replace " connive" " connives" |>.replace " fight " " fights "
      if let some (inner, b, ctx1) := hooks.parseAtomic ctx normalizedHave then
        return some (.optional .you none inner .noop, b, ctx1)
    return none

  | _ => return none

private def predHasPlaneswalkerFold : ExprFold Bool := {
  shortCircuit := id
  skipObjectPred := fun
    | .hasType .planeswalker | .all _ | .any _ => false
    | _ => true
  onObjectPred := fun p acc => acc || p == .hasType .planeswalker
}

def predHasPlaneswalker (p : ObjectPred) : Bool :=
  predHasPlaneswalkerFold.foldObjectPred false p

/-- Subject-verb damage, fight, and connive clauses (Sections 15a0, 15a, 15b). -/
def parseSubjectDamageFight? (hooks : AtomicInstrHooks) (ctx : DiscourseCtx)
    (norm : String) (sl : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  -- 15a0. `"<slot0> each deal damage equal to their power to <rec>"`
  if let some (srcStr, tail) := sl.splitFirstLow? " each deal " then
    if let some afterEq := dropPrefixCI? tail "damage equal to their power to " then
      if let some slot0 := parseTargetSlot srcStr then
        let (idx0, ctx1) := ctx.pushTargetSlot slot0
        if let some (recObj, ctx2) := parseObjWithCtx ctx1 afterEq then
          let (v, ctx3) := ctx2.allocLoopVar
          let dealI := Instruction.damage (.fight (.stepObjects v) recObj true)
          return some (.forEach (.eachObject (.target idx0)) v dealI, true, ctx3)
        if let some (rec, ctx2) := parseRecipientWithCtx ctx1 afterEq then
          let (v, ctx3) := ctx2.allocLoopVar
          let dealI := Instruction.damage (.deal (.stepObjects v) rec (.objectStat .power (.stepObjects v)))
          return some (.forEach (.eachObject (.target idx0)) v dealI, true, ctx3)

  -- 15a. `"<src> deals <amt> damage [divided as you choose among ...] to <recipient> [and <amt2> damage to <rec2>]"`
  let dealsSl := if sl.startsWithLow "deals " then LowerSlice.of ("this permanent " ++ norm) else sl
  if let some (srcStr, tail) := dealsSl.splitFirstLow? " deals " then
    let tSl := LowerSlice.of tail
    if let some (firstDmg, secondDmg) := tSl.splitFirstLow? " and " then
      if (lower secondDmg).contains " damage to " then
        match hooks.parseAtomic ctx (srcStr ++ " deals " ++ firstDmg) with
        | some (i1, b1, c1) =>
          match hooks.parseAtomic c1 (srcStr ++ " deals " ++ secondDmg) with
          | some (i2, b2, c2) => return some (flattenInstrSeq #[i1, i2], b1 || b2, c2)
          | none => pure ()
        | none => pure ()
    if let some (amtStr, divPart) := tSl.splitFirstLow? " damage divided as you choose among " then
      match parseObjWithCtx ctx srcStr, parseValueWithCtx ctx amtStr, parseDividedMaxTargets? divPart with
      | some (src, ctx1), some amt, some (maxT, dom) =>
        let (_, ctx2) := ctx1.pushTargetSlot {
          domain := dom
          count := .between 1 maxT
          division? := some (.damage, amt)
        }
        return some (.damage (.deal src .allTargets amt { divided := true }), true, ctx2)
      | _, _, _ => pure ()
    if let some afterEq := tSl.dropPrefixLow? "damage equal to " then
      if let some (eqStr, recStr) := splitFirstUnquotedCI? afterEq " to " then
        match parseObjWithCtx ctx srcStr with
        | some (src, ctx1) =>
          let eqLow := lower eqStr
          let ctxForVal :=
            if eqLow.startsWith "that " then ctx1
            else { ctx1 with lastSubject? := some src }
          let ctxForRec := { ctx1 with lastSubject? := ctx.lastSubject? }
          if eqLow == "its power" && src != .this then
            if let some (recObj, ctx2) := parseObjWithCtx ctxForRec recStr then
              let isCreatureTarget : Bool :=
                match recObj with
                | .target slotIdx =>
                  match (ctx2.slots[slotIdx]?.map (·.domain) : Option TargetDomain) with
                  | some (.object _ pred) => !predHasPlaneswalker pred
                  | _ => false
                | _ => false
              if isCreatureTarget then
                return some (.damage (.fight src recObj true), true, ctx2)
          if let some amt := parseValueWithCtx ctxForVal eqStr then
            if let some (rec, ctx2) := parseRecipientWithCtx ctxForRec recStr then
              return some (.damage (.deal src rec amt), true, ctx2)
        | none => pure ()
    if let some afterDmgTo := tSl.dropPrefixLow? "damage to " then
      if let some (recStr, eqStr) := splitFirstUnquotedCI? afterDmgTo " equal to " then
        if let some (src, ctx1) := parseObjWithCtx ctx srcStr then
          let ctxForVal := { ctx1 with lastSubject? := some src }
          if let some amt := parseValueWithCtx ctxForVal eqStr then
            if let some (rec, ctx2) := parseRecipientWithCtx ctx1 recStr then
              return some (.damage (.deal src rec amt), true, ctx2)
    if let some (amtStr, recStr) := tSl.splitLastLow? " damage to " then
      let recLow := lower (cleanClause recStr)
      let isSelfDmgToAnaphor :=
        lower (cleanClause srcStr) == "it" &&
          (recLow == "that creature" || recLow == "that permanent" || recLow == "that planeswalker" ||
           recLow == "that target" || recLow == "it")
      let srcRes? :=
        if isSelfDmgToAnaphor then some (.this, ctx)
        else parseObjWithCtx ctx srcStr
      if let some (src, ctx1) := srcRes? then
        if let some amt := parseValueWithCtx ctx1 amtStr then
          if let some (rec, ctx2) := parseRecipientWithCtx ctx1 recStr then
            return some (.damage (.deal src rec amt), true, ctx2)

  -- 15b. `"<a> fights <b>"` / `"<obj> connives"`
  if let some (aStr, bStr) := sl.splitFirstLow? " fights " then
    if let some (aObj, ctx1) := parseObjWithCtx ctx aStr then
      if let some (bObj, ctx2) := parseObjWithCtx ctx1 bStr then
        return some (.damage (.fight aObj bObj false), true, ctx2)
  if let some connObjStr := (sl.dropSuffixLow? " connives").orElse (fun _ => sl.dropSuffixLow? " connive") then
    if let some (obj, ctx1) := parseObjWithCtx ctx connObjStr then
      return some (.player (.connive obj), true, ctx1)
  return none

/-- Subject-verb player action clauses (Section 15d):
protection, life total, reveals, draws, discards, mills, gains, loses, creates,
sacrifices, amasses, scries, surveils, shuffles. -/
def parseSubjectPlayerAction? (qp : QuotedAbilityParsers) (ctx : DiscourseCtx)
    (_norm : String) (sl : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some (whoStr, tail) := (sl.splitFirstLow? " has protection from ").orElse
      (fun _ => (sl.splitFirstLow? " gains protection from ").orElse
        (fun _ => sl.splitFirstLow? " gain protection from ")) then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      let ctx1p := { ctx1 with lastPlayer? := some who }
      let (qStr, dur?) := peelTrailingDuration tail (some ctx1p)
      if let some q := parseProtectionQuality? qStr then
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.protectionFrom { relation := .anyPlayer, pred := .matchesExpr who } q))), false, ctx1p)
  if let some (whoStr, tail) := (sl.splitFirstLow? "'s life total can't change").orElse
      (fun _ => sl.splitFirstLow? " life total can't change") then
    let (_, dur?) := peelTrailingDuration ("x " ++ tail) (some ctx)
    if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoStr then
      let dur :=
        match dropPrefixCI? tail.trimAscii.copy "until " with
        | some r =>
          match dropSuffixCI? r " next turn" with
          | some wS =>
            match parsePossessivePlayerWithCtx ctx1 wS with
            | some (p, _) => DurationExpr.untilNextTurnOf p
            | none => dur?.getD .untilEndOfTurn
          | none => dur?.getD .untilEndOfTurn
        | none => dur?.getD .untilEndOfTurn
      return some (.installEffect (.applyRule dur (.player (.lifeTotalCantChange { relation := .anyPlayer, pred := .matchesExpr who }))), false, ctx1)
  if let some (whoStr, tail) := (sl.splitFirstLow? " reveals ").orElse (fun _ => sl.splitFirstLow? " reveal ") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      let ctxR := { ctx1 with lastPlayer? := some who }
      let tLow := lower tail
      if tLow == "their hand" || tLow == "his or her hand" then
        return some (.player (.reveal who (.inZones (.handOf who) .anyObject)), false, ctxR)
      if let some eqPart := dropPrefixCI? tail "a number of cards from their hand equal to " then
        if let some cnt := parseValueWithCtx ctxR eqPart then
          return some (.player (.reveal who (.inZones (.handOf who) .anyObject) (some (.exact cnt))), true, ctxR)
      if let some (obj, ctx2) := parseObjWithCtx ctxR tail then
        return some (.player (.reveal who obj), true, { ctx2 with lastPlayer? := some who })
  if let some (whoStr, tail) := (sl.splitFirstLow? " each draw ").orElse
      (fun _ => (sl.splitFirstLow? " each draws ").orElse (fun _ => sl.splitFirstLow? " draws ")) then
    if lower tail == "an additional card" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        return some (.player (.drawCards who (.const 1)), false, ctx1)
    if let some nStr := (dropSuffixCI? tail " cards").orElse (fun _ => dropSuffixCI? tail " card") then
      let wl := lower whoStr
      if wl == "you and target opponent" || wl == "you and target player" then
        let pf := if wl.contains "opponent" then PlayerFilter.opponent else PlayerFilter.any
        let (idx, ctx1) := ctx.pushTargetSlot { domain := .player pf }
        if let some v := parseValueWithCtx ctx1 nStr then
          return some (.seq #[.player (.drawCards .you v), .player (.drawCards (.target idx) v)], true, ctx1)
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some v := parseValueWithCtx ctx1 nStr then
          return some (.player (.drawCards who v), true, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? " discards " then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      let tLow := lower tail
      if tLow == "their hand" || tLow == "his or her hand" then
        return some (.moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard {}, true, ctx1)
      let (t1, atRand) := match dropSuffixCI? tail " at random" with | some a => (a, true) | none => (tail, false)
      if let some nStr := (dropSuffixCI? t1 " cards").orElse (fun _ => dropSuffixCI? t1 " card") then
        if let some val := parseValueWithCtx ctx1 nStr then
          match who with
          | .matching rel pred =>
            let (v, ctx2) := ctx1.allocVar
            let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := .exact val, atRandom := atRand }
            let body := Instruction.moveZone (.inZones (.handOf (.stepPlayers v)) .anyObject) .graveyard .discard { choice? := some ch }
            return some (.forEach (.eachPlayer { relation := rel, pred }) v body, true, ctx2)
          | _ =>
            let ch : MoveChoiceSpec := { chooser := .player who, count := .exact val, atRandom := atRand }
            return some (.moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard { choice? := some ch }, true, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? " mills " then
    if let some nStr := (dropSuffixCI? tail " cards").orElse (fun _ => dropSuffixCI? tail " card") then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some v := parseValueWithCtx ctx1 nStr then
          return some (Instruction.mill v who, true, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? " gains " then
    if let some ctrlRest := dropPrefixCI? tail "control of " then
      let (objStr, dur?) := peelTrailingDuration ctrlRest (some ctx)
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some (obj, ctx2) := parseObjWithCtx ctx1 objStr then
          return some (.installEffect (.applyContinuous (dur?.getD .indefinite) obj (.gainControl who)), true, ctx2)
    if let some eqPart := dropPrefixCI? tail "life equal to " then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some v := parseValueWithCtx ctx1 eqPart then
          return some (.life (.gain who v), true, ctx1)
    if let some nStr := dropSuffixCI? tail " life" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some v := parseValueWithCtx ctx1 nStr then
          return some (.life (.gain who v), true, ctx1)
  if let some (whoStr, tail) := (sl.splitFirstLow? " loses ").orElse (fun _ => sl.splitFirstLow? " lose ") then
    if let some eqPart := dropPrefixCI? tail "life equal to " then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        match who with
        | .matching rel pred =>
          let eqLow := lower eqPart
          if eqLow.contains "that player" || eqLow.contains "they " || eqLow.contains "their " then
            let (v, ctx2) := ctx1.allocVar
            let ctxForVal := { ctx2 with lastPlayer? := some (.stepPlayers v) }
            if let some val := parseValueWithCtx ctxForVal eqPart then
              return some (.forEach (.eachPlayer { relation := rel, pred }) v (.life (.lose (.stepPlayers v) val)), true, ctx2)
        | _ => pure ()
        let ctxForVal := { ctx1 with lastPlayer? := some who }
        if let some v := parseValueWithCtx ctxForVal eqPart then
          return some (.life (.lose who v), true, ctx1)
    if let some nStr := dropSuffixCI? tail " life" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some v := parseValueWithCtx ctx1 nStr then
          return some (.life (.lose who v), true, ctx1)
  if let some (whoStr, tail) := (sl.splitFirstLow? " creates ").orElse (fun _ => sl.splitFirstLow? " create ") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some (spec, mods, ctx2) := parseTokenDesc? qp ctx1 tail parseObjWithCtx then
        return some (.create (.tokens who (.const 1) spec mods), true, ctx2)
      let tws := splitWordsRaw tail
      if tws.size >= 2 then
        if let some cnt := parseCountVal? tws[0]! then
          let descStr := String.intercalate " " (tws.extract 1 tws.size).toList
          if let some (spec, mods, ctx2) := parseTokenDesc? qp ctx1 descStr parseObjWithCtx then
            return some (.create (.tokens who cnt spec mods), true, ctx2)
  if let some (whoStr, tail0) := sl.splitFirstLow? " sacrifices " then
    let tail := (dropSuffixCI? tail0 " of their choice").getD tail0
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some basePart := (splitFirstUnquotedCI? tail " with the least power among ").map Prod.fst
          |>.orElse (fun _ => dropSuffixCI? tail " with the least power") then
        let bClean := ((dropPrefixCI? basePart "a ").orElse fun _ => dropPrefixCI? basePart "an ") |>.getD basePart
        if let some np := parseNounPhrase bClean then
          let pool := ObjectExpr.inZones .battlefield (.all #[np.filter.pred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }])
          let ch : MoveChoiceSpec := { chooser := .player who, count := .exact (.const 1), filter? := some np.filter.pred, extremeMetric? := some (false, .stat .power) }
          return some (.moveZone pool .graveyard .sacrifice { choice? := some ch }, true, ctx1)
      if let some basePart := (splitFirstUnquotedCI? tail " with the greatest mana value among ").map Prod.fst
          |>.orElse (fun _ => dropSuffixCI? tail " with the greatest mana value") then
        let bClean := ((dropPrefixCI? basePart "a ").orElse fun _ => dropPrefixCI? basePart "an ") |>.getD basePart
        if let some np := parseNounPhrase bClean then
          let pool := ObjectExpr.inZones .battlefield (.all #[np.filter.pred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }])
          let ch : MoveChoiceSpec := { chooser := .player who, count := .exact (.const 1), filter? := some np.filter.pred, extremeMetric? := some (true, .stat .manaValue) }
          return some (.moveZone pool .graveyard .sacrifice { choice? := some ch }, true, ctx1)
      let (cntR, predRaw) := (parseExprCountRange? tail).getD (.exact (.const 1), tail)
      let predClean := ((dropPrefixCI? predRaw "a ").orElse fun _ => dropPrefixCI? predRaw "an ") |>.getD predRaw
      if let some np := parseNounPhrase predClean then
        let stripCtrl : ObjectPred → ObjectPred
          | .controlledBy _ => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter fun | .controlledBy _ => false | _ => true)
          | other => other
        let basePred := stripCtrl np.filter.pred
        match who with
        | .matching rel pred =>
          let (v, ctx2) := ctx1.allocVar
          let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v) }])
          let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := cntR }
          return some (.forEach (.eachPlayer { relation := rel, pred }) v (.moveZone pool .graveyard .sacrifice { choice? := some ch }), true, ctx2)
        | _ =>
          let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }])
          let ch : MoveChoiceSpec := { chooser := .player who, count := cntR }
          return some (.moveZone pool .graveyard .sacrifice { choice? := some ch }, true, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? " amasses " then
    let tws := splitWordsRaw tail
    if tws.size >= 2 then
      let subW := (dropSuffixCI? tws[0]! "s").getD tws[0]!
      if let some sub := CardSubtype.ofOracle? subW then
        let amtStr := String.intercalate " " (tws.extract 1 tws.size).toList
        if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
          if let some v := parseValueWithCtx ctx1 amtStr then
            return some (.player (.amass who sub v), true, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? " scries " then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some v := parseValueWithCtx ctx1 tail then
        return some (.player (.scry who v), false, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? " surveils " then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some v := parseValueWithCtx ctx1 tail then
        return some (.player (.surveil who v), true, ctx1)
  if let some whoStr := sl.dropSuffixLow? " shuffles" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.player (.shuffle who), false, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? "'s life total becomes " then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some v := parseValueWithCtx ctx1 tail then
        return some (.life (.set who v), false, ctx1)
  if let some valStr := sl.dropPrefixLow? "your life total becomes " then
    if let some v := parseValueWithCtx ctx valStr then
      return some (.life (.set .you v), false, ctx)
  return none

end Mtg.Engine.Parser
