import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.KeywordGrammar
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.TokenEmblemGrammar
import Mtg.Engine.Card.Parser.RefObjDest
import Mtg.Engine.Card.Parser.RefObjValue

/-!
# Stage-4b Atomic Instruction Grammar — Damage, Life & Control (`AtomicInstr/DamageLife`)

Lead-verb (`"gain"`, `"exchange"`, `"lose"`, `"prevent"`, `"deals"`, `"you"`)
and subject-verb (`parseSubjectDamageFight?`) handlers for damage, life,
control, prevention, fight, and `"you ..."` instructions, plus
`predHasPlaneswalker`. Compiles in parallel with `AtomicInstr/PlayerAction`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

@[noinline] private def parseGainExchangeLoseLead? (ctx : DiscourseCtx)
    (sl : LowerSlice) (lead : String) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  match lead with
  | "gain" =>
    if let some ctrlRest := sl.dropPrefixLow? "gain control of " then
      let crLow := lower ctrlRest
      if crLow.endsWith " this turn" && (crLow.contains " who " || crLow.contains " that ") then
        if let some (obj, ctx1) := parseObjWithCtx ctx ctrlRest then
          let ctx2 := { ctx1 with lastSubject? := some obj, lastActionWasControl := true }
          return some (.installEffect (.applyContinuous .indefinite obj (.gainControl .you)), true, ctx2)
      let (objStr, dur?) := peelTrailingDuration ctrlRest (some ctx)
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        let ctx2 := { ctx1 with lastSubject? := some obj, lastActionWasControl := true }
        return some (.installEffect (.applyContinuous (dur?.getD .indefinite) obj (.gainControl .you)), true, ctx2)
    if let some rest := sl.dropPrefixLow? "gain " then
      if let some eqRest := dropPrefixCI? rest "life equal to " then
        for (pfx, sk) in #[("the power of ", StatKind.power), ("the toughness of ", .toughness), ("the mana value of ", .manaValue)] do
          if let some objStr := dropPrefixCI? eqRest pfx then
            if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
              return some (.life (.gain .you (.objectStat sk obj)), true, ctx1)
        if let some v := parseValueWithCtx ctx eqRest then
          return some (.life (.gain .you v), true, ctx)
      let lifeStr? :=
        (dropSuffixCI? rest " life").orElse fun _ =>
        ((dropSuffixCI? rest " life, rounded down").map (· ++ ", rounded down")).orElse fun _ =>
        (dropSuffixCI? rest " life, rounded up").map (· ++ ", rounded up")
      if let some (lifePart, eachPart) := splitFirstUnquotedCI? rest " life for each " then
        if let some baseV := parseValueWithCtx ctx lifePart then
          let mult :=
            if let some amongStr := dropPrefixCI? eachPart "card type among " then
              match parseObjWithCtx ctx amongStr with
              | some (obj, _) => ValueExpr.cardTypeCount obj
              | none => .const 1
            else if let some amongStr := dropPrefixCI? eachPart "color among " then
              match parseObjWithCtx ctx amongStr with
              | some (obj, _) => ValueExpr.colorCountAmong obj
              | none => .const 1
            else if let some objStr := (dropPrefixCI? eachPart "of ").bind (fun r => (dropSuffixCI? r "'s colors").orElse fun _ => dropSuffixCI? r " colors") then
              match parseObjWithCtx ctx objStr with
              | some (obj, _) => ValueExpr.colorCountAmong obj
              | none => .const 1
            else if let some v := parseStepWayCountValue? ctx eachPart then
              v
            else if let some np := parseNounPhrase eachPart then
              ValueExpr.aggregate .count .one (.inZones np.filter.zones np.filter.pred)
            else if let some v := parseValueWithCtx ctx eachPart then
              v
            else (parseValueWithCtx ctx ("for each " ++ eachPart)).getD (.const 1)
          let amt := if baseV == .const 1 then mult else .binary .mul baseV mult
          return some (.life (.gain .you amt), true, ctx)
      if let some nStr := lifeStr? then
        if let some v := parseValueWithCtx ctx nStr then
          return some (.life (.gain .you v), true, ctx)
    return none
  | "exchange" =>
    if let some whoStr := sl.dropPrefixLow? "exchange life totals with " then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        return some (.life (.exchangePlayers .you who), true, ctx1)
    if let some rest := sl.dropPrefixLow? "exchange " then
      if let some objStr := dropSuffixCI? rest " with an aura card in your hand" then
        if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
          return some (.permanent (.swapAuraWithHand obj), true, ctx1)
      if let some (lifePart, toughPart) := splitFirstUnquotedCI? rest " life total with " then
        if let some objStr := (dropSuffixCI? toughPart "'s toughness").orElse (fun _ => dropSuffixCI? toughPart " toughness") then
          match parsePossessivePlayerWithCtx ctx lifePart with
          | some (who, ctx1) =>
            match parseObjWithCtx ctx1 objStr with
            | some (obj, ctx2) =>
              return some (.life (.exchangeWithToughness who obj), false, ctx2)
            | none => pure ()
          | none => pure ()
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
  | _ => return none

@[noinline] private def parsePreventLead? (ctx : DiscourseCtx)
    (sl : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  -- `Angel of Salvation`: `"prevent the next N damage that would be dealt [this turn] to any number of targets, divided as you choose [until end of turn]"`
  if let some nextRest := sl.dropPrefixLow? "prevent the next " then
    if let some (amtStr, afterDmg) := splitFirstCI? nextRest " damage that would be dealt " then
      let afterClean0 := ((dropPrefixCI? afterDmg "this turn ").orElse (fun _ => dropPrefixCI? afterDmg "until end of turn ")).getD afterDmg
      let afterClean := ((dropSuffixCI? afterClean0 " until end of turn").orElse (fun _ => dropSuffixCI? afterClean0 " this turn")).getD afterClean0
      if lower (cleanClause afterClean) == "to any number of targets, divided as you choose" then
        if let some amt := parseValueWithCtx ctx amtStr then
          let (idx, ctx1) := ctx.pushTargetSlot {
            domain := .anyTarget .any
            count := .anyNumber
            division? := some (.preventDamage, amt)
          }
          return some (.installEffect (.applyReplacement .untilEndOfTurn (.preventDividedDamage idx)), false, ctx1)
  -- `Surge of Salvation`: `"prevent all damage that <srcPred> would deal to <dstPred> this turn"`
  if let some dmgRest := sl.dropPrefixLow? "prevent all damage that " then
    if let some (srcRaw, dstRaw0) := splitFirstUnquotedCI? dmgRest " would deal to " then
      let (dstStr, dur?) := peelTrailingDuration dstRaw0 (some ctx)
      let dur := dur?.getD .untilEndOfTurn
      let srcPred? : Option ObjectPred := Id.run do
        if let some preSrc := (dropSuffixCI? srcRaw " sources").orElse (fun _ => dropSuffixCI? srcRaw " source") then
          if let some (c1s, c2s) := (splitFirstUnquotedCI? preSrc " and/or ").orElse (fun _ => splitFirstUnquotedCI? preSrc " or ") then
            match parseColorWord? (cleanClause c1s), parseColorWord? (cleanClause c2s) with
            | some c1, some c2 => return some (.any #[.hasColor (.literal c1), .hasColor (.literal c2)])
            | _, _ => pure ()
          if let some c1 := parseColorWord? (cleanClause preSrc) then
            return some (.hasColor (.literal c1))
        return (parseNounPhrase srcRaw).map (·.filter.pred)
      if let (some sp, some dstNp) := (srcPred?, parseNounPhrase dstStr) then
        return some (.installEffect (.applyReplacement dur
          (.preventDamage (.matching { zones := .battlefield, pred := dstNp.filter.pred }) none (some sp) false none none false true)), false, ctx)
  -- `Dromoka's Command`: `"prevent all damage target instant or sorcery spell would deal this turn"`
  if let some dmgRest := sl.dropPrefixLow? "prevent all damage " then
    if let some tgtStr := (dropSuffixCI? dmgRest " would deal this turn").orElse
        (fun _ => dropSuffixCI? dmgRest " would deal until end of turn") then
      if (lower tgtStr).contains "target " then
        if let some (.target idx, ctx1) := parseObjWithCtx ctx tgtStr then
          return some (.installEffect (.applyReplacement .untilEndOfTurn
            (.preventDamageFrom (.sameAs (.target idx)) false false)), false, ctx1)
  if let some byRest := (sl.dropPrefixLow? "prevent all combat damage that would be dealt this turn by ").orElse
      (fun _ => (sl.dropPrefixLow? "prevent all combat damage that would be dealt until end of turn by ").orElse
        (fun _ => sl.dropPrefixLow? "prevent all combat damage that would be dealt by ")) then
    let (srcStr, dur?) := peelTrailingDuration byRest (some ctx)
    if (lower srcStr).contains "target " then
      if let some (.target idx, ctx1) := parseObjWithCtx ctx srcStr then
        return some (.installEffect (.applyReplacement (dur?.getD .untilEndOfTurn)
          (.preventDamageFrom (.sameAs (.target idx)) true)), false, ctx1)
    if let some np := parseNounPhrase srcStr then
      let sp := np.filter.pred
      return some (.installEffect (.applyReplacement (dur?.getD .untilEndOfTurn)
        (.all #[.preventDamage (.matching { zones := .battlefield, pred := .anyObject }) none (some sp) true,
                .preventDamageToPlayer .any none true (some sp)])), false, ctx)
    -- `Moonmist`: `"creatures other than Werewolves and Wolves"` -> `all #[hasType .creature, not (hasSubtype .werewolf), not (hasSubtype .wolf)]`
    if let some (baseStr, excStr) := splitFirstUnquotedCI? srcStr " other than " then
      if let some baseNp := parseNounPhrase baseStr then
        let excParts := splitTopLevelList excStr
        let excSubs := excParts.filterMap fun p => CardSubtype.ofOracle? (cleanClause p)
        if !excSubs.isEmpty && excSubs.size == excParts.size then
          let baseAtoms := match baseNp.filter.pred with | .all ps => ps | p => #[p]
          let negAtoms := excSubs.map fun sub => ObjectPred.not (.hasSubtype (.literal sub))
          let sp := ObjectPred.andAll (rankObjectPreds (baseAtoms ++ negAtoms))
          return some (.installEffect (.applyReplacement (dur?.getD .untilEndOfTurn)
            (.all #[.preventDamage (.matching { zones := .battlefield, pred := .anyObject }) none (some sp) true,
                    .preventDamageToPlayer .any none true (some sp)])), false, ctx)
  if let some byRest := (sl.dropPrefixLow? "prevent all damage that would be dealt this turn by ").orElse
      (fun _ => (sl.dropPrefixLow? "prevent all damage that would be dealt until end of turn by ").orElse
        (fun _ => sl.dropPrefixLow? "prevent all damage that would be dealt by ")) then
    let (srcStr, dur?) := peelTrailingDuration byRest (some ctx)
    if (lower srcStr).contains "target " then
      if let some (.target idx, ctx1) := parseObjWithCtx ctx srcStr then
        return some (.installEffect (.applyReplacement (dur?.getD .untilEndOfTurn)
          (.preventDamageFrom (.sameAs (.target idx)) false false)), false, ctx1)
    if let some np := parseNounPhrase srcStr then
      let sp := np.filter.pred
      return some (.installEffect (.applyReplacement (dur?.getD .untilEndOfTurn)
        (.all #[.preventDamage (.matching { zones := .battlefield, pred := .anyObject }) none (some sp) false,
                .preventDamageToPlayer .any none false (some sp)])), false, ctx)
  if sl.low == "prevent all combat damage that would be dealt this turn" ||
      sl.low == "prevent all combat damage that would be dealt until end of turn" then
    return some (.installEffect (.applyReplacement .untilEndOfTurn
      (.all #[.preventDamage (.matching { zones := .battlefield, pred := .anyObject }) none none true,
              .preventDamageToPlayer .any none true])), false, ctx)
  if let some rest := sl.dropPrefixLow? "prevent all combat damage that would be dealt to and dealt by " then
    let (whoStr, dur?) := peelTrailingDuration rest (some ctx)
    let dur := dur?.getD .untilEndOfTurn
    if DiscourseCtx.isSelfPhrase whoStr then
      return some (.installEffect (.applyReplacement dur
        (.all #[
          .preventDamage .self none none true none none false true,
          .preventDamage (.matching { zones := .battlefield, pred := .anyObject }) none (some (.sameAs .this)) true,
          .preventDamageToPlayer .any none true (some (.sameAs .this))
        ])), false, ctx)
    else if let some (obj, ctx1) := parseObjWithCtx ctx whoStr then
      let ref? : Option ObjectRef :=
        match obj with
        | .this => some .this
        | .target idx => some (.target idx)
        | .triggerSubject => some .triggerSubject
        | .attachedHost => some .attachedHost
        | .stepObjects v => some (.stepVar v)
        | _ => none
      if let some ref := ref? then
        let subj : StaticSubject :=
          if ref == .this then .self else .matching { zones := .battlefield, pred := .sameAs ref }
        return some (.installEffect (.applyReplacement dur
          (.all #[
            .preventDamage subj none none true none none false true,
            .preventDamage (.matching { zones := .battlefield, pred := .anyObject }) none (some (.sameAs ref)) true,
            .preventDamageToPlayer .any none true (some (.sameAs ref))
          ])), false, ctx1)
  if let some (rest0, combatOnly) :=
      ((sl.dropPrefixLow? "prevent all combat damage that would be dealt to ").map (·, true)).orElse
        (fun _ => (sl.dropPrefixLow? "prevent all damage that would be dealt to ").map (·, false)) then
    -- Peel optional trailing duration and `" by <srcPred>"` (e.g. *Eerie Interference*:
    -- `"to you and creatures you control this turn by creatures"` or `"... by creatures until end of turn"`).
    let (rest0NoDur, durTrail?) := peelTrailingDuration rest0 (some ctx)
    let (rest, srcPred?) : String × Option ObjectPred :=
      match splitLastUnquotedCI? rest0NoDur " by " with
      | some (pre, srcStr) =>
        match parseNounPhrase srcStr with
        | some srcNp => (pre, some srcNp.filter.pred)
        | none => (rest0NoDur, none)
      | none => (rest0NoDur, none)
    let (whoStr, durPre?) := peelTrailingDuration rest (some ctx)
    let dur := durTrail?.orElse (fun _ => durPre?) |>.getD .untilEndOfTurn
    if lower whoStr == "you" then
      return some (.installEffect (.applyReplacement dur (.preventDamageToPlayer .you none combatOnly srcPred?)), false, ctx)
    if let some (pStr, objStr) := splitFirstUnquotedCI? whoStr " and " then
      let pf? : Option PlayerFilter :=
        if lower pStr == "you" then some .you else parsePlayerFilter? pStr
      if let some pf := pf? then
        if let some np := parseNounPhrase objStr then
          return some (.installEffect (.applyReplacement dur
            (.all #[.preventDamageToPlayer pf none combatOnly srcPred?,
                    .preventDamage (.matching { zones := .battlefield, pred := np.filter.pred }) none srcPred? combatOnly none none false true])), false, ctx)
    if let some pf := parsePlayerFilter? whoStr then
      return some (.installEffect (.applyReplacement dur (.preventDamageToPlayer pf none combatOnly srcPred?)), false, ctx)
    if DiscourseCtx.isSelfPhrase whoStr then
      return some (.installEffect (.applyReplacement dur (.preventDamage .self none srcPred? combatOnly none none false true)), false, ctx)
    if let some np := parseNounPhrase whoStr then
      return some (.installEffect (.applyReplacement dur (.preventDamage (.matching { zones := .battlefield, pred := np.filter.pred }) none srcPred? combatOnly none none false true)), false, ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx whoStr then
      let subj : StaticSubject :=
        match obj with
        | .this => .self
        | .target k => .matching { zones := .battlefield, pred := .sameAs (.target k) }
        | .inZones zs pred => .matching { zones := zs, pred }
        | _ => .self
      return some (.installEffect (.applyReplacement dur (.preventDamage subj none srcPred? combatOnly none none false true)), false, ctx1)
    return none
  if let some rest := sl.dropPrefixLow? "prevent all damage that would be dealt by " then
    let (subjStr, dur?) := peelTrailingDuration rest (some ctx)
    if !DiscourseCtx.isSelfPhrase subjStr && !(lower subjStr).contains "target " then
      if let some np := parseNounPhrase subjStr then
        if np.quantifier == .plural || np.quantifier == .each then
          let sp := np.filter.pred
          return some (.installEffect (.applyReplacement (dur?.getD .untilEndOfTurn)
            (.all #[.preventDamage (.matching { zones := .battlefield, pred := .anyObject }) none (some sp) false,
                    .preventDamageToPlayer .any none false (some sp)])), false, ctx)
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
        return some (.installEffect (.applyReplacement (dur?.getD .untilEndOfTurn) (.preventDamage subj (some amt))), false, ctxOut)
  return none

@[noinline] private def parseYouActionLead? (qp : QuotedAbilityParsers) (hooks : AtomicInstrHooks)
    (ctx : DiscourseCtx) (sl : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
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
  if let some rest := sl.dropPrefixLow? "you fateseal " then
    if let some res := hooks.parseAtomic ctx ("fateseal " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you time travel " then
    if let some res := hooks.parseAtomic ctx ("time travel " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you learn " then
    if let some res := hooks.parseAtomic ctx ("learn " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you bolster " then
    if let some res := hooks.parseAtomic ctx ("bolster " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you copy " then
    if let some res := hooks.parseAtomic ctx ("copy " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you return " then
    if let some res := hooks.parseAtomic ctx ("return " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you add " then
    if let some res := hooks.parseAtomic ctx ("add " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you exile " then
    if let some res := hooks.parseAtomic ctx ("exile " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you destroy " then
    if let some res := hooks.parseAtomic ctx ("destroy " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you untap " then
    if let some res := hooks.parseAtomic ctx ("untap " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you tap " then
    if let some res := hooks.parseAtomic ctx ("tap " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you discard " then
    if let some res := hooks.parseAtomic ctx ("discard " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you gain " then
    if let some eqPart := dropPrefixCI? rest "life and draw cards equal to " then
      if let some v := parseValueWithCtx ctx eqPart then
        return some (.seq #[.life (.gain .you v), .player (.drawCards .you v)], true, ctx)
    if let some (lifePart, eachPart) := splitFirstUnquotedCI? rest " life for each " then
      if let some baseV := parseValueWithCtx ctx lifePart then
        let mult :=
          if let some amongStr := dropPrefixCI? eachPart "card type among " then
            match parseObjWithCtx ctx amongStr with
            | some (obj, _) => ValueExpr.cardTypeCount obj
            | none => .const 1
          else if let some amongStr := dropPrefixCI? eachPart "color among " then
            match parseObjWithCtx ctx amongStr with
            | some (obj, _) => ValueExpr.colorCountAmong obj
            | none => .const 1
          else if let some objStr := (dropPrefixCI? eachPart "of ").bind (fun r => (dropSuffixCI? r "'s colors").orElse fun _ => dropSuffixCI? r " colors") then
            match parseObjWithCtx ctx objStr with
            | some (obj, _) => ValueExpr.colorCountAmong obj
            | none => .const 1
          else if let some v := parseStepWayCountValue? ctx eachPart then
            v
          else if lower eachPart == "of those creatures" || lower eachPart == "of those permanents" || lower eachPart == "of them" then
            match ctx.lastSubject? with
            | some obj => ValueExpr.aggregate .count .one obj
            | none =>
              match ctx.lastActionVar? with
              | some v => ValueExpr.aggregate .count .one (.stepObjects v)
              | none => .const 1
          else if let some np := parseNounPhrase eachPart then
            ValueExpr.aggregate .count .one (.inZones np.filter.zones np.filter.pred)
          else if let some v := parseValueWithCtx ctx eachPart then
            v
          else (parseValueWithCtx ctx ("for each " ++ eachPart)).getD (.const 1)
        let amt := if baseV == .const 1 then mult else .binary .mul baseV mult
        return some (.life (.gain .you amt), true, ctx)
    if let some eqPart := dropPrefixCI? rest "life equal to " then
      for (pfx, sk) in #[("the power of ", StatKind.power), ("the toughness of ", .toughness), ("the mana value of ", .manaValue)] do
        if let some objStr := dropPrefixCI? eqPart pfx then
          if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
            return some (.life (.gain .you (.objectStat sk obj)), true, ctx1)
      if let some v := parseValueWithCtx ctx eqPart then
        return some (.life (.gain .you v), true, ctx)
    let lifeStr? :=
      (dropSuffixCI? rest " life").orElse fun _ =>
      ((dropSuffixCI? rest " life, rounded down").map (· ++ ", rounded down")).orElse fun _ =>
      (dropSuffixCI? rest " life, rounded up").map (· ++ ", rounded up")
    if let some nStr := lifeStr? then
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
            if let some v := parseStepWayCountValue? ctx eachPart then
              v
            else if let some np := parseNounPhrase eachPart then
              ValueExpr.aggregate .count .one (.inZones np.filter.zones np.filter.pred)
            else if let some v := parseValueWithCtx ctx eachPart then
              v
            else (parseValueWithCtx ctx ("for each " ++ eachPart)).getD (.const 1)
        let amt := if baseV == .const 1 then mult else .binary .mul baseV mult
        return some (.life (.lose .you amt), true, ctx)
    if let some eqPart := dropPrefixCI? rest "life equal to " then
      if let some v := parseValueWithCtx ctx eqPart then
        return some (.life (.lose .you v), true, ctx)
    if let some nStr := dropSuffixCI? rest " life" then
      if let some v := parseValueWithCtx ctx nStr then
        return some (.life (.lose .you v), true, ctx)
    if (lower rest).contains " life" then
      if let some v := parseValueWithCtx ctx rest then
        return some (.life (.lose .you v), true, ctx)
  if let some rest := sl.dropPrefixLow? "you mill " then
    if let some res := hooks.parseAtomic ctx ("mill " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you sacrifice " then
    if let some res := hooks.parseAtomic ctx ("sacrifice " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you earthbend " then
    if let some res := hooks.parseAtomic ctx ("earthbend " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you airbend " then
    if let some res := hooks.parseAtomic ctx ("airbend " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you draw " then
    let rSl := LowerSlice.of rest
    if let some eqPart := rSl.dropPrefixLow? "cards and lose life equal to " then
      if let some v := parseValueWithCtx ctx eqPart then
        return some (.seq #[.player (.drawCards .you v), .life (.lose .you v)], true, ctx)
    if let some eqPart := rSl.dropPrefixLow? "cards and gain life equal to " then
      if let some v := parseValueWithCtx ctx eqPart then
        return some (.seq #[.player (.drawCards .you v), .life (.gain .you v)], true, ctx)
    for (sep, isGain) in #[
        (" cards and gain ", true), (" card and gain ", true),
        (" cards and lose ", false), (" card and lose ", false)
      ] do
      if let some (cntStr, lifeTail) := rSl.splitFirstLow? sep then
        let lifeStr? :=
          (dropSuffixCI? lifeTail " life").orElse fun _ =>
          ((dropSuffixCI? lifeTail " life, rounded down").map (· ++ ", rounded down")).orElse fun _ =>
          (dropSuffixCI? lifeTail " life, rounded up").map (· ++ ", rounded up")
        if let some lifeStr := lifeStr? then
          match parseValueWithCtx ctx cntStr, parseValueWithCtx ctx lifeStr with
          | some dv, some lv =>
            let lifeI := if isGain then Instruction.life (.gain .you lv) else .life (.lose .you lv)
            return some (.seq #[.player (.drawCards .you dv), lifeI], true, ctx)
          | _, _ => pure ()
    if let some res := hooks.parseAtomic ctx ("draw " ++ rest) then return some res
  if let some rest := sl.dropPrefixLow? "you get " then
    if let some emb := parseEmblemSpec? qp rest then
      return some (.create (.emblem .you emb), false, ctx)
  if sl.low == "you flip a coin" then
    return some (.player (.flipCoin .you (.const 1)), true, ctx)
  if let some rest := sl.dropPrefixLow? "you flip " then
    if let some res := hooks.parseAtomic ctx ("flip " ++ rest) then return some res
  return none

@[noinline] private def parseYouRuleLead? (hooks : AtomicInstrHooks)
    (ctx : DiscourseCtx) (norm : String) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some rest := (sl.dropPrefixLow? "you control ").orElse (fun _ => sl.dropPrefixLow? "you gain control of ") then
    let (ctrlCore, dur?) := peelTrailingDuration rest (some ctx)
    if let some whoStr := dropSuffixCI? ctrlCore " during their next combat phase" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        return some (.installEffect (.applyRule (dur?.getD (.untilNextTurnOf who)) (.player (.controlPlayer { relation := .anyPlayer, pred := .matchesExpr who } true))), false, { ctx1 with lastPlayer? := some who })
    if let some whoStr := (dropSuffixCI? ctrlCore " during their next turn").orElse
        (fun _ => dropSuffixCI? ctrlCore " during that player's next turn") then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        return some (.installEffect (.applyRule (dur?.getD (.untilNextTurnOf who)) (.player (.controlPlayer { relation := .anyPlayer, pred := .matchesExpr who }))), false, { ctx1 with lastPlayer? := some who })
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
    if let some anyRest := dropPrefixCI? rest "any number of " then
      let aLow := lower (cleanClause anyRest)
      if aLow == "other spells and/or abilities" || aLow == "other spells or abilities" then
        return some (.stack (.chooseNewTargets
          (.inZones .stack (.all #[.otherThan .this, .any #[.isKind .spell, .isKind .stackAbility]])) true none), false, ctx)
      if let some (obj, ctx1) := parseObjWithCtx ctx anyRest then
        return some (.stack (.chooseNewTargets obj true), false, ctx1)
    if let some (obj, ctx1) := parseObjWithCtx ctx rest then
      return some (.stack (.chooseNewTargets obj true), false, ctx1)
  if sl.low == "you may cast spells from your graveyard this turn" ||
      sl.low == "you may cast spells from your graveyard until end of turn" ||
      sl.low == "you may cast spells from your graveyard" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.play (.mayPlayFrom .you .graveyard .anyObject (landsAllowed := false)))), false, ctx)
  if let some (obj, perm, ctx1) := parseGrantPlayPermClause? ctx norm then
    return some (.stack (.mayCastOrPlay obj perm), false, ctx1)
  if let some rest := (sl.dropPrefixLow? "you have protection from ").orElse
      (fun _ => (sl.dropPrefixLow? "you has protection from ").orElse
        (fun _ => sl.dropPrefixLow? "you gain protection from ")) then
    let (qStr, dur?) := peelTrailingDuration rest (some ctx)
    if let some q := parseProtectionQuality? qStr then
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.protectionFrom .you q))), false, ctx)
  if let some rest := (sl.dropPrefixLow? "you have hexproof from ").orElse
      (fun _ => sl.dropPrefixLow? "you gain hexproof from ") then
    let (qStr, dur?) := peelTrailingDuration rest (some ctx)
    if let some q := parseQualityFilter? qStr then
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.hexproof .you (some q)))), false, ctx)
  if let some rest := (sl.dropPrefixLow? "you have hexproof").orElse
      (fun _ => sl.dropPrefixLow? "you gain hexproof") then
    let (_, dur?) := peelTrailingDuration rest (some ctx)
    return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.hexproof .you none))), false, ctx)
  if let some rest := sl.dropPrefixLow? "you and permanents you control gain hexproof from " then
    let (qRaw, dur?) := peelTrailingDuration rest (some ctx)
    let dur := dur?.getD .untilEndOfTurn
    if let some (q1Str, q2Str) := splitFirstUnquotedCI? qRaw " and from " then
      match parseQualityFilter? q1Str, parseQualityFilter? q2Str with
      | some q1, some q2 =>
        return some (.seq #[
          .installEffect (.applyRule dur (.player (.hexproof .you (some q1)))),
          .installEffect (.applyRule dur (.player (.hexproof .you (some q2)))),
          .installEffect (.applyContinuous dur (.inZones .battlefield (.controlledBy .you))
            (.grantKeywords #[.hexproof (some q1), .hexproof (some q2)]))
        ], false, ctx)
      | _, _ => pure ()
    if let some q := parseQualityFilter? qRaw then
      return some (.seq #[
        .installEffect (.applyRule dur (.player (.hexproof .you (some q)))),
        .installEffect (.applyContinuous dur (.inZones .battlefield (.controlledBy .you))
          (.grantKeywords #[.hexproof (some q)]))
      ], false, ctx)
  if let some rest := sl.dropPrefixLow? "you and permanents you control gain hexproof" then
    let (core, dur?) := peelTrailingDuration ("x " ++ rest) (some ctx)
    if cleanClause core == "x" then
      let dur := dur?.getD .untilEndOfTurn
      return some (.seq #[
        .installEffect (.applyRule dur (.player (.hexproof .you none))),
        .installEffect (.applyContinuous dur (.inZones .battlefield (.controlledBy .you))
          (.grantKeywords #[.hexproof none]))
      ], false, ctx)
  if sl.low == "you can't lose life this turn, you can't lose the game this turn, and your opponents can't win the game this turn" ||
      sl.low == "you can't lose life, you can't lose the game, and your opponents can't win the game until end of turn" ||
      sl.low == "you can't lose life, you can't lose the game, and your opponents can't win the game this turn" then
    return some (.installEffect (.applyRule .untilEndOfTurn
      (.all #[.player (.cantLoseLife .you), .player (.cantLoseGame .you), .player (.cantWinGame .opponent)])), false, ctx)
  if sl.low == "you can't lose the game this turn and your opponents can't win the game this turn" then
    return some (.seq #[
      .installEffect (.applyRule .untilEndOfTurn (.player (.cantLoseGame .you))),
      .installEffect (.applyRule .untilEndOfTurn (.player (.cantWinGame .opponent)))
    ], false, ctx)
  if let some rest := sl.dropPrefixLow? "you can't lose the game" then
    let (core, dur?) := peelTrailingDuration ("x " ++ rest) (some ctx)
    if cleanClause core == "x" then
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.cantLoseGame .you))), false, ctx)
  if let some rest := sl.dropPrefixLow? "you have no maximum hand size" then
    let (_, dur?) := peelTrailingDuration ("x " ++ rest) (some ctx)
    return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.maxHandSize .you none))), false, ctx)
  if let some haveRest := sl.dropPrefixLow? "you may have " then
    let normalizedHave :=
      haveRest.replace " deal " " deals " |>.replace " connive" " connives"
        |>.replace " fight " " fights " |>.replace " become " " becomes "
        |>.replace " gain control of " " gains control of "
        |>.replace " lose " " loses " |>.replace " gain " " gains "
        |>.replace " draw " " draws " |>.replace " shuffle" " shuffles"
    if let some (inner, b, ctx1) := hooks.parseAtomic ctx normalizedHave then
      return some (.optional .you none inner .noop, b, ctx1)
  return none

/-- Lead-verb dispatcher for `"gain"` (control + life), `"exchange"`, `"lose"`,
`"prevent"`, `"deals"`, and `"you"` clauses. -/
def parseDamageLifeLead? (qp : QuotedAbilityParsers) (hooks : AtomicInstrHooks)
    (ctx : DiscourseCtx) (norm : String) (sl : LowerSlice) (lead : String) :
    Option (Instruction × Bool × DiscourseCtx) :=
  match lead with
  | "gain" | "exchange" | "lose" => parseGainExchangeLoseLead? ctx sl lead
  | "prevent" => parsePreventLead? ctx sl
  | "deals" => hooks.parseAtomic ctx ("this permanent " ++ norm)
  | "have" =>
    match sl.dropPrefixLow? "have " with
    | some haveRest =>
      let normalizedHave :=
        haveRest.replace " deal " " deals " |>.replace " connive" " connives"
          |>.replace " fight " " fights " |>.replace " become " " becomes "
          |>.replace " gain control of " " gains control of "
          |>.replace " lose " " loses " |>.replace " gain " " gains "
          |>.replace " draw " " draws "
      hooks.parseAtomic ctx normalizedHave
    | none => none
  | "you" => (parseYouActionLead? qp hooks ctx sl).orElse fun _ => parseYouRuleLead? hooks ctx norm sl
  | _ => none

private def predHasPlaneswalkerFold : ExprFold Bool := {
  shortCircuit := id
  skipObjectPred := fun
    | .hasType .planeswalker | .all _ | .any _ => false
    | _ => true
  onObjectPred := fun p acc => acc || p == .hasType .planeswalker
}

def predHasPlaneswalker (p : ObjectPred) : Bool :=
  predHasPlaneswalkerFold.foldObjectPred false p

@[noinline] private def parseSubjectDealsDividedAndEq? (hooks : AtomicInstrHooks) (ctx : DiscourseCtx)
    (srcStr : String) (tSl : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some (firstDmg, secondDmg) := tSl.splitFirstLow? " and " then
    if (lower secondDmg).contains " damage to " then
      match hooks.parseAtomic ctx (srcStr ++ " deals " ++ firstDmg) with
      | some (i1, b1, c1) =>
        let srcStr2 :=
          if lower (cleanClause srcStr) == "it" then
            match i1 with
            | .damage (.deal .this ..) => "this permanent"
            | _ => srcStr
          else srcStr
        match hooks.parseAtomic c1 (srcStr2 ++ " deals " ++ secondDmg) with
        | some (i2, b2, c2) => return some (flattenInstrSeq #[i1, i2], b1 || b2, c2)
        | none => pure ()
      | none => pure ()
  if let some (amtStr, divPart) := tSl.splitFirstLow? " damage divided evenly, rounded down, among " then
    match parseObjWithCtx ctx srcStr, parseValueWithCtx ctx amtStr, parseDividedMaxTargets? divPart with
    | some (src, ctx1), some amt, some (maxT, dom) =>
      let (_, ctx2) := ctx1.pushTargetSlot {
        domain := dom
        count := if maxT == 0 then .anyNumber else .between 1 maxT
      }
      return some (.damage (.deal src .allTargets amt { dividedEvenly := true }), true, ctx2)
    | _, _, _ => pure ()
  if let some (amtStr, divPart0) := tSl.splitFirstLow? " damage divided as you choose among " then
    let (divPart, whereXVal?) : String × Option ValueExpr :=
      match splitFirstUnquotedCI? divPart0 ", where x is " with
      | some (dPre, xStr) => (dPre, parseValueWithCtx ctx xStr)
      | none => (divPart0, none)
    let amt? : Option ValueExpr :=
      match whereXVal? with
      | some xv => if lower (cleanClause amtStr) == "x" then some xv else parseValueWithCtx ctx amtStr
      | none => parseValueWithCtx ctx amtStr
    match parseObjWithCtx ctx srcStr, amt?, parseDividedMaxTargets? divPart with
    | some (src, ctx1), some amt, some (maxT, dom) =>
      let (_, ctx2) := ctx1.pushTargetSlot {
        domain := dom
        count := if maxT == 0 then .anyNumber else .between 1 maxT
        division? := some (.damage, amt)
      }
      return some (.damage (.deal src .allTargets amt { divided := true }), true, ctx2)
    | _, _, _ => pure ()
  if let some afterEq := tSl.dropPrefixLow? "damage equal to " then
    if let some (eqStr, divPart) := splitFirstUnquotedCI? afterEq " divided as you choose among " then
      match parseObjWithCtx ctx srcStr, parseValueWithCtx ctx eqStr, parseDividedMaxTargets? divPart with
      | some (src, ctx1), some amt, some (maxT, dom) =>
        let (_, ctx2) := ctx1.pushTargetSlot {
          domain := dom
          count := if maxT == 0 then .anyNumber else .between 1 maxT
          division? := some (.damage, amt)
        }
        return some (.damage (.deal src .allTargets amt { divided := true }), true, ctx2)
      | _, _, _ => pure ()
    if let some (eqStr, recStr) := splitFirstUnquotedCI? afterEq " to " then
      match parseObjWithCtx ctx srcStr with
      | some (src, ctx1) =>
        let eqLow := lower eqStr
        let ctxForVal :=
          if eqLow.startsWith "that " then ctx1
          else { ctx1 with lastSubject? := some src }
        let recLow := lower (cleanClause recStr)
        let ctxForRec :=
          if recLow == "its controller" || recLow == "its owner" then
            { ctx1 with lastSubject? := some src }
          else { ctx1 with lastSubject? := ctx.lastSubject? }
        let itIsThis : Bool :=
          src != .this && lower (cleanClause recStr) == "it" &&
            (ctx.lastSubject?.isNone || ctx.lastSubject? == some src)
        if eqLow == "its power" && src != .this && !itIsThis then
          if let some (recObj, ctx2) := parseObjWithCtx ctxForRec recStr then
            let isCreatureTarget : Bool :=
              match recObj with
              | .target slotIdx =>
                match (ctx2.slots[slotIdx]?.map (·.domain) : Option TargetDomain) with
                | some (.object _ pred) => !predHasPlaneswalker pred
                | _ => false
              | _ => false
            if isCreatureTarget || recObj == .triggerSubject then
              if (lower (cleanClause srcStr)).startsWith "each " then
                let (v, ctx3) := ctx2.allocLoopVar
                return some (.forEach (.eachObject src) v (.damage (.fight (.stepObjects v) recObj true)), true, ctx3)
              return some (.damage (.fight src recObj true), true, ctx2)
        if let some amt := parseValueWithCtx ctxForVal eqStr then
          if lower (cleanClause recStr) == "itself" then
            return some (.damage (.deal src (.objects src) amt), true, { ctx1 with lastSubject? := some src })
          if itIsThis then
            return some (.damage (.deal src (.objects .this) amt), true, { ctx1 with lastSubject? := some src })
          if lower (cleanClause recStr) == "any other target" then
            match src with
            | .target srcIdx =>
              let (recIdx, ctx2) := ctxForRec.pushTargetSlot { domain := .anyTarget (.otherThan (.target srcIdx)) }
              let ctx3 := {
                ctx2 with
                crossConstraints := ctx2.crossConstraints.push { slots := #[srcIdx, recIdx], relation := .distinct }
                lastSubject? := some src
              }
              return some (.damage (.deal src (.targetSlot recIdx) amt), true, ctx3)
            | _ => pure ()
          if let some (rec, ctx2) := parseRecipientWithCtx ctxForRec recStr then
            let ctxOut := match rec with | .players p => if p != .you then { ctx2 with lastPlayer? := some p } else ctx2 | _ => ctx2
            let ctxOut := if src != .this then { ctxOut with lastSubject? := some src } else ctxOut
            return some (.damage (.deal src rec amt), true, ctxOut)
      | none => pure ()
  return none

@[noinline] private def parseSubjectDealsDirect? (ctx : DiscourseCtx)
    (srcStr : String) (tSl : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  -- `Cone of Flame`: `"<a1> damage to any target, <a2> damage to another target, and <a3> damage to a third target"`
  -- (and canonical `"<a1> damage to any target and <a2> damage to another target and <a3> damage to a third target"`)
  let coneParts? : Option (String × String × String) :=
    match tSl.splitFirstLow? " damage to any target, " with
    | some (a1, rest1) =>
      match splitFirstUnquotedCI? rest1 " damage to another target, and " with
      | some (a2, rest2) =>
        (dropSuffixCI? rest2 " damage to a third target").map fun a3 => (a1, a2, a3)
      | none => none
    | none =>
      match tSl.splitFirstLow? " damage to any target and " with
      | some (a1, rest1) =>
        match splitFirstUnquotedCI? rest1 " damage to another target and " with
        | some (a2, rest2) =>
          (dropSuffixCI? rest2 " damage to a third target").map fun a3 => (a1, a2, a3)
        | none => none
      | none => none
  if let some (a1Str, a2Str, a3Str) := coneParts? then
    let srcRes? :=
      if lower (cleanClause srcStr) == "it" then some (.this, ctx)
      else parseObjWithCtx ctx srcStr
    if let some (src, ctx1) := srcRes? then
      match parseValueWithCtx ctx1 a1Str, parseValueWithCtx ctx1 a2Str, parseValueWithCtx ctx1 a3Str with
      | some v1, some v2, some v3 =>
        let (s0, ctx2) := ctx1.pushTargetSlot { domain := .anyTarget .any }
        let (s1, ctx3) := ctx2.pushTargetSlot { domain := .anyTarget .any }
        let (s2, ctx4) := ctx3.pushTargetSlot { domain := .anyTarget .any }
        let ctx5 := {
          ctx4 with
          crossConstraints := ctx4.crossConstraints ++ #[
            { slots := #[s0, s1], relation := .distinct },
            { slots := #[s0, s2], relation := .distinct },
            { slots := #[s1, s2], relation := .distinct }
          ]
        }
        return some (.damage (.dealConditional src #[
          (.all #[], .targetSlot s0, v1),
          (.all #[], .targetSlot s1, v2),
          (.all #[], .targetSlot s2, v3)
        ]), true, ctx5)
      | _, _, _ => pure ()
  -- `Ravager of the Fells`: `"<amt1> damage to target opponent or planeswalker and <amt2> damage to up to one target creature that player or that planeswalker's controller controls"`
  if let some (part1, part2) := tSl.splitFirstLow? " and " then
    if let some (amt1Str, rec1Str) := splitFirstCI? part1 " damage to " then
      if let some (amt2Str, rec2Str) := splitFirstCI? part2 " damage to " then
        let r1Low := lower (cleanClause rec1Str)
        let r2Low := lower (cleanClause rec2Str)
        if r1Low == "target opponent or planeswalker" &&
            r2Low == "up to one target creature that player or that planeswalker's controller controls" then
          let srcRes? :=
            if lower (cleanClause srcStr) == "it" then some (.this, ctx)
            else parseObjWithCtx ctx srcStr
          if let some (src, ctx1) := srcRes? then
            match parseValueWithCtx ctx1 amt1Str, parseValueWithCtx ctx1 amt2Str with
            | some amt1, some amt2 =>
              let (slot0, ctx2) := ctx1.pushTargetSlot {
                domain := .anyOf #[.player .opponent, .object .battlefield (.hasType .planeswalker)]
              }
              let slot1Pred : ObjectPred := .all #[
                .hasType .creature,
                .any #[.controlledBy (.ofExpr (.target slot0)), .controlledBy (.ofExpr (.controllerOf (.target slot0)))]
              ]
              let (slot1, ctx3) := ctx2.pushTargetSlot {
                domain := .object .battlefield slot1Pred
                count := .upTo 1
              }
              return some (.seq #[
                .damage (.deal src (.targetSlot slot0) amt1),
                .damage (.deal src (.targetSlot slot1) amt2)
              ], true, ctx3)
            | _, _ => pure ()
  if let some afterDmgTo := tSl.dropPrefixLow? "damage to " then
    if let some (recStr, eqStr) := splitFirstUnquotedCI? afterDmgTo " equal to " then
      if lower (cleanClause srcStr) == "each creature" && lower (cleanClause recStr) == "itself" then
        let (v, ctx1) := ctx.allocLoopVar
        let selfObj : ObjectExpr := .stepObjects v
        let ctxForVal := { ctx1 with lastSubject? := some selfObj }
        if let some amt := parseValueWithCtx ctxForVal eqStr then
          return some (.forEach (.eachObject (.inZones .battlefield (.hasType .creature))) v
            (.damage (.deal selfObj (.objects selfObj) amt)), true, ctx1)
      if let some (src, ctx1) := parseObjWithCtx ctx srcStr then
        -- Per-player dynamic damage (`Mjölnir, Storm Hammer`: `"deals damage to each opponent equal to ... that opponent controls"`)
        let recCleanLow := lower (cleanClause recStr)
        let eqLow := lower eqStr
        if (recCleanLow == "each opponent" || recCleanLow == "each player") &&
            (eqLow.contains "that opponent" || eqLow.contains "that player" ||
             eqLow.contains "they " || eqLow.contains "their ") then
          let pf : PlayerFilter := if recCleanLow == "each opponent" then .opponent else .any
          let (v, ctx2) := ctx1.allocLoopVar
          let ctxForVal := { ctx2 with lastSubject? := some src, lastPlayer? := some (.stepPlayers v) }
          if let some amt := parseValueWithCtx ctxForVal eqStr then
            return some (.forEach (.eachPlayer pf) v (.damage (.deal src (.players (.stepPlayers v)) amt)), true, ctx2)
        let ctxForVal := { ctx1 with lastSubject? := some src }
        if let some amt := parseValueWithCtx ctxForVal eqStr then
          if lower (cleanClause recStr) == "itself" then
            return some (.damage (.deal src (.objects src) amt), true, { ctx1 with lastSubject? := some src })
          if let some (rec, ctx2) := parseRecipientWithCtx ctx1 recStr then
            let ctxOut := match rec with | .players p => if p != .you then { ctx2 with lastPlayer? := some p } else ctx2 | _ => ctx2
            return some (.damage (.deal src rec amt), true, ctxOut)
  if let some (amtStr, recStr) := tSl.splitLastLow? " damage to " then
    let recLow := lower (cleanClause recStr)
    if (lower (cleanClause srcStr)).startsWith "each " && (recLow == "its controller" || recLow == "its owner") then
      if let some (src, ctx1) := parseObjWithCtx ctx srcStr then
        if let some amt := parseValueWithCtx ctx1 amtStr then
          let (v, ctx2) := ctx1.allocLoopVar
          let recPlayer : PlayerExpr :=
            if recLow == "its owner" then .ownerOf (.stepObjects v) else .controllerOf (.stepObjects v)
          return some (.forEach (.eachObject src) v
            (.damage (.deal (.stepObjects v) (.players recPlayer) amt)), true, ctx2)
    let isSelfDmgToAnaphor :=
      lower (cleanClause srcStr) == "it" &&
        (recLow == "that creature" || recLow == "that permanent" || recLow == "that planeswalker" ||
         recLow == "that target" || recLow == "it")
    let srcRes? :=
      if isSelfDmgToAnaphor then some (.this, ctx)
      else parseObjWithCtx ctx srcStr
    if let some (src, ctx1) := srcRes? then
      if let some (recBase, eachObjStr) := splitFirstUnquotedCI? recStr " for each of " then
        if let some amtBase := parseValueWithCtx ctx1 amtStr then
          if let some (rec0, ctx2) := parseRecipientWithCtx ctx1 recBase then
            if let some (eachObj, ctx3) := parseObjWithCtx ctx2 eachObjStr then
              let recip := match rec0 with | .objects .allTargets => .allTargets | r => r
              let scaledAmt : ValueExpr :=
                match amtBase with
                | .const 1 => .aggregate .count .one eachObj
                | _ => .binary .mul amtBase (.aggregate .count .one eachObj)
              let ctxOut := match recip with | .players p => if p != .you then { ctx3 with lastPlayer? := some p } else ctx3 | _ => ctx3
              return some (.damage (.deal src recip scaledAmt), true, ctxOut)
      if let some (recBase, eachStr) := splitFirstUnquotedCI? recStr " for each " then
        if let some amtBase := parseValueWithCtx ctx1 amtStr then
          if let some (rec0, ctx2) := parseRecipientWithCtx ctx1 recBase then
            let eachVal? : Option ValueExpr :=
              (parseStepWayCountValue? ctx2 eachStr).orElse fun _ =>
              (parseValueWithCtx ctx2 ("for each " ++ eachStr)).orElse fun _ =>
              (parseValueWithCtx ctx2 ("the number of " ++ eachStr)).orElse fun _ =>
              (parseObjWithCtx ctx2 eachStr).map fun (o, _) => ValueExpr.aggregate .count .one o
            if let some ev := eachVal? then
              let recip := match rec0 with | .objects .allTargets => .allTargets | r => r
              let scaledAmt : ValueExpr :=
                match amtBase with
                | .const 1 => ev
                | _ => .binary .mul amtBase ev
              let ctxOut := match recip with | .players p => if p != .you then { ctx2 with lastPlayer? := some p } else ctx2 | _ => ctx2
              return some (.damage (.deal src recip scaledAmt), true, ctxOut)
      let ctxForVal :=
        if src != .this then { ctx1 with lastSubject? := some src } else ctx1
      let ctxForRec :=
        match src, ctx.lastSubject? with
        | .inZones .., some (.target _) => { ctx1 with lastSubject? := ctx.lastSubject? }
        | .inZones .., some .allTargets => { ctx1 with lastSubject? := ctx.lastSubject? }
        | .inZones .., some .triggerSubject => { ctx1 with lastSubject? := some .triggerSubject }
        | .inZones .., none => if ctx.isTrigger then { ctx1 with lastSubject? := none } else ctxForVal
        | _, some (.outerTarget _) => { ctx1 with lastSubject? := ctx.lastSubject? }
        | _, _ => ctxForVal
      if let some amt := parseValueWithCtx ctxForVal amtStr then
        if let some (rec0, ctx2) := parseRecipientWithCtx ctxForRec recStr then
          let recip := match rec0 with | .objects .allTargets => .allTargets | r => r
          let ctxOut := match recip with | .players p => if p != .you then { ctx2 with lastPlayer? := some p } else ctx2 | _ => ctx2
          let ctxOut := match src with | .target _ => { ctxOut with lastSubject? := some src } | _ => ctxOut
          return some (.damage (.deal src recip amt), true, ctxOut)
  return none

/-- Subject-verb damage, fight, and connive clauses (Sections 15a0, 15a, 15b). -/
def parseSubjectDamageFight? (hooks : AtomicInstrHooks) (ctx : DiscourseCtx)
    (norm : String) (sl : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  -- `Master of the Wild Hunt` canonical forms:
  -- `"each of <srcs> deals damage equal to its power to <to>"`
  if let some eachRest := sl.dropPrefixLow? "each of " then
    if let some (srcsStr, toStr) := splitFirstUnquotedCI? eachRest " deals damage equal to its power to " then
      if let some (srcs, ctx1) := parseObjWithCtx ctx srcsStr then
        if let some (to, ctx2) := parseRecipientWithCtx ctx1 toStr then
          return some (.damage (.eachDealsPowerTo srcs to), true, ctx2)
  -- `"<src> deals [damage equal to its power | <amt> damage] divided as <chooser> chooses among any number of <cands>"`
  if let some (srcStr, tail) := sl.splitFirstLow? " deals " then
    if let some (amtPart, divRest) := splitFirstUnquotedCI? tail " divided as " then
      if let some (chStr, candsStr) := splitFirstUnquotedCI? divRest " chooses among any number of " then
        if let some (src, ctx1) := parseObjWithCtx ctx srcStr then
          let amt? : Option ValueExpr :=
            if lower (cleanClause amtPart) == "damage equal to its power" then
              some (.objectStat .power src)
            else if let some aStr := dropSuffixCI? amtPart " damage" then
              parseValueWithCtx ctx1 aStr
            else none
          let chCtx := { ctx1 with lastSubject? := some src }
          match amt?, parsePlayerWithCtx chCtx chStr, parseObjWithCtx ctx1 candsStr with
          | some amt, some (ch, ctx2), some (cands, ctx3) =>
            let _ := ctx2
            return some (.damage (.dealDividedAtResolution src ch cands amt), true, ctx3)
          | _, _, _ => pure ()
  -- 15a0. `"<slot0 / obj> each deal damage equal to their power to <rec>"`
  if let some (srcStr, tail) := sl.splitFirstLow? " each deal " then
    if let some afterEq := dropPrefixCI? tail "damage equal to their power to " then
      let srcRes? : Option (ObjectExpr × DiscourseCtx) :=
        match parseTargetSlot srcStr with
        | some slot0 =>
          let (idx0, ctx1) := ctx.pushTargetSlot slot0
          some (.target idx0, ctx1)
        | none => parseObjWithCtx ctx srcStr
      if let some (srcObj, ctx1) := srcRes? then
        if let some (recObj, ctx2) := parseObjWithCtx ctx1 afterEq then
          let (v, ctx3) := ctx2.allocLoopVar
          let dealI := Instruction.damage (.fight (.stepObjects v) recObj true)
          return some (.forEach (.eachObject srcObj) v dealI, true, ctx3)
        if let some (rec, ctx2) := parseRecipientWithCtx ctx1 afterEq then
          let (v, ctx3) := ctx2.allocLoopVar
          let dealI := Instruction.damage (.deal (.stepObjects v) rec (.objectStat .power (.stepObjects v)))
          return some (.forEach (.eachObject srcObj) v dealI, true, ctx3)

  -- 15a. `"<src> deals <amt> damage [divided as you choose among ...] to <recipient> [and <amt2> damage to <rec2>]"`
  let dealsSl :=
    if sl.startsWithLow "deals " then LowerSlice.of ("this permanent " ++ norm)
    else if sl.startsWithLow "this permanent deal " then LowerSlice.of ("this permanent deals " ++ (norm.drop 20).copy)
    else sl
  if let some (srcStr, tail) := dealsSl.splitFirstLow? " deals " then
    -- Self-Destruct: `"<src> deals X damage to <rec1> and X damage to itself[, where X is <val>]"`
    if let some (rec1Part, selfPart) := splitFirstUnquotedCI? tail " and x damage to itself" then
      if let some rec1Str := dropPrefixCI? rec1Part "x damage to " then
        if let some (src, ctx1) := parseObjWithCtx ctx srcStr then
          let ctxForRec := { ctx1 with lastSubject? := ctx.lastSubject? }
          let recRes? : Option (RecipientExpr × DiscourseCtx) :=
            if lower (cleanClause rec1Str) == "any other target" then
              match src with
              | .target srcIdx =>
                let (recIdx, ctx2) := ctxForRec.pushTargetSlot { domain := .anyTarget (.otherThan (.target srcIdx)) }
                let ctx3 := {
                  ctx2 with
                  crossConstraints := ctx2.crossConstraints.push { slots := #[srcIdx, recIdx], relation := .distinct }
                  lastSubject? := some src
                }
                some (.targetSlot recIdx, ctx3)
              | _ => none
            else parseRecipientWithCtx ctxForRec rec1Str
          if let some (rec1, ctx2) := recRes? then
            let amt := ValueExpr.chosenX
            let ctxOut := { ctx2 with lastSubject? := some src }
            if let some xValStr := dropPrefixCI? (cleanClause selfPart) ", where x is " then
              if let some xVal := parseValueWithCtx ctxOut xValStr then
                return some (.seq #[.damage (.deal src rec1 xVal), .damage (.deal src (.objects src) xVal)], true, ctxOut)
            else if selfPart.trimAscii.isEmpty then
              return some (.seq #[.damage (.deal src rec1 amt), .damage (.deal src (.objects src) amt)], true, ctxOut)
    let tSl := LowerSlice.of tail
    if let some res := parseSubjectDealsDividedAndEq? hooks ctx srcStr tSl then
      return some res
    if let some res := parseSubjectDealsDirect? ctx srcStr tSl then
      return some res

  -- 15b. `"<a> fights <b>"` / `"those creatures fight each other"` / `"<obj> connives [amt]"`
  if (sl.low == "those creatures fight each other" || sl.low == "the chosen creatures fight each other") &&
      ctx.slots.size >= 2 then
    return some (.damage (.fight (.target 0) (.target 1) false), true, ctx)
  if let some eachRest := sl.dropPrefixLow? "each of " then
    if let some (aStr, bStr) := splitFirstUnquotedCI? eachRest " fights a different one of " then
      if let some (aObj, ctx1) := parseObjWithCtx ctx aStr then
        if let some (bObj, ctx2) := parseObjWithCtx ctx1 bStr then
          return some (.damage (.pairFights aObj bObj), true, ctx2)
  if let some (aStr, bStr) := sl.splitFirstLow? " fights " then
    if let some (aObj, ctx1) := parseObjWithCtx ctx aStr then
      let ctxForB := { ctx1 with lastSubject? := ctx.lastSubject? }
      if let some (bObj, ctx2) := parseObjWithCtx ctxForB bStr then
        return some (.damage (.fight aObj bObj false), true, ctx2)
  if let some connObjStr := (sl.dropSuffixLow? " connives").orElse (fun _ => sl.dropSuffixLow? " connive") then
    if let some (obj, ctx1) := parseObjWithCtx ctx connObjStr then
      return some (.player (.connive obj (.const 1)), true, ctx1)
  if let some (connObjStr, amtStr) := (sl.splitFirstLow? " connives ").orElse (fun _ => sl.splitFirstLow? " connive ") then
    if let some (obj, ctx1) := parseObjWithCtx ctx connObjStr then
      if let some amt := parseValueWithCtx ctx1 amtStr then
        return some (.player (.connive obj amt), true, ctx1)
  return none

end Mtg.Engine.Parser
