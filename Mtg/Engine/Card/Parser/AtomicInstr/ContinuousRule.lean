import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.KeywordGrammar
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.RefObjDest
import Mtg.Engine.Card.Parser.RefObjValue
import Mtg.Engine.Card.Parser.ContinuousModGrammar

/-!
# Stage-4b Atomic Instruction Grammar — Continuous & Rule Effects (`AtomicInstr/ContinuousRule`)

Handlers for one-shot continuous-effect and rule-modifying instructions:
- `parseLeadingSpellRule?`: `"The next ... spell(s) you cast ..."`,
  `"<pred> spells you cast this turn cost {N} less to cast"`.
- `parseLeadingDurationRule?`: `"For as long as ..., ..."` and `"Until <dur>, ..."`.
- `parseStandaloneRuleEffect?`: `"Players can't cast spells this turn"`,
  toughness-combat-damage rules, `"creatures they control can't attack ..."`.
- `parseSubjectRuleMod?`: shared keywords (`gain shared`), protection from chosen color,
  `can't attack`, `can't cast`, `assign combat damage equal to toughness`.
- `parseSubjectContinuousMod?`: `can't become untapped`, `gains your choice of`,
  `gains flashback`, `base power and toughness become`, and `<obj> <ContinuousMod> [dur]`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

private def stripSpellKind : ObjectPred → ObjectPred
  | .isKind .spell => .anyObject
  | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
  | other => other

private def parseSpellRulePred (sp : String) : ObjectPred :=
  let spLow := lower (cleanClause sp)
  if spLow == "spell of the chosen type" || spLow == "spells of the chosen type" then
    .hasSubtype .chosenOnSource
  else
    let pStr := ((dropSuffixCI? sp " spells").orElse fun _ =>
      (dropSuffixCI? sp " spell").orElse fun _ =>
      (dropSuffixCI? sp " cards").orElse fun _ =>
      dropSuffixCI? sp " card") |>.getD sp
    stripSpellKind ((parseNounPhrase (pStr ++ " spell")).orElse (fun _ => parseNounPhrase pStr) |>.map (·.filter.pred) |>.getD .anyObject)

def patchInstrDur (dur : DurationExpr) (instr : Instruction) : Instruction :=
  let tr : AstTransform := {
    onInstrPost := fun
      | .installEffect (.applyContinuous _ o cm) => .installEffect (.applyContinuous dur o cm)
      | .installEffect (.applyRule _ r) => .installEffect (.applyRule dur r)
      | .installEffect (.applyReplacement _ spec) => .installEffect (.applyReplacement dur spec)
      | other => other
    onActivatedAbility? := some
    onTriggeredAbility? := some
    onDelayedTriggerSpec? := some
  }
  tr.mapInstruction instr

private def untilBodyVerbSeps : Array (String × String) := #[
  ("'s base power becomes ", "base power becomes"), ("'s base toughness becomes ", "base toughness becomes"),
  (" each have ", "have"), (" each get ", "get"), (" each gain ", "gain"), (" each lose ", "lose"), (" each become ", "become"),
  (" becomes ", "becomes"), (" become ", "become"), (" gets ", "gets"), (" get ", "get"),
  (" gains ", "gains"), (" gain ", "gain"), (" has ", "has"), (" have ", "have"),
  (" loses ", "loses"), (" lose ", "lose"), (" attacks ", "attacks"), (" attack ", "attack"),
  (" can't ", "can't"), (" must ", "must")
]

private def subjectContModVerbSeps : Array (String × String) := #[
  (" each get ", "get"), (" each gain ", "gain"), (" each lose ", "lose"), (" each have ", "have"),
  (" also gain ", "gain"), (" also gains ", "gains"), (" also get ", "get"), (" also gets ", "gets"),
  (" gets ", "gets"), (" get ", "get"), (" gains ", "gains"), (" gain ", "gain"),
  (" loses ", "loses"), (" lose ", "lose"), (" becomes ", "becomes"), (" become ", "become"),
  (" has ", "has"), (" have ", "have"), (" can't ", "can't"), (" doesn't ", "doesn't"),
  (" don't ", "don't"), (" attacks ", "attacks"), (" blocks ", "blocks"), (" block ", "block"),
  (" assigns ", "assigns"), (" assign ", "assign"), (" must ", "must"),
  (" isn't ", "isn't"), (" aren't ", "aren't"),
  (" is ", "is"), (" are ", "are")
]

/-- One-shot spell cost/cant-be-countered/keyword rules (before lead-verb dispatch):
`"The next ... spell(s) you cast ..."` and `"<pred> spells you cast this turn cost {N} less to cast"`. -/
def parseLeadingSpellRule? (ctx : DiscourseCtx) (_norm : String) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some nextRest := sl.dropPrefixLow? "the next " then
    -- Compound `"the next <pred1> spell and the next <pred2> spell you cast [this turn] have <kw>"`
    if let some (firstSpell, afterAndNext) := splitFirstUnquotedCI? nextRest " and the next " then
      if let some (secondSpell, kwPart) := (splitFirstUnquotedCI? afterAndNext " you cast this turn each have ").orElse
          (fun _ => (splitFirstUnquotedCI? afterAndNext " you cast this turn have ").orElse
          (fun _ => (splitFirstUnquotedCI? afterAndNext " you cast each have ").orElse
          (fun _ => splitFirstUnquotedCI? afterAndNext " you cast have "))) then
        if let some kw := parseKeywordAbility kwPart then
          let p1 := parseSpellRulePred firstSpell
          let p2 := parseSpellRulePred secondSpell
          return some (.seq #[
            .installEffect (.applyRule .untilEndOfTurn (.play (.grantKeywordToSpells .you p1 kw true))),
            .installEffect (.applyRule .untilEndOfTurn (.play (.grantKeywordToSpells .you p2 kw true)))
          ], false, ctx)
    let (nextCore, dur?) := peelTrailingDuration nextRest (some ctx)
    let ncSl := LowerSlice.of nextCore
    if let some (spellPart, kwPart) := (ncSl.splitFirstLow? " you cast this turn has ").orElse
        (fun _ => ncSl.splitFirstLow? " you cast has ") then
      if let some kw := parseKeywordAbility kwPart then
        let pred := parseSpellRulePred spellPart
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.play (.grantKeywordToSpells .you pred kw true))), false, ctx)
    if let some (spellPart, kwPart) := (ncSl.splitFirstLow? " they cast this turn has ").orElse
        (fun _ => (ncSl.splitFirstLow? " they cast has ").orElse
          (fun _ => (ncSl.splitFirstLow? " that player casts this turn has ").orElse
            (fun _ => ncSl.splitFirstLow? " that player casts has "))) then
      if let some kw := parseKeywordAbility kwPart then
        let pred := parseSpellRulePred spellPart
        let who : PlayerFilter :=
          match ctx.lastPlayer? with
          | some p => .ofExpr p
          | none => .thatPlayer
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.play (.grantKeywordToSpells who pred kw true))), false, ctx)
    if let some spellPart := (ncSl.dropSuffixLow? " you cast this turn can be cast as though it had flash").orElse
        (fun _ => (ncSl.dropSuffixLow? " you cast can be cast as though it had flash").orElse
          (fun _ => (ncSl.dropSuffixLow? " you play this turn can be played as though it had flash").orElse
            (fun _ => ncSl.dropSuffixLow? " you play can be played as though it had flash"))) then
      let pred := parseSpellRulePred spellPart
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.play (.castAsThoughFlash .you pred false none true))), false, ctx)
    if let some spellPart := (ncSl.dropSuffixLow? " you cast this turn can't be countered").orElse
        (fun _ => ncSl.dropSuffixLow? " you cast can't be countered") then
      let pred := parseSpellRulePred spellPart
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.play (.nextSpellCantBeCountered .you pred))), false, ctx)
    if ncSl.low == "spell you cast this turn of the chosen type can be cast without paying its mana cost" ||
        ncSl.low == "spell you cast of the chosen type can be cast without paying its mana cost" then
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.costMod (.spells .you (.isKind .ofChosenCardType) none none #[.battlefield]) .alternativeFree true)), false, ctx)
    if let some spellPart := (ncSl.dropSuffixLow? " you cast this turn can be cast without paying its mana cost").orElse
        (fun _ => ncSl.dropSuffixLow? " you cast can be cast without paying its mana cost") then
      let pred := parseSpellRulePred spellPart
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.costMod (.spells .you pred none none #[.battlefield]) .alternativeFree true)), false, ctx)
    if let some (spellPart, costPart) := (ncSl.splitFirstLow? " you cast this turn costs ").orElse
        (fun _ => (ncSl.splitFirstLow? " you cast this turn cost ").orElse
          (fun _ => (ncSl.splitFirstLow? " you cast costs ").orElse
            (fun _ => ncSl.splitFirstLow? " you cast cost "))) then
      let pred := parseSpellRulePred spellPart
      if let some (amtPart, eachPart) := splitFirstUnquotedCI? costPart " less to cast for each " then
        let baseAmt : ValueExpr := match parseManaCost? amtPart with
          | some mc => .const (Int.ofNat mc.genericCount)
          | none => (parseValueWithCtx ctx amtPart).getD (.const 1)
        let eLow := lower (cleanClause eachPart)
        let mult? : Option ValueExpr :=
          if eLow == "counter removed this way" || eLow == "counters removed this way" ||
              eLow == "counter modified this way" || eLow == "counters modified this way" then
            some (match ctx.lastActionVar? with | some v => .stepMetric .countersChanged v | none => .eventAmount)
          else (parseValueWithCtx ctx ("for each " ++ eachPart)).orElse fun _ => parseValueWithCtx ctx eachPart
        if let some mult := mult? then
          let total := if baseAmt == .const 1 then mult else .binary .mul baseAmt mult
          return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn)
            (.costMod (.spells .you pred none none #[.battlefield]) (.reduceGeneric total) true)), false, ctx)
      if let some (amtPart, whereVal0) := splitFirstUnquotedCI? costPart " less to cast, where x is " then
        let amtLow := lower (cleanClause amtPart)
        if amtLow == "{x}" then
          let whereVal := (dropSuffixCI? whereVal0 " as this ability resolves").getD whereVal0
          if let some v := parseValueWithCtx ctx whereVal then
            return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn)
              (.costMod (.spells .you pred none none #[.battlefield]) (.reduceGeneric v) true)), false, ctx)
      if let some amtStr0 := dropSuffixCI? costPart " less to cast" then
        let amtStr := amtStr0.trimAscii.copy
        if let some mc := parseManaCost? amtStr then
          let cmod : CostModification :=
            if mc.symbols.any (· == .x) then .reduceGeneric .chosenX
            else if mc.genericCount > 0 && mc.symbols.all (fun | .generic _ => true | _ => false) then
              .reduceGeneric (.const (Int.ofNat mc.genericCount))
            else .reduceMana mc
          return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn)
            (.costMod (.spells .you pred none none #[.battlefield]) cmod true)), false, ctx)
        let unwrapped :=
          if amtStr.startsWith "{" && amtStr.endsWith "}" then
            ((amtStr.drop 1).copy.dropEnd 1).copy.trimAscii.copy
          else amtStr
        if let some v := parseValueWithCtx ctx unwrapped then
          return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn)
            (.costMod (.spells .you pred none none #[.battlefield]) (.reduceGeneric v) true)), false, ctx)
  if let some rthRest := sl.dropPrefixLow? "rather than pay the mana cost of the next " then
    if let some (spellPart0, payTail) := splitFirstUnquotedCI? rthRest ", you may pay life equal to " then
      let payLow := lower (cleanClause payTail)
      if payLow == "that spell's mana value" || payLow == "its mana value" then
        let spCore0 := (dropSuffixCI? spellPart0 " you cast this turn").orElse
          (fun _ => dropSuffixCI? spellPart0 " you cast") |>.getD spellPart0
        let spLow := lower (cleanClause spCore0)
        let pred := if spLow == "spell" || spLow == "spells" then .anyObject else parseSpellRulePred spCore0
        return some (.installEffect (.applyRule .untilEndOfTurn
          (.costMod (.spells .you pred none none #[.battlefield])
            (.alternativeCost (CostSpec.ofItem (.payLife (.objectStat .manaValue .this)))) true)), false, ctx)
  if let some nextFlashRest := sl.dropPrefixLow? "you may cast the next " then
    let (nfCore, dur?) := peelTrailingDuration nextFlashRest (some ctx)
    if let some spellPart := (dropSuffixCI? nfCore " you cast as though it had flash").orElse
        (fun _ => dropSuffixCI? nfCore " you cast this turn as though it had flash") then
      let pred := parseSpellRulePred spellPart
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.play (.castAsThoughFlash .you pred false none true))), false, ctx)
  if let some flashRest := sl.dropPrefixLow? "you may cast " then
    let (flCore, dur?) := peelTrailingDuration flashRest (some ctx)
    if let some spellPart0 := (dropSuffixCI? flCore " as though they had flash").orElse
        (fun _ => dropSuffixCI? flCore " this turn as though they had flash") then
      let spellPart := (dropSuffixCI? spellPart0 " this turn").getD spellPart0
      let pred := if lower spellPart == "spells" then .all #[] else parseSpellRulePred spellPart
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.play (.castAsThoughFlash .you pred false none false))), false, ctx)
  -- *Rowan, Scion of War* / *Will, Scion of Peace*: `"spells you cast this turn that are <c1> and/or <c2> cost <amt> less to cast"`
  if let some afterThat := sl.dropPrefixLow? "spells you cast this turn that are " then
    if let some (colPart, costPart) := splitFirstUnquotedCI? afterThat " cost " then
      if let some amtStr := dropSuffixCI? costPart " less to cast" then
        let colTokens := (colPart.splitOn " and/or ").flatMap (·.splitOn " or ") |>.map cleanClause |>.filter (!·.isEmpty)
        let cols := colTokens.filterMap parseColorWord?
        if cols.length == colTokens.length && !cols.isEmpty then
          let pred : ObjectPred := ObjectPred.orAny (cols.toArray.map fun c => .hasColor (.literal c))
          let amt : ValueExpr :=
            if lower (cleanClause amtStr) == "{x}" then .chosenX
            else match parseManaCost? amtStr with
              | some mc => ValueExpr.const (Int.ofNat mc.genericCount)
              | none => (parseValueWithCtx ctx amtStr).getD (.const 1)
          return some (.installEffect (.applyRule .untilEndOfTurn (.costMod (.spells .you pred none none #[.battlefield]) (.reduceGeneric amt) false)), false, ctx)
  if let some (spellPart, costPart) := sl.splitFirstLow? " spells you cast this turn cost " then
    if let some amtStr := dropSuffixCI? costPart " less to cast" then
      let pred := parseSpellRulePred spellPart
      let amt := match parseManaCost? amtStr with
        | some mc => ValueExpr.const (Int.ofNat mc.genericCount)
        | none => (parseValueWithCtx ctx amtStr).getD (.const 1)
      return some (.installEffect (.applyRule .untilEndOfTurn (.costMod (.spells .you pred none none #[.battlefield]) (.reduceGeneric amt) false)), false, ctx)
  -- `The Dining Car`: `"activated abilities of <pred> cost {2} less to activate this turn"`
  if let some actRest := sl.dropPrefixLow? "activated abilities of " then
    let (actCore, dur?) := peelTrailingDuration actRest (some ctx)
    if let some (srcStr, costPart) := splitFirstUnquotedCI? actCore " cost " then
      if let some amtStr := (dropSuffixCI? costPart " less to activate").orElse
          (fun _ => dropSuffixCI? costPart " less to cast") then
        if let some np := parseNounPhrase srcStr then
          let amt := match parseManaCost? amtStr with
            | some mc => ValueExpr.const (Int.ofNat mc.genericCount)
            | none => (parseValueWithCtx ctx amtStr).getD (.const 1)
          return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn)
            (.costMod (.abilities .any none np.filter none none false) (.reduceGeneric amt) false)), false, ctx)
  let (slCore, durTrail?) := peelTrailingDuration sl.orig (some ctx)
  if let some dur := durTrail? then
    let cSl := LowerSlice.of slCore
    if let some (spellPart, costPart) := cSl.splitFirstLow? " spells you cast cost " then
      if let some amtStr := dropSuffixCI? costPart " less to cast" then
        let pred := parseSpellRulePred spellPart
        let amt := match parseManaCost? amtStr with
          | some mc => ValueExpr.const (Int.ofNat mc.genericCount)
          | none => (parseValueWithCtx ctx amtStr).getD (.const 1)
        return some (.installEffect (.applyRule dur (.costMod (.spells .you pred none none #[.battlefield]) (.reduceGeneric amt) false)), false, ctx)
  return none

/-- Lead-word handlers for `"for"` (`"For as long as ..., ..."`) and `"until"` (`"Until <dur>, ..."`). -/
def parseLeadingDurationRule? (qp : QuotedAbilityParsers) (hooks : AtomicInstrHooks)
    (ctx : DiscourseCtx) (norm : String) (sl : LowerSlice) (lead : String) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  match lead with
  | "if" =>
    if sl.endsWithLow " instead" then
      if let some (condPart, restPart) := sl.splitFirstLow? ", " then
        if let some cPre := dropSuffixCI? condPart " this turn" then
          if let some (.replacement none repl) := qp.parseStatic (cPre ++ ", " ++ restPart) ctx.cardName then
            return some (.installEffect (.applyReplacement .untilEndOfTurn repl), false, ctx)
    return none

  | "for" =>
    if let some (obj, perm, ctx1) := parseGrantPlayPermClause? ctx norm then
      return some (.stack (.mayCastOrPlay obj perm), false, ctx1)
    if let some afterLong := sl.dropPrefixLow? "for as long as " then
      if let some (condDur, bodyStr) := splitFirstUnquotedCI? afterLong ", " then
        let (_, dur?) := peelTrailingDuration ("x for as long as " ++ condDur) (some ctx)
        if let some dur := dur? then
          if let some trRest := dropPrefixCI? bodyStr "if a triggered ability of " then
            if let some (objStr, _) := splitFirstUnquotedCI? trRest " triggers, that ability triggers an additional time" then
              if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
                let objRef : ObjectRef := match obj with
                  | .target i => .target i | .this => .this | .stepObjects v => .stepVar v
                  | .attachedHost => .attachedHost | _ => .triggerSubject
                return some (.installEffect (.applyRule dur (.trigger (.extraTrigger { zones := .battlefield, pred := .sameAs objRef } 1 none))), false, ctx1)
          if let some (inner, b, ctx1) := hooks.parseAtomic ctx bodyStr then
            return some (patchInstrDur dur inner, b, ctx1)
    return none

  | "during" =>
    if let some (durStr, bodyStr) := sl.splitFirstLow? ", " then
      if let some afterDur := dropPrefixCI? durStr "during " then
        if let some whoRaw := dropSuffixCI? afterDur " next turn" then
          if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
            let dur := DurationExpr.duringNextTurnOf who
            let ctx1' := { ctx1 with lastPlayer? := some who }
            let bSl := LowerSlice.of bodyStr
            if let some (subjStr, restAtk) := (bSl.splitFirstLow? " attack ").orElse (fun _ => bSl.splitFirstLow? " attacks ") then
              if let some tgtStr := dropSuffixCI? restAtk " if able" then
                match parseObjWithCtx ctx1' subjStr, parseObjWithCtx ctx1' tgtStr with
                | some (.inZones zs p, _), some (tgtObj, ctx3) =>
                  return some (.installEffect (.applyRule dur
                    (.combat (.attacksEachCombatIfAble (.matching { zones := zs, pred := p }) none none none (some tgtObj)))), false, ctx3)
                | _, _ => pure ()
            if let some (inner, b, ctx2) := hooks.parseAtomic ctx1' bodyStr then
              return some (patchInstrDur dur inner, b, ctx2)
    return none

  | "until" =>
    if sl.low == "until end of turn, you may cast spells from your graveyard" then
      return some (.installEffect (.applyRule .untilEndOfTurn (.play (.mayPlayFrom .you .graveyard .anyObject (landsAllowed := false)))), false, ctx)
    if let some (obj, perm, ctx1) := parseGrantPlayPermClause? ctx norm then
      return some (.stack (.mayCastOrPlay obj perm), false, ctx1)
    if let some (durStr, bodyStr) := sl.splitFirstLow? ", " then
      let dur? : Option DurationExpr :=
        let ctxNextTurn? : Option DurationExpr :=
          match dropPrefixCI? durStr "until " with
          | some r =>
            match dropSuffixCI? r " next turn" with
            | some wStr =>
              if lower wStr == "your" then some (.untilNextTurnOf .you)
              else (parsePossessivePlayerWithCtx ctx wStr).map fun (p, _) => .untilNextTurnOf p
            | none => none
          | none => none
        ctxNextTurn?.orElse fun _ => parseDurOrDefault durStr
      if let some dur := dur? then
        let bSl := LowerSlice.of bodyStr
        -- `Choose Your Champion`: `"Until your next turn, only you and the chosen player can cast spells and attack with creatures"`
        if bSl.low == "only you and the chosen player can cast spells and attack with creatures" ||
            bSl.low == "only you and that player can cast spells and attack with creatures" then
          if let some v := ctx.lastActionVar? then
            let otherPf : PlayerFilter := {
              relation := .anyPlayer
              pred := .all #[.not (.matchesExpr .you), .not (.matchesExpr (.stepPlayers v))]
            }
            return some (.seq #[
              .installEffect (.applyRule dur (.player (.cantCastSpells otherPf .anyObject))),
              .installEffect (.applyRule dur (.player (.cantAttack otherPf)))
            ], false, ctx)
        if bSl.startsWithLow "if " then
          if let some (.replacement none repl) := qp.parseStatic bodyStr ctx.cardName then
            return some (.installEffect (.applyReplacement dur repl), false, ctx)
        if let some (.ruleModifying none rule@(.combat (.attackTax ..))) := qp.parseStatic bodyStr ctx.cardName then
          return some (.installEffect (.applyRule dur rule), false, ctx)
        if let some (.ruleModifying none rule@(.play (.lookAtOpponentsFaceDown _))) := qp.parseStatic bodyStr ctx.cardName then
          return some (.installEffect (.applyRule dur rule), false, ctx)
        if let some (.costModifier none target mod) := qp.parseStatic bodyStr ctx.cardName then
          return some (.installEffect (.applyRule dur (.costMod target mod false)), false, ctx)
        if bSl.startsWithLow "whenever " || bSl.startsWithLow "when " then
          if let some tr := qp.parseTriggered bodyStr ctx.cardName then
            return some (.installEffect (.createDelayedTrigger {
              pattern := tr.pattern
              grouping := tr.grouping
              interveningIf? := tr.interveningIf?
              effect := tr.effect
              duration := dur
              oneShot := false
            }), false, ctx)
        for (vSep, verbW) in untilBodyVerbSeps do
          if let some (objStr, modTail) := bSl.splitFirstLow? vSep then
            if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
              if let some (cm, ctx2) := parseContinuousMod? qp ctx1 (verbW ++ " " ++ modTail) then
                return some (.installEffect (.applyContinuous dur obj cm), false, ctx2)
        if let some (inner, b, ctx1) := hooks.parseAtomic ctx bodyStr then
          return some (patchInstrDur dur inner, b, ctx1)
        if let some (c1Str, c2Str) := (bSl.splitFirstLow? ", and ").orElse
            (fun _ => bSl.splitFirstLow? " and ") then
          if let some (i1, b1, ctx1) := hooks.parseAtomic ctx c1Str then
            if let some (i2, b2, ctx2) := hooks.parseAtomic ctx1 c2Str then
              return some (.seq #[patchInstrDur dur i1, patchInstrDur dur i2], b1 || b2, ctx2)
        if let some (c1Str, c2Str) := bSl.splitFirstLow? " and it " then
          if let some (i1, b1, ctx1) := hooks.parseAtomic ctx c1Str then
            if let some (i2, b2, ctx2) := hooks.parseAtomic ctx1 ("it " ++ c2Str) then
              return some (.seq #[patchInstrDur dur i1, patchInstrDur dur i2], b1 || b2, ctx2)
        if let some (c1Str, c2Str) := bSl.splitFirstLow? " and they " then
          if let some (i1, b1, ctx1) := hooks.parseAtomic ctx c1Str then
            if let some (i2, b2, ctx2) := hooks.parseAtomic ctx1 ("they " ++ c2Str) then
              return some (.seq #[patchInstrDur dur i1, patchInstrDur dur i2], b1 || b2, ctx2)
    return none

  | "this" =>
    if let some bodyStr := sl.dropPrefixLow? "this turn, " then
      if let some (inner, b, ctx1) := hooks.parseAtomic ctx bodyStr then
        return some (patchInstrDur .untilEndOfTurn inner, b, ctx1)
    return none

  | "whenever" | "when" =>
    if let some (trigHead, effTail) := sl.splitFirstLow? " this turn, " then
      if let some tr := qp.parseTriggered (trigHead ++ ", " ++ effTail) ctx.cardName then
        return some (.installEffect (.createDelayedTrigger {
          pattern := tr.pattern
          grouping := tr.grouping
          interveningIf? := tr.interveningIf?
          effect := tr.effect
          duration := .untilEndOfTurn
          oneShot := sl.startsWithLow "when you next "
        }), false, ctx)
    return none

  | _ => return none

/-- Section 14b standalone rule-modifying one-shot sentences. -/
def parseStandaloneRuleEffect? (ctx : DiscourseCtx) (_norm : String) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let low := sl.low
  if low == "you may look at face-down creatures your opponents control any time until end of turn" ||
      low == "you may look at face-down creatures you don't control any time until end of turn" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.play (.lookAtOpponentsFaceDown .you))), false, ctx)
  if low == "you choose which creatures block this combat and how those creatures block" then
    return some (.installEffect (.applyRule .untilEndOfCombat (.combat .youChooseBlockers)), false, ctx)
  if low == "each player may attack only the nearest opponent in the last chosen direction and planeswalkers controlled by that opponent" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.combat (.attackNearestOpponent (ctx.lastActionVar?.getD ⟨0⟩)))), false, ctx)
  if low == "for each planeswalker you control, you may activate one of its loyalty abilities once this turn as though none of its loyalty abilities have been activated this turn" ||
      low == "you may activate an additional loyalty ability of each planeswalker you control this turn" then
    return some (.installEffect (.applyRule .untilEndOfTurn
      (.player (.extraAbilityActivation .loyalty { zones := .battlefield, pred := .all #[.hasType .planeswalker, .controlledBy .you] } 1 false))), false, ctx)
  if let some blkRest := sl.dropPrefixLow? "all creatures able to block " then
    if let some subjDur := dropSuffixCI? blkRest " do so" then
      let (subjStr, dur?) := peelTrailingDuration subjDur (some ctx)
      if let some (obj, ctx1) := parseObjWithCtx ctx subjStr then
        let subj : StaticSubject :=
          match obj with
          | .this => .self
          | .target i => .matching { zones := .battlefield, pred := .sameAs (.target i) }
          | .inZones zs p => .matching { zones := zs, pred := p }
          | _ => .self
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.combat (.mustBeBlockedByAll subj))), false, ctx1)
  if let some restAb := sl.dropPrefixLow? "activated abilities of " then
    if let some (objStr, tail) := splitFirstUnquotedCI? restAb " can't be activated" then
      let (coreTail, dur?) := peelTrailingDuration ("x " ++ tail) (some ctx)
      let unlessMana := (lower coreTail).contains "unless they're mana abilities"
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        let subj : StaticSubject :=
          match obj with
          | .this => .self
          | .target i => .matching { zones := .battlefield, pred := .sameAs (.target i) }
          | .inZones zs p => .matching { zones := zs, pred := p }
          | _ => .matching { zones := .battlefield, pred := .sameAs .triggerSubject }
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.game (.cantActivateAbilitiesOf subj unlessMana))), false, ctx1)
  if let some (possStr, tail) := sl.splitFirstLow? " activated abilities can't be activated" then
    let (coreTail, dur?) := peelTrailingDuration ("x " ++ tail) (some ctx)
    let unlessMana := (lower coreTail).contains "unless they're mana abilities"
    let objStr :=
      if lower possStr == "its" || lower possStr == "their" then "it"
      else (dropSuffixCI? possStr "'s").getD possStr
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let subj : StaticSubject :=
        match obj with
        | .this => .self
        | .target i => .matching { zones := .battlefield, pred := .sameAs (.target i) }
        | .inZones zs p => .matching { zones := zs, pred := p }
        | _ => .matching { zones := .battlefield, pred := .sameAs .triggerSubject }
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.game (.cantActivateAbilitiesOf subj unlessMana))), false, ctx1)
  if low == "you may look at the top card of your library any time" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.play (.lookAtTopOfLibrary .you false))), false, ctx)
  if low == "you may play cards from the top of your library" ||
      low == "you may play cards from the top of your library until end of turn" ||
      low == "you may play cards from the top of your library this turn" ||
      low == "you may play lands and cast spells from the top of your library" ||
      low == "you may play lands and cast spells from the top of your library until end of turn" ||
      low == "you may play lands and cast spells from the top of your library this turn" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.play (.mayPlayFrom .you .library .anyObject (landsAllowed := true)))), false, ctx)
  if low == "you may cast spells from your graveyard this turn" ||
      low == "you may cast spells from your graveyard until end of turn" ||
      low == "you may cast spells from your graveyard" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.play (.mayPlayFrom .you .graveyard .anyObject (landsAllowed := false)))), false, ctx)
  if let some (subjStr, otherTail) :=
      (sl.splitFirstLow? " attacks each combat if able and attacks a player other than ").orElse
        (fun _ => sl.splitFirstLow? " attack each combat if able and attack a player other than ") then
    if let some whoStr := dropSuffixCI? otherTail " if able" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some np := parseNounPhrase subjStr then
          return some (.installEffect (.applyRule .untilEndOfTurn
            (.combat (.attacksEachCombatIfAble (.matching np.filter) none none (some who)))), false, ctx1)
  if let some subjStr := (sl.dropSuffixLow? " attack this turn if able").orElse
      (fun _ => sl.dropSuffixLow? " attacks this turn if able") then
    if let some np := parseNounPhrase subjStr then
      return some (.installEffect (.applyRule .untilEndOfTurn
        (.combat (.attacksEachCombatIfAble (.matching np.filter)))), false, ctx)
  -- `My Crushing Masterstroke`: `"Each of them attacks its owner this turn if able"`
  if low == "each of them attacks its owner this turn if able" ||
      low == "each of those permanents attacks its owner this turn if able" then
    let subj : StaticSubject :=
      match ctx.lastSubject? with
      | some (.inZones zs p) => .matching { zones := zs, pred := p }
      | some (.stepObjects v) => .matching { zones := .battlefield, pred := .sameAs (.stepVar v) }
      | _ => .matching { zones := .battlefield, pred := .anyObject }
    return some (.installEffect (.applyRule .untilEndOfTurn
      (.combat (.attacksEachCombatIfAble subj (some (.ownerOf .candidate))))), false, ctx)
  -- `Ursine Monstrosity`: `"This creature attacks that player this combat if able"`
  if let some (subjStr, restAtk) := sl.splitFirstLow? " attacks " then
    if let some whoStr := (dropSuffixCI? restAtk " this combat if able").orElse
        (fun _ => dropSuffixCI? restAtk " this turn if able") then
      let dur : DurationExpr := if low.endsWith " this combat if able" then .untilEndOfCombat else .untilEndOfTurn
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some (obj, ctx2) := parseObjWithCtx ctx1 subjStr then
          let subj : StaticSubject :=
            match obj with
            | .this => .self
            | .target i => .matching { zones := .battlefield, pred := .sameAs (.target i) }
            | .stepObjects v => .matching { zones := .battlefield, pred := .sameAs (.stepVar v) }
            | .inZones zs p => .matching { zones := zs, pred := p }
            | _ => .self
          return some (.installEffect (.applyRule dur
            (.combat (.attacksEachCombatIfAble subj (some who)))), false, ctx2)
  if let some restMaxL := (sl.dropPrefixLow? "for the rest of the game, your maximum life total is ").orElse
      (fun _ => (sl.dropPrefixLow? "your life total can't be greater than ").orElse
        (fun _ => sl.dropPrefixLow? "your maximum life total is ")) then
    let (coreMaxL, dur?) := peelTrailingDuration restMaxL (some ctx)
    if let some n := parseNatWord? (cleanClause coreMaxL) then
      return some (.installEffect (.applyRule (dur?.getD .indefinite) (.player (.maxLifeTotal .you n))), false, ctx)
  if let some subjStr := (sl.dropSuffixLow? " assigns no combat damage this combat").orElse
      (fun _ => sl.dropSuffixLow? " assigns no combat damage") then
    if let some (obj, ctx1) := parseObjWithCtx ctx subjStr then
      let subj : StaticSubject :=
        match obj with
        | .this => .self
        | .target i => .matching { zones := .battlefield, pred := .sameAs (.target i) }
        | .inZones zs p => .matching { zones := zs, pred := p }
        | _ => .self
      return some (.installEffect (.applyRule .untilEndOfCombat (.combat (.assignsNoCombatDamage subj))), false, ctx1)
  if let some chRest := sl.dropPrefixLow? "change the text of " then
    let (chCore, dur?) := peelTrailingDuration chRest (some ctx)
    if let some (objStr, replTail) := splitFirstUnquotedCI? chCore " by replacing all instances of " then
      if let some (fromStr, toStr) := splitFirstUnquotedCI? replTail " with " then
        if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
          let toRef? : Option SubtypeRef := (CardSubtype.ofOracle? (cleanClause toStr)).map .literal
          if let some toRef := toRef? then
            let dur := dur?.getD .indefinite
            let fromLow := lower (cleanClause fromStr)
            if fromLow == "one creature type" || fromLow == "a creature type" then
              let (v, ctx2) := ctx1.allocVar
              return some (.bind v (.player (.choose .you .creatureType))
                (.installEffect (.applyContinuous dur obj (.replaceSubtypeText (.fromStep v) toRef))), false, ctx2)
            else if let some fromSub := CardSubtype.ofOracle? (cleanClause fromStr) then
              return some (.installEffect (.applyContinuous dur obj (.replaceSubtypeText (.literal fromSub) toRef)), false, ctx1)
  if low == "players can't cast spells this turn" || low == "players can't cast spells until end of turn" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.player (.cantCastSpells .any .anyObject))), false, ctx)
  if low == "players gain hexproof until end of turn" || low == "players gain hexproof this turn" ||
      low == "each player gains hexproof until end of turn" || low == "each player gains hexproof this turn" ||
      low == "players have hexproof until end of turn" ||
      low == "a player has hexproof until end of turn" || low == "a player has hexproof this turn" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.player (.hexproof .any none))), false, ctx)
  if low == "players can't lose life this turn and players can't lose the game or win the game this turn" ||
      low == "players can't lose life this turn and players can't win or lose the game this turn" then
    return some (.seq #[
      .installEffect (.applyRule .untilEndOfTurn (.player (.cantLoseLife .any))),
      .installEffect (.applyRule .untilEndOfTurn (.player (.cantLoseGame .any))),
      .installEffect (.applyRule .untilEndOfTurn (.player (.cantWinGame .any)))
    ], false, ctx)
  if low == "players can't lose life this turn" || low == "players can't lose life until end of turn" ||
      low == "each player can't lose life this turn" || low == "each player can't lose life until end of turn" ||
      low == "a player can't lose life this turn" || low == "a player can't lose life until end of turn" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.player (.cantLoseLife .any))), false, ctx)
  if low == "players can't lose the game or win the game this turn" ||
      low == "players can't win or lose the game this turn" then
    return some (.seq #[
      .installEffect (.applyRule .untilEndOfTurn (.player (.cantLoseGame .any))),
      .installEffect (.applyRule .untilEndOfTurn (.player (.cantWinGame .any)))
    ], false, ctx)
  if low == "players can't lose the game this turn" || low == "players can't lose the game until end of turn" ||
      low == "each player can't lose the game this turn" || low == "each player can't lose the game until end of turn" ||
      low == "a player can't lose the game this turn" || low == "a player can't lose the game until end of turn" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.player (.cantLoseGame .any))), false, ctx)
  if low == "players can't win the game this turn" || low == "players can't win the game until end of turn" ||
      low == "each player can't win the game this turn" || low == "each player can't win the game until end of turn" ||
      low == "a player can't win the game this turn" || low == "a player can't win the game until end of turn" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.player (.cantWinGame .any))), false, ctx)
  if low == "cards can't enter from exile this turn" || low == "cards can't enter from exile until end of turn" ||
      low == "cards can't enter from exile" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.game (.cantEnterFromZones .anyObject #[.exile]))), false, ctx)
  if low == "damage can't be prevented this turn" || low == "damage can't be prevented until end of turn" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.game .damageCantBePrevented)), false, ctx)
  if low.startsWith "damage that would be dealt by this " &&
      (low.endsWith " can't be prevented" || low.endsWith " can't be prevented this turn" ||
       low.endsWith " can't be prevented until end of turn") then
    return some (.installEffect (.applyRule .untilEndOfTurn (.game (.damageCantBePrevented false (some (.sameAs .this))))), false, ctx)
  if low == "your opponents can't win the game" || low == "your opponents can't win the game this turn" ||
      low == "your opponents can't win the game until end of turn" ||
      low == "an opponent can't win the game" || low == "an opponent can't win the game this turn" ||
      low == "an opponent can't win the game until end of turn" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.player (.cantWinGame .opponent))), false, ctx)
  if low == "damage that would reduce your life total to less than 1 reduces it to 1 instead" ||
      low == "damage that would reduce your life total to less than 1 reduces it to 1 instead until end of turn" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.player (.damageReducesLifeToAtLeastOne .you))), false, ctx)
  if low == "spells you control can't be countered" || low == "spells you control can't be countered this turn" ||
      low == "spells you control can't be countered until end of turn" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.play (.spellCantBeCountered (some (.controlledBy .you))))), false, ctx)
  if let some preSp := (sl.dropSuffixLow? " spells you cast this turn can't be countered").orElse
      (fun _ => (sl.dropSuffixLow? " spells you control this turn can't be countered").orElse
        (fun _ => (sl.dropSuffixLow? " spells you control can't be countered until end of turn").orElse
          (fun _ => (sl.dropSuffixLow? " spells you control can't be countered this turn").orElse
            (fun _ => sl.dropSuffixLow? " spells you control can't be countered")))) then
    let pred := parseSpellRulePred preSp
    return some (.installEffect (.applyRule .untilEndOfTurn (.play (.spellCantBeCountered (some (ObjectPred.andAll #[pred, .controlledBy .you]))))), false, ctx)
  if low == "creatures you control with toughness greater than their power assign combat damage equal to their toughness rather than their power" ||
      low == "creatures you control assign combat damage equal to toughness if greater" then
    return some (.installEffect (.applyRule .untilEndOfTurn (.combat (.assignCombatDamageByToughness { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] } true))), false, ctx)
  if let some manaRest := sl.dropPrefixLow? "you don't lose unspent " then
    let (mCore, dur?) := peelTrailingDuration manaRest (some ctx)
    if let some colTail := dropSuffixCI? mCore " as steps and phases end" then
      if lower colTail == "mana" then
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.dontLoseUnspentMana .you none))), false, ctx)
      if let some colStr := dropSuffixCI? colTail " mana" then
        if let some col := parseColorWord? colStr then
          return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.dontLoseUnspentMana .you (some col)))), false, ctx)
  if let some restCantAtk := sl.dropPrefixLow? "creatures they control can't attack " then
    let (atkCore, dur?) := peelTrailingDuration restCantAtk (some ctx)
    if let some subRaw := dropSuffixCI? atkCore " you control" then
      let subTrim := (dropSuffixCI? subRaw "s").getD subRaw
      if let some sub := CardSubtype.ofOracle? subTrim then
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.combat (.cantAttackPlayer
          (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr .activePlayer }])
          .you (some (.all #[.hasSubtype (.literal sub), .hasType .planeswalker])) false))), false, ctx)
  return none

@[noinline] private def parseSubjectSharedOrProtRule? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  -- 15d2. Shared keywords (`Concerted Effort`)
  if let some (toStr, shTail) := sl.splitFirstLow? " gain shared " then
    if let some (kwDurPart, ifFromPart) := splitFirstUnquotedCI? shTail " if " then
      if let some fromStr := dropSuffixCI? ifFromPart " has it" then
        let (kwPart, dur?) := peelTrailingDuration kwDurPart (some ctx)
        let kwNames := kwPart.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
        let kwTags := kwNames.filterMap KeywordTag.ofOracle? |>.toArray
        if kwTags.size == kwNames.length && !kwTags.isEmpty then
          match parseObjWithCtx ctx toStr, parseNounPhrase fromStr with
          | some (toObjs, ctx1), some fromNp =>
            return some (.permanent (.shareKeywords fromNp.filter toObjs kwTags (dur?.getD .untilEndOfTurn)), false, ctx1)
          | _, _ => pure ()

  -- 15d3b. Color choice + hexproof from that color (`Mondo Gecko`)
  if let some (objStr, colTail) := (sl.splitFirstLow? " becomes the color of your choice and gains hexproof from that color").orElse
      (fun _ => sl.splitFirstLow? " become the color of your choice and gain hexproof from that color") then
    let (_, dur?) := peelTrailingDuration ("x" ++ colTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let (v, ctx2) := ctx1.allocVar
      return some (.bind v (.player (.choose .you .color))
        (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj
          (.all #[.modifyColors { colors := ColorSet.empty, mode := .set, useStepColor? := some v.idx },
                  .grantKeywords #[.hexproof (some (.color (.fromStep v)))]]))), false, ctx2)

  -- 15d3c. Color choice overwrite (`Illusion`, `Spiritmonger`: `"<obj> becomes the color of your choice [until end of turn]"`)
  if let some (objStr, colTail) := (sl.splitFirstLow? " becomes the color of your choice").orElse
      (fun _ => sl.splitFirstLow? " become the color of your choice") then
    let (_, dur?) := peelTrailingDuration ("x" ++ colTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let (v, ctx2) := ctx1.allocVar
      return some (.bind v (.player (.choose .you .color))
        (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj
          (.modifyColors { colors := ColorSet.empty, mode := .set, useStepColor? := some v.idx }))), false, ctx2)

  -- 15d3. Protection from colorless or color of your choice (`Giver of Runes`)
  if let some (objStr, protTail) := (sl.splitFirstLow? " gains protection from colorless or from the color of your choice").orElse
      (fun _ => sl.splitFirstLow? " gain protection from colorless or from the color of your choice") then
    let (_, dur?) := peelTrailingDuration ("x" ++ protTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let (v, ctx2) := ctx1.allocVar
      return some (.bind v (.player (.choose .you .colorOrColorless))
        (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.grantKeywords #[.protection (.colorOrColorlessFromStep v)]))), false, ctx2)
  if let some (objStr, protTail) := (sl.splitFirstLow? " gains protection from the chosen color or colorless").orElse
      (fun _ => (sl.splitFirstLow? " gain protection from the chosen color or colorless").orElse
        (fun _ => (sl.splitFirstLow? " gains protection from colorless or the chosen color").orElse
          (fun _ => sl.splitFirstLow? " gain protection from colorless or the chosen color"))) then
    let (_, dur?) := peelTrailingDuration ("x" ++ protTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let v := ctx1.lastActionVar?.getD ⟨0⟩
      return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.grantKeywords #[.protection (.colorOrColorlessFromStep v)])), false, ctx1)
  -- 15d3. Protection from color of its/their controller's choice (`Pale Wayfarer`)
  if let some (objStr, protTail) := (sl.splitFirstLow? " gains protection from the color of its controller's choice").orElse
      (fun _ => (sl.splitFirstLow? " gain protection from the color of their controller's choice").orElse
        (fun _ => sl.splitFirstLow? " gain protection from the color of its controller's choice")) then
    let (_, dur?) := peelTrailingDuration ("x" ++ protTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let (v, ctx2) := ctx1.allocVar
      return some (.bind v (.player (.choose (.controllerOf obj) .color))
        (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.grantKeywords #[.protection (.color (.fromStep v))]))), false, ctx2)
  -- 15d3. Protection from color of your choice / chosen color (`Borg Incursion`)
  if let some (objStr, protTail) := (sl.splitFirstLow? " gain protection from the color of your choice").orElse
      (fun _ => sl.splitFirstLow? " gains protection from the color of your choice") then
    let (_, dur?) := peelTrailingDuration ("x" ++ protTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let (v, ctx2) := ctx1.allocVar
      return some (.bind v (.player (.choose .you .color))
        (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.grantKeywords #[.protection (.color (.fromStep v))]))), false, ctx2)
  if let some (objStr, protTail) := (sl.splitFirstLow? " gain protection from the chosen color").orElse
      (fun _ => sl.splitFirstLow? " gains protection from the chosen color") then
    let (_, dur?) := peelTrailingDuration ("x" ++ protTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let colRef : ColorRef := match ctx1.lastActionVar? with | some v => .fromStep v | none => .chosenOnSource
      return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.grantKeywords #[.protection (.color colRef)])), false, ctx1)
  -- Pippin, Guard of the Citadel: protection from card type of your choice / chosen card type
  if let some (objStr, protTail) := (sl.splitFirstLow? " gains protection from the card type of your choice").orElse
      (fun _ => sl.splitFirstLow? " gain protection from the card type of your choice") then
    let (_, dur?) := peelTrailingDuration ("x" ++ protTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let (v, ctx2) := ctx1.allocVar
      return some (.bind v (.player (.choose .you (.cardType #[])))
        (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.grantKeywords #[.protection (.cardTypeFromStep v)]))), false, ctx2)
  if let some (objStr, protTail) := (sl.splitFirstLow? " gains protection from the chosen card type").orElse
      (fun _ => sl.splitFirstLow? " gain protection from the chosen card type") then
    let (_, dur?) := peelTrailingDuration ("x" ++ protTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let pq : ProtectionQuality := match ctx1.lastActionVar? with | some v => .cardTypeFromStep v | none => .chosenCardType
      return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.grantKeywords #[.protection pq])), false, ctx1)
  -- Éowyn, Fearless Knight: protection from each of that creature's colors
  if let some (objStr, protTail) := (sl.splitFirstLow? " gain protection from each of that creature's colors").orElse
      (fun _ => (sl.splitFirstLow? " gains protection from each of that creature's colors").orElse
        (fun _ => (sl.splitFirstLow? " gain protection from each of that permanent's colors").orElse
          (fun _ => (sl.splitFirstLow? " gains protection from each of that permanent's colors").orElse
            (fun _ => (sl.splitFirstLow? " gain protection from each of target's colors").orElse
              (fun _ => sl.splitFirstLow? " gains protection from each of target's colors"))))) then
    let (_, dur?) := peelTrailingDuration ("x" ++ protTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let refObj := ctx1.lastSubject?.getD (.target (ctx1.lastTargetSlot?.getD 0))
      return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.grantKeywords #[.protection (.eachColorOf refObj)])), false, ctx1)
  return none

@[noinline] private def parseSubjectPlayerRestrictionRule? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  -- 15e. `"<player> can't attack [dur]"` / `"<player> can't cast ..."` / `"<player> can't activate abilities"` / `"<player> plays with their hand revealed"` / `"you may play lands and cast spells from <player>'s hand"`
  if let some (whoStr, tail) := sl.splitFirstLow? " can't gain life" then
    let (core, dur?) := peelTrailingDuration ("x " ++ tail) (some ctx)
    if cleanClause core == "x" then
      let wl := lower whoStr
      if wl == "they" || wl == "that player" || wl == "that opponent" || wl == "target player" ||
          wl == "target opponent" || wl == "your opponents" || wl == "players" || wl == "a player" || wl == "you" then
        let (pf, ctx1) : PlayerFilter × DiscourseCtx :=
          match parsePlayerFilter? whoStr with
          | some pf0 => (pf0, ctx)
          | none =>
            match parsePlayerWithCtx ctx whoStr with
            | some (who, c1) => ({ relation := .anyPlayer, pred := .matchesExpr who }, { c1 with lastPlayer? := some who })
            | none => (.any, ctx)
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.cantGainLife pf))), false, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? " can't attack" then
    let (core, dur?) := peelTrailingDuration ("x " ++ tail) (some ctx)
    if cleanClause core == "x" then
      let wl := lower whoStr
      if wl == "they" || wl == "that player" || wl == "that opponent" || wl == "target player" || wl == "target opponent" || wl == "the active player" then
        if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
          return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.cantAttack { relation := .anyPlayer, pred := .matchesExpr who }))), false, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? " can't cast spells or activate abilities and plays with their hand revealed" then
    let (_, dur?) := peelTrailingDuration ("x " ++ tail) (some ctx)
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      let pf : PlayerFilter := { relation := .anyPlayer, pred := .matchesExpr who }
      let dur := dur?.getD .untilEndOfTurn
      return some (.seq #[
        .installEffect (.applyRule dur (.player (.cantCastSpells pf .anyObject))),
        .installEffect (.applyRule dur (.player (.cantActivateAbilities pf))),
        .installEffect (.applyRule dur (.player (.playWithHandRevealed pf)))
      ], false, { ctx1 with lastPlayer? := some who })
  if let some (whoStr, gainTail) := (sl.splitFirstLow? " gains control of ").orElse
      (fun _ => sl.splitFirstLow? " gain control of ") then
    let (objStr, dur?) := peelTrailingDuration gainTail (some ctx)
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some (obj, ctx2) := parseObjWithCtx { ctx1 with lastPlayer? := some who } objStr then
        return some (.installEffect (.applyContinuous (dur?.getD .indefinite) obj (.gainControl who)), true, { ctx2 with lastSubject? := some obj, lastPlayer? := some who, lastActionWasControl := true })
  if let some (whoStr, tail) := sl.splitFirstLow? " can't cast " then
    let (core, dur?) := peelTrailingDuration tail (some ctx)
    let (coreSpell, onlyOutsideZone?) : String × Option ZoneKind :=
      match (dropSuffixCI? core " from anywhere other than their hands").orElse
          (fun _ => (dropSuffixCI? core " from anywhere other than their hand").orElse
            (fun _ => dropSuffixCI? core " from anywhere other than your hand")) with
      | some pre => (pre, some .hand)
      | none => (core, none)
    if let some pStr := (dropSuffixCI? coreSpell " spells").orElse
        (fun _ => (dropSuffixCI? coreSpell " spell").orElse
          (fun _ => if lower coreSpell == "spells" then some "" else none)) then
      let (pf, ctx1) : PlayerFilter × DiscourseCtx :=
        match parsePlayerFilter? whoStr with
        | some pf0 => (pf0, ctx)
        | none =>
          match parsePlayerWithCtx ctx whoStr with
          | some (who, c1) => ({ relation := .anyPlayer, pred := .matchesExpr who }, { c1 with lastPlayer? := some who })
          | none => (.any, ctx)
      let pred :=
        if pStr.isEmpty then .anyObject
        else match (parseNounPhrase (pStr ++ " spell")).map (·.filter.pred) |>.getD .anyObject with
          | .isKind .spell => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
          | other => other
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.cantCastSpells pf pred onlyOutsideZone?))), false, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? " can't play cards from " then
    let (core, dur?) := peelTrailingDuration tail (some ctx)
    let z? : Option ZoneKind :=
      match lower (cleanClause core) with
      | "their hand" | "their hands" | "your hand" | "hand" => some .hand
      | "their graveyard" | "their graveyards" | "your graveyard" | "graveyard" => some .graveyard
      | "exile" => some .exile
      | "their library" | "their libraries" | "your library" | "library" => some .library
      | _ => none
    if let some z := z? then
      let (pf, ctx1) : PlayerFilter × DiscourseCtx :=
        match parsePlayerFilter? whoStr with
        | some pf0 => (pf0, ctx)
        | none =>
          match parsePlayerWithCtx ctx whoStr with
          | some (who, c1) => ({ relation := .anyPlayer, pred := .matchesExpr who }, { c1 with lastPlayer? := some who })
          | none => (.any, ctx)
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.cantPlayFromZone pf z))), false, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? " can't block with more than " then
    let (core, dur?) := peelTrailingDuration tail (some ctx)
    let nWord := (splitWordsRaw core).getD 0 ""
    if let some n := parseNatWord? nWord then
      let (pf, ctx1) : PlayerFilter × DiscourseCtx :=
        match parsePlayerFilter? whoStr with
        | some pf0 => (pf0, ctx)
        | none =>
          match parsePlayerWithCtx ctx whoStr with
          | some (who, c1) => ({ relation := .anyPlayer, pred := .matchesExpr who }, { c1 with lastPlayer? := some who })
          | none => (.opponent, ctx)
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfCombat) (.combat (.maxBlockersPerPlayer pf n))), false, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? " can't activate abilities" then
    let (_, dur?) := peelTrailingDuration ("x " ++ tail) (some ctx)
    let (pf, ctx1) : PlayerFilter × DiscourseCtx :=
      match parsePlayerFilter? whoStr with
      | some pf0 => (pf0, ctx)
      | none =>
        match parsePlayerWithCtx ctx whoStr with
        | some (who, c1) => ({ relation := .anyPlayer, pred := .matchesExpr who }, { c1 with lastPlayer? := some who })
        | none => (.any, ctx)
    return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.cantActivateAbilities pf))), false, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? " plays with their hand revealed" then
    let (_, dur?) := peelTrailingDuration ("x " ++ tail) (some ctx)
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      let pf : PlayerFilter := { relation := .anyPlayer, pred := .matchesExpr who }
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.playWithHandRevealed pf))), false, { ctx1 with lastPlayer? := some who })
  if let some restPlay := (sl.dropPrefixLow? "you may play lands and cast spells from ").orElse
      (fun _ => sl.dropPrefixLow? "you may play cards from ") then
    let (core, dur?) := peelTrailingDuration restPlay (some ctx)
    if let some whoRaw := dropSuffixCI? core " hand" then
      if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
        let pf : PlayerFilter := { relation := .anyPlayer, pred := .matchesExpr who }
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn)
          (.play (.mayPlayFrom .you .hand .anyObject (landsAllowed := true) (zoneOwner? := some pf)))),
          false, { ctx1 with lastPlayer? := some who })
  return none

@[noinline] private def parseSubjectAttackRestrictionRule? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some (scopeStr, tail) := sl.splitFirstLow? " assign combat damage equal to toughness if greater" then
    let (_, dur?) := peelTrailingDuration ("x" ++ tail) (some ctx)
    if let some np := parseNounPhrase scopeStr then
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.combat (.assignCombatDamageByToughness np.filter true))), false, ctx)
  -- Plagon, Lord of the Beach: `"<obj> assigns combat damage equal to its toughness rather than its power[ this turn]"`
  if let some (scopeStr, tail) := (sl.splitFirstLow? " assigns combat damage equal to its toughness rather than its power").orElse
      (fun _ => (sl.splitFirstLow? " assign combat damage equal to their toughness rather than their power").orElse
        (fun _ => sl.splitFirstLow? " assign combat damage equal to toughness")) then
    if !(lower tail).startsWith " if greater" then
      let (_, dur?) := peelTrailingDuration ("x" ++ tail) (some ctx)
      let scopeAndCtx? : Option (ObjectFilter × DiscourseCtx) :=
        match parseObjWithCtx ctx scopeStr with
        | some (.target i, c1) => some ({ zones := .battlefield, pred := .sameAs (.target i) }, c1)
        | some (.this, c1) => some ({ zones := .battlefield, pred := .sameAs .this }, c1)
        | some (.inZones zs p, c1) => some ({ zones := zs, pred := p }, c1)
        | _ => (parseNounPhrase scopeStr).map fun np => (np.filter, ctx)
      if let some (sc, ctx1) := scopeAndCtx? then
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.combat (.assignCombatDamageByToughness sc false))), false, ctx1)
  -- Maraleaf Rider / CR 702.39a Provoke:
  -- `"[choose to have | have ]<obj> blocks/block <target> [this turn | this combat] if able"`
  if let some (blkStr0, tail0) := (sl.splitFirstLow? " blocks ").orElse (fun _ => sl.splitFirstLow? " block ") then
    if let some beforeAble := dropSuffixCI? tail0 " if able" then
      let (tgtObjStr, dur?) := peelTrailingDuration beforeAble (some ctx)
      if !tgtObjStr.isEmpty then
        let blkStr :=
          ((dropPrefixCI? blkStr0 "choose to have ").orElse (fun _ => dropPrefixCI? blkStr0 "have ")).getD blkStr0
        if let some (blkObj, ctx1) := parseObjWithCtx ctx blkStr then
          let ctxForTgt :=
            if ctx.isTrigger && !ctx.isSelfTrigger &&
                (ctx.lastSubject?.isNone || ctx.lastSubject? == some .this) then
              { ctx1 with lastSubject? := ctx.lastSubject?, lastTargetSlot? := ctx.lastTargetSlot? }
            else ctx1
          if let some (tgtObj, ctx2) := parseObjWithCtx ctxForTgt tgtObjStr then
            let blkSubj : StaticSubject :=
              match blkObj with
              | .this => .self
              | .target i => .matching { zones := .battlefield, pred := .sameAs (.target i) }
              | .inZones zs p => .matching { zones := zs, pred := p }
              | _ => .self
            return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.combat (.mustBlockObject blkSubj tgtObj))), false, ctx2)
  -- Arcane Lighthouse: `"<scope> lose <kws1> and can't have <kws2>"` / `"<scope> can't have <kws>"`
  if let some (scopeStr, loseTail) := (sl.splitFirstLow? " lose ").orElse (fun _ => sl.splitFirstLow? " loses ") then
    if let some (kws1Str, kws2Tail) := splitFirstUnquotedCI? loseTail " and can't have " then
      let (kws2Str, dur?) := peelTrailingDuration kws2Tail (some ctx)
      let kws2Norm := kws2Str.replace ", or " ", " |>.replace " or " " and "
      match parseNounPhrase scopeStr, parseKeywordList? kws1Str, parseKeywordList? kws2Norm with
      | some np, some kws1, some kws2 =>
        let dur := dur?.getD .untilEndOfTurn
        return some (.seq #[
          .installEffect (.applyContinuous dur (.inZones np.filter.zones np.filter.pred) (.loseKeywords kws1)),
          .installEffect (.applyRule dur (.game (.cantHaveKeywords np.filter kws2)))
        ], false, ctx)
      | _, _, _ => pure ()
  if let some (scopeStr, cantTail) := sl.splitFirstLow? " can't have " then
    let (kwsStr, dur?) := peelTrailingDuration cantTail (some ctx)
    let kwsNorm := kwsStr.replace ", or " ", " |>.replace " or " " and "
    match parseNounPhrase scopeStr, parseKeywordList? kwsNorm with
    | some np, some kws =>
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.game (.cantHaveKeywords np.filter kws))), false, ctx)
    | _, _ => pure ()
  if let some (atkStr, tail) := sl.splitFirstLow? " can't attack you or " then
    if let some (pwPart, taxPart) := splitFirstUnquotedCI? tail " unless " then
      if let some (_, costStr) := splitFirstUnquotedCI? taxPart " pays " then
        let (pwClean, dur?) := peelTrailingDuration pwPart (some ctx)
        match parseNounPhrase atkStr, parseNounPhrase pwClean, parseCostSpec costStr with
        | some atkNp, some pwNp, some cs =>
          return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.all #[
            .combat (.attackTax atkNp.filter.pred .you cs),
            .combat (.attackPlaneswalkerTax atkNp.filter.pred pwNp.filter.pred cs)
          ])), false, ctx)
        | _, _, _ => pure ()
    else
      let (pwClean0, dur?) := peelTrailingDuration tail (some ctx)
      let (pwClean, durEff) :=
        match dropSuffixCI? pwClean0 " during their next turn" with
        | some pre => (pre, match parsePlayerWithCtx ctx atkStr with | some (w, _) => DurationExpr.untilEndOfNextTurnOf w | none => dur?.getD .untilEndOfTurn)
        | none => (pwClean0, dur?.getD .untilEndOfTurn)
      if lower (cleanClause atkStr) == "they" && ctx.lastPlayer?.isNone && ctx.triggerPlayerRole?.isNone then
        if let some anaphObj := ctx.resolveObjectAnaphor? atkStr then
          if let some pwNp := parseNounPhrase pwClean then
            return some (.installEffect (.applyContinuous durEff anaphObj
              (.applyRule (.combat (.cantAttackPlayer .anyObject .you (some pwNp.filter.pred) true)))), false, ctx)
      if let some (who, ctx1) := parsePlayerWithCtx ctx atkStr then
        if who != .you then
          if let some pwNp := parseNounPhrase pwClean then
            return some (.installEffect (.applyRule durEff
              (.combat (.cantAttackPlayer (.all #[.hasType .creature, .controlledBy (.ofExpr who)]) .you (some pwNp.filter.pred) true))), false, ctx1)
      if let some anaphObj := ctx.resolveObjectAnaphor? atkStr then
        if let some pwNp := parseNounPhrase pwClean then
          return some (.installEffect (.applyContinuous durEff anaphObj
            (.applyRule (.combat (.cantAttackPlayer .anyObject .you (some pwNp.filter.pred) true)))), false, ctx)
      match parseNounPhrase atkStr, parseNounPhrase pwClean with
      | some atkNp, some pwNp =>
        let atkPred :=
          match ctx.lastPlayer?.orElse (fun _ => ctx.triggerPlayerRole?) with
          | some lp =>
            ({ onObjectPred := fun
                | .controlledBy { relation := .anyPlayer, pred := .thatPlayer } => .controlledBy (.ofExpr lp)
                | p => p } : ExprTransform).mapObjectPred atkNp.filter.pred
          | none => atkNp.filter.pred
        return some (.installEffect (.applyRule durEff
          (.combat (.cantAttackPlayer atkPred .you (some pwNp.filter.pred) true))), false, ctx)
      | _, _ => pure ()
  if let some (atkStr, tail) := sl.splitFirstLow? " can't attack you" then
    let tLow := lower tail
    if tail.isEmpty || tLow.startsWith "until " || tLow.startsWith "this turn" || tLow.startsWith "for " then
      let (_, dur?) := peelTrailingDuration ("x " ++ tail) (some ctx)
      if let some atkNp := parseNounPhrase atkStr then
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn)
          (.combat (.cantAttackPlayer atkNp.filter.pred .you none true))), false, ctx)
  if let some (atkStr, tail) := sl.splitFirstLow? " can't attack " then
    let (pwClean, dur?) := peelTrailingDuration tail (some ctx)
    let pwLow := lower pwClean
    if !pwClean.isEmpty && !pwLow.startsWith "alone" && !pwLow.startsWith "unless " && !pwLow.startsWith "or " then
      if let some anaphObj := ctx.resolveObjectAnaphor? atkStr then
        if let some pwNp := parseNounPhrase pwClean then
          return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) anaphObj
            (.applyRule (.combat (.cantAttackPlayer .anyObject .you (some pwNp.filter.pred) false)))), false, ctx)
      match parseNounPhrase atkStr, parseNounPhrase pwClean with
      | some atkNp, some pwNp =>
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn)
          (.combat (.cantAttackPlayer atkNp.filter.pred .you (some pwNp.filter.pred) false))), false, ctx)
      | _, _ => pure ()
  return none

/-- Subject-verb rule-modifying clauses (Sections 15d2, 15d3, 15e):
shared keywords, protection from chosen color, `can't attack`, `can't cast`,
`can't activate abilities`, `plays with their hand revealed`, `may play lands and cast spells from ...`,
`assign combat damage equal to toughness`, `can't attack you [or ...]`. -/
def parseSubjectRuleMod? (ctx : DiscourseCtx) (_norm : String) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) :=
  (parseSubjectSharedOrProtRule? ctx sl).orElse fun _ =>
  (parseSubjectPlayerRestrictionRule? ctx sl).orElse fun _ =>
  parseSubjectAttackRestrictionRule? ctx sl

/-- Subject-verb continuous-modification clauses (Sections 15f `can't become untapped`,
15g, 15g2, 15h, 15i): `<obj> can't become untapped`, `<obj> gains your choice of ...`,
`<obj> gains flashback`, `<obj>'s base power and toughness become ...`, and
`<obj> <ContinuousMod> [dur]`. -/
def parseSubjectContinuousMod? (qp : QuotedAbilityParsers) (ctx : DiscourseCtx)
    (norm : String) (sl : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some (objStr, perpTail) := sl.splitFirstLow? " perpetually " then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      if let some (cm, ctx2) := parseContinuousMod? qp ctx1 perpTail then
        let lastSubj' :=
          match obj with
          | .target _ | .attachedHost | .this | .triggerSubject | .allTargets => some obj
          | _ => ctx2.lastSubject?
        return some (.installEffect (.applyContinuous .perpetual obj cm), false, { ctx2 with lastSubject? := lastSubj' })
  if let some (objStr, untapTail) := sl.splitFirstLow? " can't become untapped" then
    let (_, dur?) := peelTrailingDuration ("x " ++ untapTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.applyRule (.game (.cantBecomeUntapped .self)))), false, ctx1)
  if let some (objStr, phaseTail) := sl.splitFirstLow? " can't phase in" then
    let (_, dur?) := peelTrailingDuration ("x " ++ phaseTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let pred : ObjectPred :=
        match obj with
        | .target i => .sameAs (.target i)
        | .stepObjects v => .sameAs (.stepVar v)
        | .this => .sameAs .this
        | .inZones _ p => p
        | .allTargets => .sameAs (.target 0)
        | _ => .sameAs .triggerSubject
      return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.game (.cantPhaseIn { zones := .battlefield, pred }))), false, ctx1)
  if let some (objStr, cowTail) := (sl.splitFirstLow? " can't block this turn and becomes ").orElse
      (fun _ => sl.splitFirstLow? " can't block and becomes ") then
    let (bodyCore, dur?) := peelTrailingDuration cowTail (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      let bodyMod? :=
        (parseContinuousMod? qp ctx1 ("becomes " ++ bodyCore)).orElse fun _ =>
          parseContinuousMod? qp ctx1 ("becomes a " ++ bodyCore)
      if let some (cm, ctx2) := bodyMod? then
        return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj
          (.all #[.applyRule (.combat (.cantBlock .self none)), cm])), false, ctx2)
  if let some (objStr, _) := (sl.splitFirstLow? " doesn't untap during its controller's next untap step").orElse
      (fun _ => (sl.splitFirstLow? " don't untap during their controllers' next untap steps").orElse
        (fun _ => sl.splitFirstLow? " don't untap during their controller's next untap step")) then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.installEffect (.applyContinuous .untilControllersNextUntap obj (.applyRule (.game (.doesntUntapDuringUntapStep .self)))), false, ctx1)
  if let some (objStr, tailDef) := sl.splitFirstLow? " can attack " then
    let tdLow := lower tailDef
    if tdLow == "as though it didn't have defender" || tdLow == "this turn as though it didn't have defender" ||
        tdLow == "as though they didn't have defender" || tdLow == "this turn as though they didn't have defender" then
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.installEffect (.applyContinuous .untilEndOfTurn obj (.applyRule (.combat (.attackDespiteDefender .self)))), false, ctx1)

  -- 15g. `"<obj> [gets +P/+T and ]gains your choice of <kw1>, <kw2>, or <kw3> until end of turn"`
  if let some (preChoice, choiceRest) := sl.splitFirstLow? " and gains your choice of " then
    let (kwOrStr, dur?) := peelTrailingDuration choiceRest (some ctx)
    let kwNorm := kwOrStr.replace ", or " ", " |>.replace " or " ", "
    let kwParts := kwNorm.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    let kws := kwParts.filterMap parseKeywordAbility |>.toArray
    if kws.size >= 2 && kws.size == kwParts.length then
      if let some (objStr, ptStr) := (LowerSlice.of preChoice).splitFirstLow? " gets " then
        if let some (pv, tv) := parsePTDeltaExpr? ptStr then
          if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
            return some (.seq #[
              .installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.modifyPT pv tv)),
              .player (.choose .you (.keyword kws (some obj)))
            ], false, ctx1)
  if let some (objStr, choiceRest) := sl.splitFirstLow? " gains your choice of " then
    let (kwOrStr, _) := peelTrailingDuration choiceRest (some ctx)
    let kwNorm := kwOrStr.replace ", or " ", " |>.replace " or " ", "
    let kwParts := kwNorm.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    let kws := kwParts.filterMap parseKeywordAbility |>.toArray
    if kws.size >= 2 && kws.size == kwParts.length then
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.player (.choose .you (.keyword kws (some obj))), false, ctx1)

  -- 15g2. `"<obj> gains flashback/harmonize [cost] until end of turn"`
  if let some (objStr, fbTail) := sl.splitFirstLow? " gains flashback" then
    let (fbCore, dur?) := peelTrailingDuration ("x " ++ fbTail) (some ctx)
    let costStr := ((dropPrefixCI? fbCore "x ").orElse fun _ => dropPrefixCI? fbCore "x") |>.getD "" |>.trimAscii.copy
    let altCost? := if costStr.isEmpty then none else (parseManaCost? costStr).map CostSpec.ofMana
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.stack (.mayCastOrPlay obj { duration := dur?.getD .untilEndOfTurn, landsAllowed := false, asFlashback := true, altCost? }), false, ctx1)
  if let some (objStr, harmTail) := sl.splitFirstLow? " gains harmonize" then
    let (_, dur?) := peelTrailingDuration ("x " ++ harmTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.stack (.mayCastOrPlay obj { duration := dur?.getD .untilEndOfTurn, landsAllowed := false, asHarmonize := true }), false, ctx1)
  if let some (objStr, embTail) := (sl.splitFirstLow? " gains embalm").orElse (fun _ => sl.splitFirstLow? " gain embalm") then
    let (_, dur?) := peelTrailingDuration ("x " ++ embTail) (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj .grantEmbalmEqualManaCost), false, ctx1)
  if let some (objStr, scavTail) := (sl.splitFirstLow? " gains scavenge").orElse (fun _ => sl.splitFirstLow? " gain scavenge") then
    let (scavCore, dur?) := peelTrailingDuration ("x " ++ scavTail) (some ctx)
    if scavCore.trimAscii.copy == "x" then
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj .grantScavengeEqualManaCost), false, ctx1)

  -- 15g3. `"<obj> gains/has all activated abilities of <src> [dur]"` (Quicksilver Elemental, Havengul Lich)
  -- and `"<obj> gains/has each activated ability of <src> [dur]"` (canonical round-trip for `.copyActivatedFromExpr`)
  let copyActSplit? : Option (String × String × Bool) :=
    ((sl.splitFirstLow? " gains all activated abilities of ").map fun (a, b) => (a, b, false)).orElse fun _ =>
    ((sl.splitFirstLow? " has all activated abilities of ").map fun (a, b) => (a, b, false)).orElse fun _ =>
    ((sl.splitFirstLow? " gains each activated ability of ").map fun (a, b) => (a, b, true)).orElse fun _ =>
    (sl.splitFirstLow? " has each activated ability of ").map fun (a, b) => (a, b, true)
  if let some (objStr, copyRest0, preferExpr) := copyActSplit? then
    let (copyRest, onceEachTurn) :=
      match splitFirstCI? copyRest0 ". you may activate each of those abilities only once each turn" with
      | some (pre, _) => (pre, true)
      | none => (copyRest0, false)
    let (srcStr, dur?) := peelTrailingDuration copyRest (some ctx)
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      if let some (srcObj, ctx2) := parseObjWithCtx ctx1 srcStr then
        if preferExpr || onceEachTurn then
          return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.copyActivatedFromExpr srcObj onceEachTurn)), false, ctx2)
        match srcObj with
        | .target i =>
          let srcFilter : ObjectFilter := { zones := .battlefield, pred := .sameAs (.target i) }
          return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.copyActivatedFrom srcFilter)), false, ctx2)
        | .inZones zs pred =>
          let srcFilter : ObjectFilter := { zones := zs, pred }
          return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.copyActivatedFrom srcFilter)), false, ctx2)
        | _ =>
          return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.copyActivatedFromExpr srcObj false)), false, ctx2)

  -- 15h. `"[have] <obj>'s base power and toughness become [equal to ...] [dur]"`
  -- and `"[have] the base power and toughness of <obj> become equal to <src>'s power and toughness [dur]"` (`Tanazir Quandrix`)
  -- and `"[have] the base power and toughness of <obj> become X/X [dur], where X is <val>"` (`Unruly Krasis`)
  let basePtNorm0 := (sl.dropPrefixLow? "have ").getD norm
  let (basePtNorm, whereXPt?) : String × Option ValueExpr :=
    match splitFirstUnquotedCI? basePtNorm0 ", where x is " with
    | some (lhs, rhs) => (lhs, parseValueWithCtx ctx rhs)
    | none => (basePtNorm0, none)
  let (corePt, durPt?) := peelTrailingDuration basePtNorm (some ctx)
  let cpSl := LowerSlice.of corePt
  if let some ofRest := cpSl.dropPrefixLow? "the base power and toughness of " then
    if let some (objStr, ptStr) := (splitFirstUnquotedCI? ofRest " become ").orElse (fun _ => splitFirstUnquotedCI? ofRest " becomes ") then
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        if let some eqRest := dropPrefixCI? ptStr "equal to " then
          if let some srcStr := dropSuffixCI? eqRest "'s power and toughness" then
            if let some (srcObj, ctx2) := parseObjWithCtx ctx1 srcStr then
              return some (.installEffect (.applyContinuous (durPt?.getD .untilEndOfTurn) obj
                (.setBasePT (some (.objectStat .power srcObj)) (some (.objectStat .toughness srcObj)))), false, ctx2)
          if let some srcStr := dropSuffixCI? eqRest "'s power" then
            if let some (srcObj, ctx2) := parseObjWithCtx ctx1 srcStr then
              return some (.installEffect (.applyContinuous (durPt?.getD .untilEndOfTurn) obj
                (.setBasePT (some (.objectStat .power srcObj)) (some (.objectStat .power srcObj)))), false, ctx2)
        match ptStr.splitOn "/" with
        | [p0, p1] =>
          match parseCountVal? p0, parseCountVal? p1 with
          | some pv0, some tv0 =>
            let pv := match whereXPt?, pv0 with | some xv, .chosenX => xv | _, v => v
            let tv := match whereXPt?, tv0 with | some xv, .chosenX => xv | _, v => v
            return some (.installEffect (.applyContinuous (durPt?.getD .untilEndOfTurn) obj
              (.setBasePT (some pv) (some tv))), false, ctx1)
          | _, _ => pure ()
        | _ => pure ()
  if let some (objStr, pStr) := (cpSl.splitFirstLow? "'s base power becomes ").orElse
      (fun _ => cpSl.splitFirstLow? "'s base power become ") then
    let objClean := if lower objStr == "its" then "it" else objStr
    if let some (obj, ctx1) := parseObjWithCtx ctx objClean then
      let valStr := (dropPrefixCI? pStr "equal to ").getD pStr
      if let some pv := parseValueWithCtx ctx1 valStr then
        return some (.installEffect (.applyContinuous (durPt?.getD .untilEndOfTurn) obj
          (.setBasePT (some pv) none)), false, ctx1)
  if let some (objStr, ptStr) := (cpSl.splitFirstLow? "'s base power and toughness become ").orElse
      (fun _ => cpSl.splitFirstLow? " base power and toughness become ") then
    let objClean := if lower objStr == "its" then "it" else objStr
    if let some (obj, ctx1) := parseObjWithCtx ctx objClean then
      if let some eqRest := dropPrefixCI? ptStr "equal to " then
        if let some srcStr := dropSuffixCI? eqRest "'s power and toughness" then
          if let some (srcObj, ctx2) := parseObjWithCtx ctx1 srcStr then
            return some (.installEffect (.applyContinuous (durPt?.getD .untilEndOfTurn) obj
              (.setBasePT (some (.objectStat .power srcObj)) (some (.objectStat .toughness srcObj)))), false, ctx2)
      match ptStr.splitOn "/" with
      | [p0, p1] =>
        match parseCountVal? p0, parseCountVal? p1 with
        | some pv, some tv =>
          return some (.installEffect (.applyContinuous (durPt?.getD .indefinite) obj (.setBasePT (some pv) (some tv))), false, ctx1)
        | _, _ => pure ()
      | _ => pure ()

  -- 15i. Continuous modification on `<obj> <ContinuousMod> [dur]` (expanding `"they're "` / `"it's "`)
  let normExp :=
    if let some r := sl.dropPrefixLow? "they're " then "they are " ++ r
    else if let some r := sl.dropPrefixLow? "it's " then "it is " ++ r
    else norm
  let (coreNoDur, dur?) := peelTrailingDuration normExp (some ctx)
  let cndSl := LowerSlice.of coreNoDur
  -- Quantified `"<creatures> can't block [this turn]"` -> CR 611.2c rule-modifying effect
  if let some cbSubj := cndSl.dropSuffixLow? " can't block" then
    let cbl := lower cbSubj
    if !cbl.contains "target " && !DiscourseCtx.isSelfPhrase cbl && (ctx.resolveObjectAnaphor? cbSubj).isNone then
      if let some np := parseNounPhrase cbSubj then
        let flt : ObjectFilter :=
          match ctx.lastActionVar? with
          | some v =>
            let pred' := ({ onParityRef := fun | .chosenOnSource => .fromStep v | pr => pr } : ExprTransform).mapObjectPred np.filter.pred
            { np.filter with pred := pred' }
          | none => np.filter
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn)
          (.combat (.cantBlock (.matching flt) none))), false, ctx)
  -- Illusionist's Gambit: `"<obj> attacks/attack that combat if able"`
  if let some objStr := (cndSl.dropSuffixLow? " attacks that combat if able").orElse
      (fun _ => cndSl.dropSuffixLow? " attack that combat if able") then
    if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
      return some (.installEffect (.applyContinuous .duringNextCombat obj (.applyRule (.combat (.attacksEachCombatIfAble .self none none)))), false, ctx1)
  -- Resolution-time P/T choice (`Liliana of the Dark Realms` -3: `"Target creature gets +X/+X or -X/-X until end of turn"`)
  if let some (objStr, ptOrTail) := (cndSl.splitFirstLow? " gets ").orElse (fun _ => cndSl.splitFirstLow? " get ") then
    if let some (pt1Str, pt2Str) := splitFirstUnquotedCI? ptOrTail " or " then
      match parsePTDeltaExpr? pt1Str, parsePTDeltaExpr? pt2Str with
      | some (p1, t1), some (p2, t2) =>
        if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
          let dur := dur?.getD .untilEndOfTurn
          let ms : ModalSpec := {
            minModes := .const 1
            maxModes := .const 1
            chooseAtResolution := true
            modes := #[
              { body := .installEffect (.applyContinuous dur obj (.modifyPT p1 t1)) },
              { body := .installEffect (.applyContinuous dur obj (.modifyPT p2 t2)) }
            ]
          }
          return some (.chooseModes ms, false, ctx1)
      | _, _ => pure ()
  -- Resolution-time keyword-loss choice (`Urborg`: `"Target creature loses first strike or swampwalk until end of turn"`)
  if let some (objStr, kwOrTail) := (cndSl.splitFirstLow? " loses ").orElse (fun _ => cndSl.splitFirstLow? " lose ") then
    if let some (kw1Str, kw2Str) := splitFirstUnquotedCI? kwOrTail " or " then
      match parseKeywordAbility kw1Str, parseKeywordAbility kw2Str with
      | some k1, some k2 =>
        if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
          let dur := dur?.getD .untilEndOfTurn
          let ms : ModalSpec := {
            minModes := .const 1
            maxModes := .const 1
            chooseAtResolution := true
            modes := #[
              { body := .installEffect (.applyContinuous dur obj (.loseKeywords #[k1])) },
              { body := .installEffect (.applyContinuous dur obj (.loseKeywords #[k2])) }
            ]
          }
          return some (.chooseModes ms, false, ctx1)
      | _, _ => pure ()
  for (vSep, verb) in subjectContModVerbSeps do
    if let some (objStr, modTail) := cndSl.splitFirstLow? vSep then
      let resolvedObj? : Option (ObjectExpr × DiscourseCtx) :=
        if lower objStr == "that nonland card" then
          match ctx.lastActionVar?, ctx.lastRevealUntilPred? with
          | some v, some pred => some (.filter (.stepObjects v) pred, ctx)
          | some v, none => some (.filter (.stepObjects v) (.not (.hasType .land)), ctx)
          | _, _ => parseObjWithCtx ctx objStr
        else parseObjWithCtx ctx objStr
      if let some (obj, ctx1) := resolvedObj? then
        if let some (cm, ctx2) := parseContinuousMod? qp ctx1 (verb ++ " " ++ modTail) then
          let dur :=
            match dur? with
            | some d => d
            | none =>
              let unquotedTail := Id.run do
                let mut out := ""
                let mut inQ := false
                for ch in modTail.toList do
                  if ch == '"' then inQ := !inQ
                  else if !inQ then out := out.push ch
                return out
              let ml := lower unquotedTail
              if ml.contains "until end of turn" || ml.contains "this turn" then .untilEndOfTurn
              else match cm with | .modifyPT _ _ => .untilEndOfTurn | _ => .indefinite
          let lastSubj' :=
            match obj with
            | .target _ | .attachedHost | .this | .triggerSubject | .allTargets => some obj
            | .inZones .. => if ctx2.lastSubject?.isNone then some obj else ctx2.lastSubject?
            | _ => ctx2.lastSubject?
          let bindable :=
            match obj, cm with
            | .inZones .., .loseAllAbilities => true
            | _, _ => false
          return some (.installEffect (.applyContinuous dur obj cm), bindable, { ctx2 with lastSubject? := lastSubj' })
  return none

end Mtg.Engine.Parser
