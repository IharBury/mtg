import Std.Data.HashMap
import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.KeywordGrammar
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.TokenEmblemGrammar
import Mtg.Engine.Card.Parser.RefObjCore

/-!
# Stage-4b-ii Continuous Modification Grammar (CR 611 / 613)

Compositional parsers for `ContinuousModification` clauses used by both
one-shot `InstallEffectOp.applyContinuous` instructions (`InstructionGrammar`,
`AtomicInstr/ContinuousRule`) and static continuous abilities (`StaticGrammar`):
- `parseContinuousModAtom?` (`gets +P/+T`, `gains <kws / "...">`, `loses all abilities`,
  `has base power and toughness P/T`, `becomes a <types> ...`, `becomes a copy of ...`,
  `can't be blocked` / `can't block` / `can't attack` / `is goaded` / `doesn't untap`).
- `parseContinuousMod?` — splits compound `"gets +2/+2 and gains flying and lifelink"`
  clauses into flattened `ContinuousModification.all`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

private def exactContinuousModMap : Std.HashMap String ContinuousModification :=
  Std.HashMap.ofList [
    ("loses all abilities", .loseAllAbilities),
    ("lose all abilities", .loseAllAbilities),
    ("loses all other abilities", .loseAllAbilities),
    ("lose all other abilities", .loseAllAbilities),
    ("loses all other card types and abilities", .loseAllAbilities),
    ("lose all other card types and abilities", .loseAllAbilities),
    ("has all creature types", .addAllCreatureTypes),
    ("have all creature types", .addAllCreatureTypes),
    ("gains all creature types", .addAllCreatureTypes),
    ("gain all creature types", .addAllCreatureTypes),
    ("is all creature types", .addAllCreatureTypes),
    ("are all creature types", .addAllCreatureTypes),
    ("is every creature type", .addAllCreatureTypes),
    ("are every creature type", .addAllCreatureTypes),
    ("is every basic land type in addition to its other types", .addAllBasicLandTypes),
    ("are every basic land type in addition to their other types", .addAllBasicLandTypes),
    ("are every basic land type in addition to its other types", .addAllBasicLandTypes),
    ("is every land type in addition to its other types", .addAllLandTypes),
    ("are every land type in addition to their other types", .addAllLandTypes),
    ("are every land type in addition to its other types", .addAllLandTypes),
    ("gains all basic land types", .modifyTypes { mode := .add, subtypes := #[.plains, .island, .swamp, .mountain, .forest] }),
    ("gain all basic land types", .modifyTypes { mode := .add, subtypes := #[.plains, .island, .swamp, .mountain, .forest] }),
    ("loses all creature types", .modifyTypes { mode := .add, removeAllCreatureTypes := true }),
    ("lose all creature types", .modifyTypes { mode := .add, removeAllCreatureTypes := true }),
    ("loses all land types", .loseAllLandTypes),
    ("lose all land types", .loseAllLandTypes),
    ("loses all land types and abilities", .all #[.loseAllLandTypes, .loseAllAbilities]),
    ("lose all land types and abilities", .all #[.loseAllLandTypes, .loseAllAbilities]),
    ("must be blocked if able", .applyRule (.combat (.mustBeBlockedIfAble .self))),
    ("must be blocked this turn if able", .applyRule (.combat (.mustBeBlockedIfAble .self))),
    ("must be blocked each combat this turn if able", .applyRule (.combat (.mustBeBlockedIfAble .self))),
    ("attacks or blocks this turn if able", .applyRule (.combat (.mustAttackOrBlockIfAble .self))),
    ("attack or block this turn if able", .applyRule (.combat (.mustAttackOrBlockIfAble .self))),
    ("attacks or blocks if able", .applyRule (.combat (.mustAttackOrBlockIfAble .self))),
    ("attacks or blocks each combat if able", .applyRule (.combat (.mustAttackOrBlockIfAble .self))),
    ("blocks this turn if able", .applyRule (.combat (.mustBlockIfAble .self))),
    ("block this turn if able", .applyRule (.combat (.mustBlockIfAble .self))),
    ("blocks if able", .applyRule (.combat (.mustBlockIfAble .self))),
    ("block if able", .applyRule (.combat (.mustBlockIfAble .self))),
    ("blocks each combat if able", .applyRule (.combat (.mustBlockIfAble .self))),
    ("block each combat if able", .applyRule (.combat (.mustBlockIfAble .self))),
    ("attacks this turn if able", .applyRule (.combat (.attacksEachCombatIfAble .self none none))),
    ("attack this turn if able", .applyRule (.combat (.attacksEachCombatIfAble .self none none))),
    ("attacks each combat if able", .applyRule (.combat (.attacksEachCombatIfAble .self none none))),
    ("attack each combat if able", .applyRule (.combat (.attacksEachCombatIfAble .self none none))),
    ("attacks a player each combat if able", .applyRule (.combat (.attacksEachCombatIfAble .self none none none none true))),
    ("attack a player each combat if able", .applyRule (.combat (.attacksEachCombatIfAble .self none none none none true))),
    ("is the chosen type in addition to its other types", .addChosenCreatureType),
    ("are the chosen type in addition to their other types", .addChosenCreatureType),
    ("are the chosen type in addition to its other types", .addChosenCreatureType),
    ("is the chosen creature type in addition to its other types", .addChosenCreatureType),
    ("are the chosen creature type in addition to their other types", .addChosenCreatureType),
    ("are the chosen creature type in addition to its other types", .addChosenCreatureType),
    ("is the chosen type", .setChosenBasicLandType),
    ("are the chosen type", .setChosenBasicLandType),
    ("gains this card's other abilities", .gainOtherAbilitiesOf .this),
    ("gain this card's other abilities", .gainOtherAbilitiesOf .this),
    ("gains this permanent's other abilities", .gainOtherAbilitiesOf .this),
    ("gain this permanent's other abilities", .gainOtherAbilitiesOf .this),
    ("gains this object's other abilities", .gainOtherAbilitiesOf .this),
    ("gain this object's other abilities", .gainOtherAbilitiesOf .this),
    ("is goaded", .applyRule (.combat (.goaded .self))),
    ("are goaded", .applyRule (.combat (.goaded .self))),
    ("can't be blocked", .applyRule (.combat (.cantBeBlocked .self))),
    ("can't be blocked this turn", .applyRule (.combat (.cantBeBlocked .self))),
    ("can't be blocked until end of turn", .applyRule (.combat (.cantBeBlocked .self))),
    ("can't be blocked unless it's attacking its owner or a permanent its owner controls",
      .applyRule (.combat (.cantBeBlockedUnlessAttackingOwner .self))),
    ("can't be blocked unless it is attacking its owner or a permanent its owner controls",
      .applyRule (.combat (.cantBeBlockedUnlessAttackingOwner .self))),
    ("can't become tapped unless they're being declared as attackers",
      .applyRule (.game (.cantBecomeTappedExceptAttacking { zones := .battlefield, pred := .sameAs .this }))),
    ("can't become tapped unless it's being declared as an attacker",
      .applyRule (.game (.cantBecomeTappedExceptAttacking { zones := .battlefield, pred := .sameAs .this }))),
    ("its name and creature type are the last chosen name and creature type",
      .all #[.setChosenCardName, .setChosenCreatureType]),
    ("has the last chosen name", .setChosenCardName),
    ("have the last chosen name", .setChosenCardName),
    ("is the chosen creature type", .setChosenCreatureType),
    ("are the chosen creature type", .setChosenCreatureType),
    ("has all activated and triggered abilities of the exiled card",
      .copyActivatedFrom { zones := .exile, pred := .isKind .exiledWithSource } true),
    ("have all activated and triggered abilities of the exiled card",
      .copyActivatedFrom { zones := .exile, pred := .isKind .exiledWithSource } true),
    ("can't be blocked except by creatures with haste", .applyRule (.combat (.cantBeBlockedBy .self (.not (.hasKeyword (.simple .haste)))))),
    ("can't be blocked this turn except by creatures with haste", .applyRule (.combat (.cantBeBlockedBy .self (.not (.hasKeyword (.simple .haste)))))),
    ("can't be blocked by creatures without haste", .applyRule (.combat (.cantBeBlockedBy .self (.not (.hasKeyword (.simple .haste)))))),
    ("can't block", .applyRule (.combat (.cantBlock .self none))),
    ("can't attack", .applyRule (.combat (.cantAttack .self))),
    ("can't attack or block", .applyRule (.all #[.combat (.cantAttack .self), .combat (.cantBlock .self none)])),
    ("can attack as though it didn't have defender", .applyRule (.combat (.attackDespiteDefender .self false))),
    ("can attack as though they didn't have defender", .applyRule (.combat (.attackDespiteDefender .self false))),
    ("can attack this turn as though it didn't have defender", .applyRule (.combat (.attackDespiteDefender .self false))),
    ("can attack this turn as though they didn't have defender", .applyRule (.combat (.attackDespiteDefender .self false))),
    ("assigns combat damage equal to its toughness rather than its power",
      .applyRule (.combat (.assignCombatDamageByToughness { zones := .battlefield, pred := .sameAs .this } false))),
    ("assign combat damage equal to their toughness rather than their power",
      .applyRule (.combat (.assignCombatDamageByToughness { zones := .battlefield, pred := .sameAs .this } false))),
    ("can't be sacrificed", .applyRule (.player (.cantSacrifice .any (.sameAs .this)))),
    ("can't become untapped", .applyRule (.game (.cantBecomeUntapped .self))),
    ("can't become suspected", .applyRule (.game (.cantBecomeSuspected .self))),
    ("doesn't untap during its controller's untap step", .applyRule (.game (.doesntUntapDuringUntapStep .self none))),
    ("doesn't untap during your untap step", .applyRule (.game (.doesntUntapDuringUntapStep .self none))),
    ("don't untap during their controllers' untap steps", .applyRule (.game (.doesntUntapDuringUntapStep .self none))),
    ("is a copy of the last chosen card", .copyChosenCraftCard),
    ("are copies of the last chosen card", .copyChosenCraftCard),
    ("is a copy of the chosen card", .copyChosenCraftCard),
    ("are copies of the chosen card", .copyChosenCraftCard)
  ]

private def compoundModVerbSeps : Array (String × String) := #[
  (" and gains ", "gains"), (" and gain ", "gain"), (" and has ", "has"), (" and have ", "have"),
  (" and gets ", "gets"), (" and get ", "get"), (" and loses ", "loses"), (" and lose ", "lose"),
  (" and becomes ", "becomes"), (" and become ", "become"), (" and is ", "is"), (" and are ", "are"),
  (" and can't ", "can't"), (" and doesn't ", "doesn't"), (" and don't ", "don't"), (" and must ", "must"),
  (" and attacks ", "attacks"), (" and attack ", "attack"),
  (", and gains ", "gains"), (", and has ", "has"), (", and gets ", "gets"), (", and must ", "must"),
  (", and attacks ", "attacks"), (", and attack ", "attack"),
  (", and assigns ", "assigns"), (", and assign ", "assign"),
  (" and assigns ", "assigns"), (" and assign ", "assign"),
  (", and can attack ", "can attack"), (" and can attack ", "can attack"),
  (", can attack ", "can attack"),
  (", and becomes ", "becomes"), (", and become ", "become"), (", and is ", "is"), (", and are ", "are"),
  (", and can't ", "can't"), (", and doesn't ", "doesn't"),
  (", gains ", "gains"), (", gain ", "gain"), (", has ", "has"), (", have ", "have"),
  (", gets ", "gets"), (", get ", "get"), (", loses ", "loses"), (", lose ", "lose"),
  (", becomes ", "becomes"), (", become ", "become"), (", is ", "is"), (", are ", "are"),
  (", can't ", "can't"), (", doesn't ", "doesn't"), (", must ", "must"),
  (", and it gains ", "gains"), (", and it has ", "has"), (", and it gets ", "gets"),
  (", and it loses ", "loses"), (", and it becomes ", "becomes"), (", and it is ", "is"),
  (", it gains ", "gains"), (", it has ", "has"), (", it gets ", "gets"),
  (", it loses ", "loses"), (", it becomes ", "becomes"), (", it is ", "is"),
  (", it can't ", "can't"), (", and it can't ", "can't"), (", and its name ", "its name"),
  (" and it gains ", "gains"), (" and it has ", "has"), (" and it gets ", "gets"),
  (" and it loses ", "loses"), (" and it becomes ", "becomes"), (" and it is ", "is")
]

private def rebindSharedTriggerTr : ExprTransform := {
  onObjectPred := fun
    | .otherThan .this => .otherThan .triggerSubject
    | .shares ch .this wa => .shares ch .triggerSubject wa
    | other => other
}

@[noinline] private def parseContinuousModGets? (ctx : DiscourseCtx) (ptRest0 : String) :
    Option (ContinuousModification × DiscourseCtx) := Id.run do
  let ptRest0' := (dropPrefixCI? ptRest0 "an additional ").getD ptRest0
  let ptRest1 := (dropPrefixCI? ptRest0' "until end of turn ").getD ptRest0'
  let ptRest := (dropSuffixCI? ptRest1 " until end of turn").getD ptRest1
  if lower ptRest == "twice -x/-x" then
    let neg2x : ValueExpr := .binary .mul (.const (-2)) .chosenX
    return some (.modifyPT neg2x neg2x, ctx)
  if let some (pv0, tv0) := parsePTDeltaExpr? ptRest then
    let (pv, tv) :=
      if ctx.isTrigger && !ctx.isSelfTrigger then
        (rebindSharedTriggerTr.mapValueExpr pv0, rebindSharedTriggerTr.mapValueExpr tv0)
      else (pv0, tv0)
    return some (.modifyPT pv tv, ctx)
  -- `"+P/+T [until end of turn] for each <X>"` / `"+P/+T for the number of <X>"`
  let ptClean := ptRest.replace " until end of turn " " "
  let ptSl := LowerSlice.of ptClean
  if let some (ptStr, xyRest) := ptSl.splitFirstLow? ", where x is " then
    if let some (xStr, yStr) := splitFirstUnquotedCI? xyRest " and y is " then
      let ptLow := lower (cleanClause ptStr)
      if ptLow == "+x/+y" || ptLow == "-x/-y" || ptLow == "+x/-y" || ptLow == "-x/+y" then
        if let some xv := parseValueExpr xStr then
          let yv? : Option ValueExpr :=
            let yl := lower (cleanClause yStr)
            match xv with
            | .objectStat _ xObj =>
              if yl == "its toughness" then some (.objectStat .toughness xObj)
              else if yl == "its power" then some (.objectStat .power xObj)
              else parseValueExpr yStr
            | _ => parseValueExpr yStr
          if let some yv := yv? then
            let pv := if ptLow.startsWith "-" then .binary .sub (.const 0) xv else xv
            let tv := if ptLow.contains "/-" then .binary .sub (.const 0) yv else yv
            return some (.modifyPT pv tv, ctx)
  if let some (ptStr, xStr) := ptSl.splitFirstLow? ", where x is " then
    if let some (pv0, tv0) := parsePTDeltaExpr? ptStr then
      if let some xv := parseValueExpr xStr then
        return some (.modifyPT (substValueX xv pv0) (substValueX xv tv0), ctx)
  if let some (ptStr, eachStr) := (ptSl.splitFirstLow? " for each ").orElse
      (fun _ => (ptSl.splitFirstLow? " for the number of ").orElse
        (fun _ => ptSl.splitFirstLow? " for ")) then
    if let some (p, t) := parsePTDeltaInt? ptStr then
      let eachLow := lower eachStr
      let cnt? : Option ValueExpr :=
        if eachLow == "of its creature types" || eachLow == "creature type among it" then
          some (.subtypeCount .creature .candidate)
        else if eachLow == "of its colors" then
          some (.colorCountAmong .attachedHost)
        else if let some capStr := dropPrefixCI? eachStr "of its creature types, to a maximum of " then
          (parseNatWord? capStr).map fun cap =>
            ValueExpr.binary .min (.subtypeCount .creature .candidate) (.const (Int.ofNat cap))
        else if eachLow.startsWith "card looked at while scrying" ||
            eachLow.startsWith "card looked at while surveiling" ||
            (eachLow == "card discarded this way" && ctx.isTrigger && ctx.lastActionVar?.isNone) then
          some .eventAmount
        else if eachLow == "card in your hand" || eachLow == "cards in your hand" then
          some (.playerMetric .handSize .you)
        else if let some amongStr := (dropPrefixCI? eachStr "color among ").orElse
            (fun _ => dropPrefixCI? eachStr "colors among ") then
          (parseNounPhrase amongStr).map fun np =>
            ValueExpr.colorCountAmong (.inZones np.filter.zones np.filter.pred)
        else if eachLow == "creature tapped this way" || eachLow == "permanent tapped this way" ||
            eachLow == "creature exiled this way" || eachLow == "card exiled this way" ||
            eachLow == "card discarded this way" || eachLow == "card milled this way" then
          match ctx.lastActionVar? with
          | some v => some (.stepMetric .movedCount v)
          | none => some .eventAmount
        else ((parseNounPhrase eachStr).map fun np =>
          let pred0 :=
            if ctx.isTrigger && !ctx.isSelfTrigger then rebindSharedTriggerTr.mapObjectPred np.filter.pred
            else np.filter.pred
          let mentionsCand : Bool :=
            ({ onObjectExpr := fun e acc => acc || e == .candidate
               onObjectRef := fun r acc => acc || r == .candidate } : ExprFold Bool).foldObjectPred false pred0
          let pred :=
            if mentionsCand then
              ({ onObjectPred := fun | .otherThan .this => .otherThan .candidate | other => other } : ExprTransform).mapObjectPred pred0
            else pred0
          ValueExpr.aggregate .count .one (.inZones np.filter.zones pred)).orElse fun _ =>
            (parseValueExpr ("for each " ++ eachStr)).orElse fun _ => parseValueExpr eachStr
      if let some cnt := cnt? then
        let pv := if p == 0 then .const 0 else if p == 1 then cnt else .binary .mul (.const p) cnt
        let tv := if t == 0 then .const 0 else if t == 1 then cnt else .binary .mul (.const t) cnt
        return some (.modifyPT pv tv, ctx)
  return none

@[noinline] private def parseContinuousModGains? (qp : QuotedAbilityParsers) (ctx : DiscourseCtx)
    (gRest : String) : Option (ContinuousModification × DiscourseCtx) := Id.run do
  let gRestClean :=
    ((dropSuffixCI? gRest " until end of turn").orElse fun _ => dropSuffixCI? gRest " this turn") |>.getD gRest
  let gRestNorm := gRestClean.replace ",\" " "\", "
  let items := splitTopLevelList gRestNorm
  if items.isEmpty then return none
  let mut mods : Array ContinuousModification := #[]
  let mut kws : Array KeywordAbility := #[]
  let mut ok := true
  for it in items do
    let itT := it.trimAscii.copy
    if itT.startsWith "\"" then
      let inner0 := (itT.replace "\"" "").trimAscii.copy
      let inner := (dropSuffixCI? inner0 ",").getD inner0
      match parseGrantedAbility? qp inner ctx.cardName with
      | some (.activated ab) => mods := mods.push (.grantActivated #[ab])
      | some (.triggered ab) => mods := mods.push (.grantTriggered #[ab])
      | some (.static sa) => mods := mods.push (.grantStatic #[sa])
      | some (.keyword k) => kws := kws.push k
      | none => ok := false; break
    else if let some kw := parseKeywordAbility itT then
      kws := kws.push kw
    else
      ok := false; break
  if ok then
    if !kws.isEmpty then
      let kwsSorted := kws.qsort (fun a b => a.displayOrder < b.displayOrder)
      mods := #[.grantKeywords kwsSorted] ++ mods
    match mods.toList with
    | [m] => return some (m, ctx)
    | _ :: _ => return some (.all mods, ctx)
    | [] => pure ()
  return none

@[noinline] private def parseContinuousModBecomes? (qp : QuotedAbilityParsers) (ctx : DiscourseCtx)
    (bRest : String) : Option (ContinuousModification × DiscourseCtx) := Id.run do
  let bRestLow := lower bRest
  if bRestLow == "the chosen color in addition to their other colors" ||
      bRestLow == "the chosen color in addition to its other colors" then
    return some (.modifyColors { colors := ColorSet.empty, mode := .add, useChosenColorOnSource := true }, ctx)
  if bRestLow == "the chosen color" then
    return some (.modifyColors { colors := ColorSet.empty, mode := .set, useChosenColorOnSource := true }, ctx)
  if bRestLow == "that color" || bRestLow == "the color of your choice" then
    if let some v := ctx.lastActionVar? then
      return some (.modifyColors { colors := ColorSet.empty, mode := .set, useStepColor? := some v.idx }, ctx)
  if bRestLow == "all colors" then
    return some (.modifyColors { colors := ColorSet.ofList Color.all, mode := .set }, ctx)
  let isValidModCardName (nm : String) : Bool :=
    let l := lower nm
    !nm.isEmpty && !nm.contains '"' && !l.contains " and " &&
      !l.contains ", it " && !l.contains ", they " &&
      !l.contains " gains " && !l.contains " gain " &&
      !l.contains " has " && !l.contains " have " &&
      !l.contains " gets " && !l.contains " loses "
  let (bRestNoName, setNameMod?) : String × Option ContinuousModification :=
    match splitLastUnquotedCI? bRest " named " with
    | some (preN, nm) =>
      let nmClean := cleanClause nm
      if isValidModCardName nmClean then (preN, some (.setName nmClean))
      else (bRest, none)
    | none => (bRest, none)
  let (inAddBoth, core0) :=
    match (dropSuffixCI? bRestNoName " in addition to its other colors and types").orElse fun _ =>
        (dropSuffixCI? bRestNoName " in addition to their other colors and types").orElse fun _ =>
        (dropSuffixCI? bRestNoName " in addition to its other types and colors").orElse fun _ =>
        dropSuffixCI? bRestNoName " in addition to their other types and colors" with
    | some c => (true, c)
    | none => (false, bRestNoName)
  let (inAdd, core1) :=
    if inAddBoth then (true, core0)
    else match (dropSuffixCI? core0 " in addition to its other creature types").orElse fun _ =>
        (dropSuffixCI? core0 " in addition to their other creature types").orElse fun _ =>
        (dropSuffixCI? core0 " in addition to its other land types").orElse fun _ =>
        (dropSuffixCI? core0 " in addition to their other land types").orElse fun _ =>
        (dropSuffixCI? core0 " in addition to its other types").orElse fun _ =>
        (dropSuffixCI? core0 " in addition to their other types").orElse fun _ =>
        (dropSuffixCI? core0 " that's still a land").orElse fun _ =>
        (dropSuffixCI? core0 " that's still an artifact").orElse fun _ =>
        (dropSuffixCI? core0 " that's still a planeswalker").orElse fun _ =>
        dropSuffixCI? core0 " that's still an enchantment" with
    | some c => (true, c)
    | none => (false, core0)
  let (inAddCol, core1a) :=
    if inAddBoth then (true, core1)
    else match (dropSuffixCI? core1 " in addition to its other colors").orElse
        (fun _ => dropSuffixCI? core1 " in addition to their other colors") with
    | some c => (true, c)
    | none => (false, core1)
  let (core2, ptPair?, ptExtraMods) : String × Option (ValueExpr × ValueExpr) × Array ContinuousModification :=
    match (splitFirstUnquotedCI? core1a " with base power and toughness ").orElse
        (fun _ => splitFirstUnquotedCI? core1a " with power and toughness ") with
    | some (a, b) =>
      if let some eqStr0 := dropPrefixCI? b "each equal to " then
        let eqStr := eqStr0.replace " on him" " on this permanent" |>.replace " on her" " on this permanent"
        match parseValueExpr eqStr with
        | some v => (a, some (v, v), #[])
        | none => (core1a, none, #[])
      else if let some eqStr0 := dropPrefixCI? b "equal to " then
        let eqLow := lower (cleanClause eqStr0)
        if eqLow == "this creature's power and toughness" || eqLow == "this permanent's power and toughness" then
          (a, some (.objectStat .power .this, .objectStat .toughness .this), #[])
        else (core1a, none, #[])
      else
        let (ptStr, trailingModStr?) :=
          match splitFirstUnquotedCI? b ", " with
          | some (pPart, mPart) => (pPart, some mPart)
          | none =>
            match splitFirstUnquotedCI? b " and " with
            | some (pPart, mPart) => (pPart, some mPart)
            | none => (b, none)
        match ptStr.splitOn "/" with
        | [p0, p1] =>
          match parseCountVal? p0, parseCountVal? p1 with
          | some pv, some tv =>
            match trailingModStr? with
            | none => (a, some (pv, tv), #[])
            | some mStr =>
              match parseContinuousModGains? qp ctx (cleanClause mStr) with
              | some (.all ms, _) => (a, some (pv, tv), ms)
              | some (m, _) => (a, some (pv, tv), #[m])
              | none => (core1a, none, #[])
          | _, _ => (core1a, none, #[])
        | _ => (core1a, none, #[])
    | none =>
      match splitFirstUnquotedCI? core1a " and base power and toughness equal to " with
      | some (a, eqStr0) =>
        let eqLow := lower (cleanClause eqStr0)
        if eqLow == "this creature's power and toughness" || eqLow == "this permanent's power and toughness" then
          (a, some (.objectStat .power .this, .objectStat .toughness .this), #[])
        else (core1a, none, #[])
      | none => (core1a, none, #[])
  let (core2b, extraWithMods0) : String × Array ContinuousModification :=
    match splitFirstUnquotedCI? core2 " with " with
    | some (a, b) =>
      if lower b == "all creature types" then (a, #[.addAllCreatureTypes])
      else if let some bPre := dropSuffixCI? b " and all creature types" then
        match parseContinuousModGains? qp ctx (cleanClause bPre) with
        | some (.all ms, _) => (a, ms.push .addAllCreatureTypes)
        | some (m, _) => (a, #[m, .addAllCreatureTypes])
        | none => (core2, #[])
      else
        match parseContinuousModGains? qp ctx (cleanClause b) with
        | some (.all ms, _) => (a, ms)
        | some (m, _) => (a, #[m])
        | none => (core2, #[])
    | none => (core2, #[])
  let extraWithMods := extraWithMods0 ++ ptExtraMods
  let (keepCorrelated, core2c) :=
    match dropSuffixCI? core2b " losing other card types and creature types" with
    | some c => (true, c)
    | none => (false, core2b)
  let core3 := (dropPrefixCI? core2c "an ").orElse (fun _ => dropPrefixCI? core2c "a ") |>.getD core2c
  let ws := splitWordsRaw core3
  if !ws.isEmpty then
    let mut sups : Array Supertype := #[]
    let mut tys : Array CardType := #[]
    let mut subs : Array CardSubtype := #[]
    let mut cols := ColorSet.empty
    let mut explicitColorless := false
    let mut inlinePt? : Option (ValueExpr × ValueExpr) := ptPair?
    let mut ok := true
    for w in ws do
      let wl := lower w
      if wl == "and" then pure ()
      else if wl == "colorless" then explicitColorless := true
      else if w.contains '/' then
        match w.splitOn "/" with
        | [p0, p1] =>
          match parseCountVal? p0, parseCountVal? p1 with
          | some pv, some tv => inlinePt? := some (pv, tv)
          | _, _ => ok := false; break
        | _ => ok := false; break
      else if wl == "legendary" then sups := sups.push .legendary
      else if wl == "snow" then sups := sups.push .snow
      else if wl == "basic" then sups := sups.push .basic
      else if let some col := parseColorWord? w then cols := cols.insert col
      else if let some ty :=
          match wl with
          | "artifact" | "artifacts" => some CardType.artifact
          | "creature" | "creatures" => some .creature
          | "enchantment" | "enchantments" => some .enchantment
          | "land" | "lands" => some .land
          | "planeswalker" | "planeswalkers" => some .planeswalker
          | _ => none then
        tys := tys.push ty
      else if let some sub := CardSubtype.ofOracle? w then subs := subs.push sub
      else ok := false; break
    if ok && (!tys.isEmpty || !subs.isEmpty || !sups.isEmpty) then
      let tm : TypeSetMod := {
        mode :=
          -- CR 205.1b: "becomes an artifact creature" retains all prior card types, supertypes, and subtypes
          -- unless an explicit "losing other card types" clause is present.
          if inAdd || (!keepCorrelated && tys == #[.artifact, .creature] && subs.isEmpty && sups.isEmpty) then .add
          else if keepCorrelated then .setKeepCorrelatedNoncreature
          else if tys.isEmpty && sups.isEmpty && !subs.isEmpty && subs.all CardSubtype.isCreatureType then
            .setAndKeepNoncreatureSubtypes
          else .set
        supertypes := sups
        types := tys
        subtypes := subs
      }
      let mut ms : Array ContinuousModification := #[.modifyTypes tm]
      if let some (pv, tv) := inlinePt? then
        ms := ms.push (.setBasePT (some pv) (some tv))
      if !cols.isColorless then
        ms := ms.push (.modifyColors { mode := if inAddCol then .add else .set, colors := cols })
      else if explicitColorless then
        ms := ms.push (.modifyColors { mode := .set, colors := ColorSet.empty })
      ms := ms ++ extraWithMods
      if let some nmMod := setNameMod? then
        ms := ms.push nmMod
      match ms.toList with
      | [m] => return some (m, ctx)
      | _ => return some (.all ms, ctx)
    else if ok && !cols.isColorless then
      let colMod : ContinuousModification := .modifyColors { mode := if inAdd || inAddCol then .add else .set, colors := cols }
      match setNameMod? with
      | some nmMod => return some (.all #[colMod, nmMod], ctx)
      | none => return some (colMod, ctx)
    else if lower core3 == "colorless" then
      let colMod : ContinuousModification := .modifyColors { mode := .set, colors := ColorSet.empty }
      match setNameMod? with
      | some nmMod => return some (.all #[colMod, nmMod], ctx)
      | none => return some (colMod, ctx)
  return none

/-- Parse a single continuous modification clause on a permanent/creature
(`"gets +2/+2"`, `"gains flying and lifelink"`, `"gains \"...\""`, `"loses all abilities"`,
`"has base power and toughness 4/4"`, `"becomes a 4/4 red Dragon creature ..."`,
`"becomes a copy of <obj>[, except ...]"`, `"can't be blocked"`, `"can't block"`). -/
partial def parseContinuousModAtom? (qp : QuotedAbilityParsers) (ctx : DiscourseCtx)
    (raw : String) : Option (ContinuousModification × DiscourseCtx) := Id.run do
  let sl := LowerSlice.ofClean raw
  let l := sl.low
  -- Darksteel Mutation: `"is/becomes <types> with base power and toughness P/T and has <kws>, and it loses all other abilities, card types, and creature types"`
  if let some preLose := (sl.dropSuffixLow? ", and it loses all other abilities, card types, and creature types").orElse
      (fun _ => sl.dropSuffixLow? ", and they lose all other abilities, card types, and creature types") then
    if let some (headPart, kwPart) := (splitFirstUnquotedCI? preLose " and has ").orElse
        (fun _ => splitFirstUnquotedCI? preLose " and have ") then
      if let some (baseMod, ctx1) := parseContinuousModAtom? qp ctx headPart then
        if let some kws := parseKeywordList? kwPart then
          let baseItems := match baseMod with | .all ms => ms | m => #[m]
          let flat := baseItems.map fun
            | .modifyTypes tm => .modifyTypes { tm with mode := .setKeepCorrelatedNoncreature }
            | other => other
          return some (.all (flat ++ #[.loseAllAbilities, .grantKeywords kws]), ctx1)
  if let some exactMod := exactContinuousModMap.get? l then
    return some (exactMod, ctx)
  if let some mbRest := sl.dropPrefixLow? "must be blocked by " then
    if let some blkStr := dropSuffixCI? mbRest " if able" then
      if let some np := parseNounPhrase blkStr then
        return some (.applyRule (.combat (.mustBeBlockedByMatching .self np.filter.pred)), ctx)
  if let some bpStr := (sl.dropPrefixLow? "can't be blocked until end of turn except by ").orElse
      (fun _ => (sl.dropPrefixLow? "can't be blocked this turn except by ").orElse
        (fun _ => sl.dropPrefixLow? "can't be blocked except by ")) then
    if let some np := parseNounPhrase bpStr then
      return some (.applyRule (.combat (.cantBeBlockedBy .self (.not np.filter.pred))), ctx)
  if let some maxStr := (sl.dropPrefixLow? "can't be blocked until end of turn by more than ").orElse
      (fun _ => (sl.dropPrefixLow? "can't be blocked this turn by more than ").orElse
        (fun _ => sl.dropPrefixLow? "can't be blocked by more than ")) then
    let nWord := (splitWordsRaw maxStr).getD 0 ""
    if let some n := parseNatWord? nWord then
      return some (.applyRule (.combat (.maxBlockers .self n)), ctx)
  if let some bpStr := (sl.dropPrefixLow? "can't be blocked until end of turn by ").orElse
      (fun _ => (sl.dropPrefixLow? "can't be blocked this turn by ").orElse
        (fun _ => sl.dropPrefixLow? "can't be blocked by ")) then
    if let some (p1Str, p2Str) := splitFirstUnquotedCI? bpStr " and/or " then
      match parseNounPhrase p1Str, parseNounPhrase p2Str with
      | some np1, some np2 =>
        return some (.applyRule (.combat (.cantBeBlockedBy .self (.any #[np1.filter.pred, np2.filter.pred]))), ctx)
      | _, _ => pure ()
    if let some np := parseNounPhrase bpStr then
      return some (.applyRule (.combat (.cantBeBlockedBy .self np.filter.pred)), ctx)
    if let some (p1Str, p2Str) := splitLastUnquotedCI? bpStr " or " then
      match parseNounPhrase p1Str, parseNounPhrase p2Str with
      | some np1, some np2 =>
        return some (.applyRule (.combat (.cantBeBlockedBy .self (.any #[np1.filter.pred, np2.filter.pred]))), ctx)
      | _, _ => pure ()
  if let some atkRest := (sl.dropPrefixLow? "attacks ").orElse (fun _ => sl.dropPrefixLow? "attack ") then
    if let some tgtStr := dropSuffixCI? atkRest " each combat if able" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx tgtStr then
        return some (.applyRule (.combat (.attacksEachCombatIfAble .self (some who) none)), ctx1)
  if l == "can't attack you or planeswalkers you control" ||
      l == "can't attack you or a planeswalker you control" then
    return some (.applyRule (.combat (.cantAttackPlayer (.sameAs .this) .you
      (some (.all #[.hasType .planeswalker, .controlledBy .you])) true)), ctx)
  if l == "can't attack you or a permanent you control" ||
      l == "can't attack you or permanents you control" then
    return some (.applyRule (.combat (.cantAttackPlayer (.sameAs .this) .you
      (some (.controlledBy .you)) true)), ctx)
  if let some blkStr := sl.dropPrefixLow? "can't block " then
    if let some np := parseNounPhrase blkStr then
      return some (.applyRule (.combat (.cantBlockMatching (.sameAs .this) np.filter.pred)), ctx)
  -- `"gets +P/+T"` / `"get +P/+T"` (including `"+<V>/+<V>"` and `"+P/+T for each ..."`)
  if let some ptRest0 := (sl.dropPrefixLow? "gets ").orElse (fun _ => sl.dropPrefixLow? "get ") then
    if let some res := parseContinuousModGets? ctx ptRest0 then
      return some res
  -- `"isn't a(n) <type>"` / `"aren't <types>"` (CR 205.1a / 613.1d, e.g. Mogis)
  if let some negRest := (sl.dropPrefixLow? "isn't ").orElse (fun _ => sl.dropPrefixLow? "aren't ") then
    let core := (dropPrefixCI? negRest "an ").orElse (fun _ => dropPrefixCI? negRest "a ") |>.getD negRest
    let parts := (core.splitOn " or ").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    let tys := parts.filterMap CardType.ofOracle?
    if !tys.isEmpty && tys.length == parts.length then
      return some (.modifyTypes { mode := .add, removeTypes := tys.toArray }, ctx)
  -- `"has/have base power and [base] toughness P/T"` / `"base power and toughness become(s) P/T"`
  if let some ptRest := (sl.dropPrefixLow? "has base power and toughness ").orElse fun _ =>
      (sl.dropPrefixLow? "have base power and toughness ").orElse fun _ =>
      (sl.dropPrefixLow? "has base power and base toughness ").orElse fun _ =>
      (sl.dropPrefixLow? "have base power and base toughness ").orElse fun _ =>
      (sl.dropPrefixLow? "base power and toughness become ").orElse fun _ =>
      sl.dropPrefixLow? "base power and toughness becomes " then
    if let some eqRest := (dropPrefixCI? ptRest "each equal to ").orElse (fun _ => dropPrefixCI? ptRest "equal to ") then
      let eqLow := lower (cleanClause eqRest)
      if eqLow == "its mana value" || eqLow == "it's mana value" then
        return some (.setBasePT (some (.objectStat .manaValue .candidate)) (some (.objectStat .manaValue .candidate)), ctx)
      if let some v := (parseCountVal? eqRest).orElse (fun _ => parseValueExpr eqRest) then
        return some (.setBasePT (some v) (some v), ctx)
    let (ptCore, kwTail?) : String × Option String :=
      match splitFirstCI? ptRest ", " with
      | some (a, b) => (a, some b)
      | none =>
        match splitFirstCI? ptRest " and " with
        | some (a, b) => (a, some b)
        | none => (ptRest, none)
    match ptCore.splitOn "/" with
    | [p0, p1] =>
      let parsePtVal (s : String) : Option ValueExpr :=
        let ls := lower (cleanClause s)
        if ls == "it's mana value" || ls == "its mana value" then some (.objectStat .manaValue .candidate)
        else (parseCountVal? s).orElse (fun _ => parseValueExpr s)
      match parsePtVal p0, parsePtVal p1 with
      | some pv, some tv =>
        let ptMod : ContinuousModification := .setBasePT (some pv) (some tv)
        match kwTail? with
        | none => return some (ptMod, ctx)
        | some kwTail =>
          if let some (kwMod, ctx2) := parseContinuousModGains? qp ctx kwTail then
            let kwItems := match kwMod with | .all ms => ms | m => #[m]
            return some (.all (#[ptMod] ++ kwItems), ctx2)
      | _, _ => pure ()
    | _ => pure ()
  if let some pRest0 := (sl.dropPrefixLow? "has base power equal to ").orElse
      (fun _ => (sl.dropPrefixLow? "have base power equal to ").orElse
        (fun _ => (sl.dropPrefixLow? "base power becomes equal to ").orElse
          (fun _ => (sl.dropPrefixLow? "has base power ").orElse (fun _ => sl.dropPrefixLow? "have base power ")))) then
    if let some pv := (parseCountVal? pRest0).orElse (fun _ => parseValueExpr pRest0) then
      return some (.setBasePT (some pv) none, ctx)
  if let some tRest0 := (sl.dropPrefixLow? "has base toughness equal to ").orElse
      (fun _ => (sl.dropPrefixLow? "have base toughness equal to ").orElse
        (fun _ => (sl.dropPrefixLow? "base toughness becomes equal to ").orElse
          (fun _ => (sl.dropPrefixLow? "has base toughness ").orElse (fun _ => sl.dropPrefixLow? "have base toughness ")))) then
    if let some tv := (parseCountVal? tRest0).orElse (fun _ => parseValueExpr tRest0) then
      return some (.setBasePT none (some tv), ctx)
  -- `"gains/gain/has/have <keywords and/or quoted abilities>"`
  if let some gRest := (sl.dropPrefixLow? "gains ").orElse fun _ =>
      (sl.dropPrefixLow? "gain ").orElse fun _ =>
      (sl.dropPrefixLow? "has ").orElse fun _ => sl.dropPrefixLow? "have " then
    if lower (cleanClause gRest) == "escape" then
      return some (.grantEscapeEqualManaCost {}, ctx)
    if let some (_, afterPlus) := splitFirstUnquotedCI? gRest "the escape cost is equal to its mana cost plus " then
      if (lower gRest).startsWith "escape" then
        if let some extraCost := parseCostSpec afterPlus then
          return some (.grantEscapeEqualManaCost extraCost, ctx)
    if let some res := parseContinuousModGains? qp ctx gRest then
      return some res
  -- `"loses/lose <keywords>"` (including bare `"protection"` / `"ward"` wildcards, e.g. Shay Cormac)
  if let some lRest := (sl.dropPrefixLow? "loses ").orElse (fun _ => sl.dropPrefixLow? "lose ") then
    let parseLoseKw (p : String) : Option KeywordAbility :=
      let pl := lower (cleanClause p)
      if pl == "protection" then some (.protection .any)
      else if pl == "ward" then some (.ward {})
      else if pl == "recover" then some (.recover {})
      else if pl == "fortify" then some (.fortify {})
      else if pl == "aura swap" then some (.auraSwap {})
      else if pl == "all landwalk abilities" then some KeywordAbility.allLandwalk
      else parseKeywordAbility p
    let parts := splitTopLevelList ((cleanClause lRest).replace " and from " ", protection from ")
    if !parts.isEmpty then
      let mut out : Array KeywordAbility := #[]
      let mut ok := true
      for p in parts do
        match parseLoseKw p with
        | some k => out := out.push k
        | none => ok := false; break
      if ok then
        return some (.loseKeywords (out.qsort (fun a b => a.displayOrder < b.displayOrder)), ctx)
  -- `"becomes a copy of <obj>[ until end of turn][, except <mods>]"`
  if let some cRest := (sl.dropPrefixLow? "becomes a copy of ").orElse fun _ =>
      (sl.dropPrefixLow? "become copies of ").orElse fun _ =>
      sl.dropPrefixLow? "become a copy of " then
    let (refStr0, excStr?) :=
      match splitFirstUnquotedCI? cRest ", except " with
      | some (a, b) => (a, some b)
      | none => (cRest, none)
    let refStr :=
      (dropSuffixCI? refStr0 " until end of turn").orElse (fun _ =>
      dropSuffixCI? refStr0 " until your next turn") |>.getD refStr0
    if let some (refObj, ctx1) := parseObjWithCtx ctx refStr then
      let cMods? :=
        match excStr? with
        | none => some #[]
        | some ex => parseCopyModifications? qp ex ctx.cardName
      if let some cMods := cMods? then
        return some (.becomeCopyOf refObj cMods, ctx1)
  -- `"is/are named <Name>"` (`Honest Work`, `Tenth District Hero` canonical round-trip)
  if let some nmStr := (sl.dropPrefixLow? "is named ").orElse (fun _ => sl.dropPrefixLow? "are named ") then
    let nm := cleanClause nmStr
    let l := lower nm
    if !nm.isEmpty && !nm.contains '"' && !l.contains " and " &&
        !l.contains ", it " && !l.contains ", they " &&
        !l.contains " gains " && !l.contains " has " then
      return some (.setName nm, ctx)
  -- `"becomes that type"` / `"becomes the chosen creature type"` / `"becomes the chosen basic land type"` (`Unnatural Selection` / `Elsewhere Flask`)
  if sl.low == "becomes the chosen basic land type" || sl.low == "become the chosen basic land type" then
    return some (.setBasicLandTypeFromStep (ctx.lastActionVar?.getD ⟨0⟩), ctx)
  if sl.low == "becomes that type" || sl.low == "become that type" then
    if ctx.lastChoiceIsBasicLand then
      return some (.setBasicLandTypeFromStep (ctx.lastActionVar?.getD ⟨0⟩), ctx)
    else
      return some (.setCreatureTypeFromStep (ctx.lastActionVar?.getD ⟨0⟩), ctx)
  if sl.low == "becomes the chosen creature type" || sl.low == "become the chosen creature type" then
    return some (.setCreatureTypeFromStep (ctx.lastActionVar?.getD ⟨0⟩), ctx)
  -- `"is a creature with power and toughness each equal to the number of <ctr> counters on it"` (`Spark Rupture`)
  if let some ctrRest := (sl.dropPrefixLow? "is a creature with power and toughness each equal to the number of ").orElse
      (fun _ => sl.dropPrefixLow? "are creatures with power and toughness each equal to the number of ") then
    if let some kStr := (dropSuffixCI? ctrRest " counters on it").orElse
        (fun _ => dropSuffixCI? ctrRest " counters on them") then
      if let some (k, _) := CounterKind.ofPrefix ((splitWordsRaw kStr).toList.map lower) then
        return some (.all #[
          .modifyTypes { mode := .set, types := #[.creature] },
          .setBasePT (some (.counterCount (some k) .candidate)) (some (.counterCount (some k) .candidate))
        ], ctx)
  -- `"becomes/is an artifact creature with power and toughness each equal to its mana value"` (`Karn, the Great Creator`, `March of the Machines`)
  if sl.low == "becomes an artifact creature with power and toughness each equal to its mana value" ||
      sl.low == "is an artifact creature with power and toughness each equal to its mana value" ||
      sl.low == "becomes an artifact creature with base power and toughness equal to its mana value" ||
      sl.low == "is an artifact creature with base power and toughness equal to its mana value" ||
      sl.low == "becomes an artifact creature and has base power and toughness equal to its mana value" ||
      sl.low == "is an artifact creature and has base power and toughness equal to its mana value" ||
      sl.low == "becomes artifact creature in addition to its other types and has base power and toughness its mana value/its mana value" ||
      sl.low == "is artifact creature in addition to its other types and has base power and toughness its mana value/its mana value" then
    return some (.all #[
      .modifyTypes { mode := .add, types := #[.artifact, .creature] },
      .setBasePT (some (.objectStat .manaValue .candidate)) (some (.objectStat .manaValue .candidate))
    ], ctx)
  -- `"becomes/is/are a(n) [P/T] [<colors>] [<subtypes>] [<types>] [with base power and toughness P/T] [with <kws/abilities>] [in addition to its other types]"`
  if let some bRest := (sl.dropPrefixLow? "becomes ").orElse fun _ =>
      (sl.dropPrefixLow? "become ").orElse fun _ =>
      (sl.dropPrefixLow? "is ").orElse fun _ => sl.dropPrefixLow? "are " then
    if let some res := parseContinuousModBecomes? qp ctx bRest then
      return some res
  return none

/-- Parse a compound continuous modification clause joined by `", "` / `" and "`
(`"gets +2/+2 and gains flying and lifelink"`). -/
partial def parseContinuousMod? (qp : QuotedAbilityParsers) (ctx : DiscourseCtx) (raw : String) :
    Option (ContinuousModification × DiscourseCtx) := Id.run do
  if let some res := parseContinuousModAtom? qp ctx raw then
    return some res
  let sl := LowerSlice.of raw
  for (sepLow, verbWord) in compoundModVerbSeps do
    if let some (lhs, rhs) := sl.splitFirstLow? sepLow then
      let rhsFull := verbWord ++ " " ++ rhs
      match parseContinuousModAtom? qp ctx lhs with
      | some (m1, c1) =>
        match parseContinuousMod? qp c1 rhsFull with
        | some (m2, c2) =>
          let rawItems : Array ContinuousModification :=
            match m1, m2 with
            | .all a, .all b => a ++ b
            | .all a, b => a.push b
            | a, .all b => #[a] ++ b
            | a, b => #[a, b]
          -- CR 613.7: `"is a colorless land with \"{T}: Add {C}\" and loses all other card types and abilities"`
          -- or `"has defender and loses all other abilities"` loses existing abilities before gaining granted abilities in Layer 6.
          let orderedItems : Array ContinuousModification :=
            if rawItems.any (· == .loseAllAbilities) &&
                (rawItems.any (fun | .grantActivated _ => true | _ => false) ||
                 (sl.low.contains "all other abilities" &&
                  rawItems.any (fun | .grantKeywords _ | .grantTriggered _ | .grantStatic _ => true | _ => false))) then
              let nonGrants := rawItems.filter (fun | .grantActivated _ | .grantKeywords _ | .grantTriggered _ | .grantStatic _ => false | _ => true)
              let grants := rawItems.filter (fun | .grantActivated _ | .grantKeywords _ | .grantTriggered _ | .grantStatic _ => true | _ => false)
              nonGrants ++ grants
            else rawItems
          return some (.all orderedItems, c2)
        | none => pure ()
      | none => pure ()
  return none

end Mtg.Engine.Parser
