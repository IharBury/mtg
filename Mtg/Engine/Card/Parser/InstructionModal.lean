import Mtg.Engine.Card.Parser.InstructionClause

/-!
# Stage-4b-iii Modal Effect Combinator (`InstructionModal`)

Modal header parsing (`parseModalHeader?`) and bulleted modal effect assembly
(`tryParseModalEffect?`), compiling in parallel with `InstructionIdioms` and
`InstructionCombinators`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm


private def parseModalHeader? (header : String) (modeCount : Nat := 1) : Option ModalSpec := Id.run do
  let sl := LowerSlice.ofClean header
  let hl := sl.low
  if hl.contains "teamwork" && hl.contains "choose both instead" then
    return some {
      minModes := .const 1
      maxModes := .const 1
      altCountIf? := some (.castPred (.teamworkPaid .this), .const 2, .const 2)
      modes := #[]
    }
  if let some (_, afterIf) := sl.splitFirstLow? "if you control " then
    if let some (subPart0, _) := (splitFirstUnquotedCI? afterIf ", you may choose two instead").orElse
        (fun _ => splitFirstUnquotedCI? afterIf ", you may choose both instead") then
      let subPart := (dropSuffixCI? subPart0 " as you cast this spell").getD subPart0
      let subWord := ((dropPrefixCI? subPart "an ").orElse fun _ => dropPrefixCI? subPart "a ") |>.getD subPart
      if let some sub := CardSubtype.ofOracle? subWord then
        return some {
          minModes := .const 1
          maxModes := .const 1
          altCountIf? := some (.playerPred .you (.controls { zones := .battlefield, pred := .hasSubtype (.literal sub) } (.const 1)), .const 1, .const 2)
          modes := #[]
        }
  if let some (_, afterIf) := sl.splitFirstLow? "if " then
    if let some (condStr0, _) := (splitFirstUnquotedCI? afterIf ", you may choose both instead").orElse
        (fun _ => (splitFirstUnquotedCI? afterIf ", you may choose two instead").orElse
        (fun _ => (splitFirstUnquotedCI? afterIf ", you may choose both").orElse
        (fun _ => splitFirstUnquotedCI? afterIf ", you may choose two"))) then
      let condStr := (dropSuffixCI? condStr0 " as you cast this spell").getD condStr0
      if let some cond := parseCondition condStr then
        return some {
          minModes := .const 1
          maxModes := .const 1
          altCountIf? := some (cond, .const 1, .const 2)
          modes := #[]
        }
    if let some (condStr0, _) := (splitFirstUnquotedCI? afterIf ", choose both instead").orElse
        (fun _ => splitFirstUnquotedCI? afterIf ", choose two instead") then
      let condStr := (dropSuffixCI? condStr0 " as you cast this spell").getD condStr0
      if let some cond := parseCondition condStr then
        return some {
          minModes := .const 1
          maxModes := .const 1
          altCountIf? := some (cond, .const 2, .const 2)
          modes := #[]
        }
    if let some (condStr, _) := splitFirstUnquotedCI? afterIf ", choose any number instead" then
      if let some cond := parseCondition condStr then
        return some {
          minModes := .const 1
          maxModes := .const 1
          altCountIf? := some (cond, .const 0, .const (Int.ofNat (max 3 modeCount)))
          modes := #[]
        }
    if let some (condStr, _) := splitFirstUnquotedCI? afterIf ", choose one or more instead" then
      if let some cond := parseCondition condStr then
        return some {
          minModes := .const 1
          maxModes := .const 1
          altCountIf? := some (cond, .const 1, .const (Int.ofNat (max 3 modeCount)))
          modes := #[]
        }
  if let some (_, afterIf) := sl.splitFirstLow? "choose one at random. if " then
    if let some (condStr, _) := splitFirstUnquotedCI? afterIf ", you choose one instead" then
      if let some cond := parseCondition condStr then
        return some { minModes := .const 1, maxModes := .const 1, randomUnless? := some cond, modes := #[] }
  let atRandom := hl.contains " at random"
  if hl.contains "choose one that hasn't been chosen this turn" then
    return some { minModes := .const 1, maxModes := .const 1, unusedThisTurn := true, modes := #[] }
  if hl.contains "choose one that hasn't been chosen" then
    return some { minModes := .const 1, maxModes := .const 1, unusedEver := true, modes := #[] }
  let allowRepeat := hl.contains "you may choose the same mode more than once"
  let optional := (hl.replace "you may choose the same mode more than once" "").contains "you may choose"
  let distinctTargetsAcrossModes := hl.contains "each mode must target a different player"
  if let some (_, valPart) := sl.splitFirstLow? "choose up to x, where x is " then
    let valClean := (valPart.replace "—" "").trimAscii.copy
    if let some v := parseValueExpr valClean then
      return some { minModes := .const 0, maxModes := v, allowRepeat, optional, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose up to x" then
    return some { minModes := .const 0, maxModes := .chosenX, allowRepeat, optional, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose x" then
    return some { minModes := .chosenX, maxModes := .chosenX, allowRepeat, optional, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose up to that many" then
    return some { minModes := .const 0, maxModes := .eventAmount, allowRepeat, optional, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose up to one" || hl.contains "choose up to 1" then
    return some { minModes := .const 0, maxModes := .const 1, allowRepeat, optional, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose up to two" || hl.contains "choose up to 2" then
    return some { minModes := .const 0, maxModes := .const 2, allowRepeat, optional, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose up to three" || hl.contains "choose up to 3" then
    return some { minModes := .const 0, maxModes := .const 3, allowRepeat, optional, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose up to four" || hl.contains "choose up to 4" then
    return some { minModes := .const 0, maxModes := .const 4, allowRepeat, optional, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose any number" then
    return some { minModes := .const 0, maxModes := .const (Int.ofNat (max 1 modeCount)), allowRepeat, optional, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose one or more" then
    return some { minModes := .const 1, maxModes := .const (Int.ofNat (max 1 modeCount)), allowRepeat, optional, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose one or both" then
    return some { minModes := .const 1, maxModes := .const 2, allowRepeat, optional, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose four" then
    return some { minModes := .const 4, maxModes := .const 4, allowRepeat, optional, atRandom, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose three" then
    return some { minModes := .const 3, maxModes := .const 3, allowRepeat, optional, atRandom, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose two" then
    return some { minModes := .const 2, maxModes := .const 2, allowRepeat, optional, atRandom, distinctTargetsAcrossModes, modes := #[] }
  if hl.contains "choose one" then
    return some { minModes := .const 1, maxModes := .const 1, allowRepeat, optional, atRandom, distinctTargetsAcrossModes, modes := #[] }
  return none

/-- Parse modal bullet (`•`) effects, including target-only bullet lists and
leading reflexive-trigger prefixes (`"you may pay {1} up to three times. When you do, choose ..."`). -/
def tryParseModalEffect? (qp : QuotedAbilityParsers) (cleaned : String) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect) : Option Effect := Id.run do
  let parts := cleaned.splitOn "•" |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
  match parts with
  | hdr :: modeTexts =>
    if modeTexts.isEmpty then return none
    let parseModalCore (modalHdr : String) (mOpts : EffectParseOpts) : Option Effect := Id.run do
      let hdrLow := lower modalHdr
      if hdrLow.contains "choose one at random" && hdrLow.contains "create a token that's a copy of the chosen card" then
        let toks := modeTexts.filterMap (fun m => NamedCardToken.ofOracle? (cleanClause m)) |>.toArray
        if !toks.isEmpty && toks.size == modeTexts.length then
          let modes : Array Effect := toks.map fun t => { targets := .none, body := .create (.tokens .you (.const 1) (.namedCard t) {}) }
          return some { targets := .none, body := .chooseModes { minModes := .const 1, maxModes := .const 1, atRandom := true, modes } }
      if hdrLow.contains "choose one at random" && hdrLow.contains "create a copy of the chosen card" then
        let copies := modeTexts.filterMap (fun m => NamedCopyCard.ofOracle? (cleanClause m)) |>.toArray
        if !copies.isEmpty && copies.size == modeTexts.length then
          let freeCast := hdrLow.contains "without paying its mana cost"
          return some { targets := .none, body := .stack (.createNamedCopyAndMayCast copies true freeCast false) }
      if hdrLow.contains "creature token with those characteristics" then
        let colorPart : String :=
          match splitFirstUnquotedCI? (cleanClause modalHdr) "create a " with
          | some (_, afterCreate) =>
            match dropSuffixCI? afterCreate "creature token with those characteristics" with
            | some cStr => cStr.trimAscii.copy
            | none => ""
          | none => ""
        let some baseSpec := parseModalHeader? modalHdr modeTexts.length | return none
        let mut modes : Array Effect := #[]
        for mTxt in modeTexts do
          let mClean := cleanClause mTxt
          let insertColors (pre : String) : String :=
            if colorPart.isEmpty then pre
            else
              match pre.splitOn " " with
              | first :: rest =>
                if first.contains '/' then
                  String.intercalate " " (first :: colorPart :: rest)
                else s!"{colorPart} {pre}"
              | [] => colorPart
          let withCreature :=
            match splitFirstUnquotedCI? mClean " with " with
            | some (pre, post) => s!"Create a {insertColors pre} creature token with {post}"
            | none => s!"Create a {insertColors mClean} creature token"
          let some mEff := recParse withCreature mOpts | return none
          modes := modes.push mEff
        if !modes.isEmpty then
          return some { targets := .none, body := .chooseModes { baseSpec with modes } }
      if hdrLow.contains "return those cards from your graveyard to your hand" &&
          modeTexts.all (fun m => (lower (cleanClause m)).startsWith "target ") then
        let some baseSpec := parseModalHeader? modalHdr modeTexts.length | return none
        let mut modes : Array Effect := #[]
        for mTxt in modeTexts do
          let some mEff := recParse s!"Return {cleanClause mTxt} from your graveyard to your hand" mOpts | return none
          modes := modes.push mEff
        if !modes.isEmpty then
          return some { targets := .none, body := .chooseModes { baseSpec with modes } }
      let some baseSpec0 := parseModalHeader? modalHdr modeTexts.length | return none
      let baseSpec : ModalSpec :=
        let alwaysTail? : Option String :=
          (splitFirstUnquotedCI? (cleanClause modalHdr) "choose one that hasn't been chosen and ").map Prod.snd
          |>.orElse fun _ => (splitFirstUnquotedCI? (cleanClause modalHdr) "choose one and ").map Prod.snd
        match alwaysTail? with
        | some alwaysRaw0 =>
          let alwaysRaw := (alwaysRaw0.replace "—" "").trimAscii.copy
          if alwaysRaw.isEmpty then baseSpec0
          else
            match recParse alwaysRaw mOpts with
            | some alwaysEff => { baseSpec0 with alwaysEffect? := some alwaysEff.body }
            | none => baseSpec0
        | none => baseSpec0
      let mut modes : Array Effect := #[]
      for mTxt in modeTexts do
        let mBody0 := (extractLeadingLabel mTxt).snd
        -- Strip CR 207.2d flavor words on modal bullets (`Date Night — ...`, `Mary — ...`)
        let mBody :=
          match mBody0.splitOn " — " with
          | fl :: rest :: more =>
            let flTrim := fl.trimAscii.copy
            let flLow := lower flTrim
            if !flTrim.isEmpty && !flTrim.contains '.' && !flTrim.contains ':' && !flTrim.contains '{' &&
                !flLow.startsWith "choose " && !flLow.contains "villainous choice" &&
                (splitWordsRaw flTrim).size <= 5 then
              String.intercalate " — " (rest :: more)
            else mBody0
          | _ => mBody0
        let some mEff := recParse mBody mOpts | return none
        modes := modes.push mEff
      return some { targets := .none, body := .chooseModes { baseSpec with modes } }
    if let some (prefRaw, modalHdr) := (splitFirstUnquotedCI? hdr ". when you do, ").orElse
        (fun _ => splitFirstUnquotedCI? hdr ". when you pay this cost one or more times, ") then
      let some modalEff := parseModalCore modalHdr { opts with isTrigger := true } | return none
      let pref := cleanClause prefRaw
      let prefSl := LowerSlice.of pref
      if let some mayBody0 := prefSl.dropPrefixLow? "you may " then
        let mb0Low := lower (cleanClause mayBody0)
        let isTriggerSubjectSac := opts.isTrigger && !opts.isSelfTrigger &&
          (mb0Low == "sacrifice it" || mb0Low == "sacrifice that creature" || mb0Low == "sacrifice that permanent")
        let (mayBody, maxTimes, parsedCost?) :=
          if isTriggerSubjectSac then (mayBody0, 1, none)
          else parseMayUpToCost opts.cardName mayBody0
        if let some cost0 := parsedCost? then
          return some { targets := .none, body := .optional .you (some cost0) (mkReflexiveWhenYouDo modalEff) .noop maxTimes }
        let baseCtx : DiscourseCtx := {
          cardName := opts.cardName
          isTrigger := opts.isTrigger
          isSelfTrigger := opts.isSelfTrigger
          isSpell := opts.isSpell
        }
        if let some (actInstr, b1, ctx1) := parseSingleClause qp baseCtx mayBody then
          let (v1?, _) := if b1 then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
          let combined := assembleBoundSteps #[(v1?, actInstr), (none, mkReflexiveWhenYouDo modalEff)]
          return some { targets := ctx1.toTargetSpec, body := .optional .you none combined .noop maxTimes }
      if let some prefEff := recParse pref opts then
        return some { targets := prefEff.targets, body := assembleBoundSteps #[(none, prefEff.body), (none, mkReflexiveWhenYouDo modalEff)] }
    return parseModalCore hdr opts
  | _ => return none

/-- Parse CR 702.172 Spree modal lines (`"+ <cost> — <effect>\n+ <cost> — <effect>..."`). -/
def tryParseSpreeEffect? (raw : String) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect) : Option Effect := Id.run do
  let lines := raw.splitOn "\n" |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
  if lines.isEmpty || !lines.all (·.startsWith "+ ") then return none
  let mut modes : Array Effect := #[]
  let mut modeCosts : Array CostSpec := #[]
  for line in lines do
    let rest := (line.drop 2).copy.trimAscii.copy
    let some (costStr, modeStr) := splitFirstCI? rest "—" | return none
    let some cost := parseCostSpec costStr | return none
    let some mEff := recParse modeStr opts | return none
    modes := modes.push mEff
    modeCosts := modeCosts.push cost
  if modes.isEmpty then return none
  return some {
    targets := .none
    body := .chooseModes {
      minModes := .const 1
      maxModes := .const (Int.ofNat modes.size)
      modes
      modeCosts
    }
  }

/-- Parse CR 702.183 Tiered modal lines (`"• [<flavor> — ]<cost> — <effect>\n..."`),
including `Vincent's Limit Break` preamble substitution. -/
def tryParseTieredEffect? (raw : String) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect) : Option Effect := Id.run do
  let lines := raw.splitOn "\n" |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
  let (preamble?, bulletLines) : Option String × List String :=
    match lines with
    | [] => (none, [])
    | first :: rest =>
      if first.startsWith "•" then (none, first :: rest)
      else if !rest.isEmpty && rest.all (·.startsWith "•") &&
          (lower first).contains "the chosen base power and toughness" then
        (some first, rest)
      else (none, [])
  if bulletLines.isEmpty || !bulletLines.all (·.startsWith "•") then return none
  let mut modes : Array Effect := #[]
  let mut modeCosts : Array CostSpec := #[]
  for line in bulletLines do
    let rest0 := (line.drop 1).copy.trimAscii.copy
    let (costStr, modeStr) ←
      match rest0.splitOn " — " with
      | [p1, p2, p3] =>
        if !p1.trimAscii.copy.startsWith "{" then (p2, p3)
        else (p1, p2 ++ " — " ++ p3)
      | p1 :: p2 :: p3 :: more =>
        if !p1.trimAscii.copy.startsWith "{" then (p2, String.intercalate " — " (p3 :: more))
        else (p1, String.intercalate " — " (p2 :: p3 :: more))
      | _ =>
        match splitFirstCI? rest0 "—" with
        | some (c, m) => (c, m)
        | none => return none
    let some cost := parseCostSpec costStr | return none
    let fullModeStr :=
      match preamble? with
      | some pre =>
        let ptStr := stripTrailingPeriod (cleanClause modeStr)
        pre.replace "the chosen base power and toughness" s!"base power and toughness {ptStr}"
      | none => modeStr
    let some mEff := recParse fullModeStr opts | return none
    modes := modes.push mEff
    modeCosts := modeCosts.push cost
  if modes.isEmpty then return none
  return some {
    targets := .none
    body := .chooseModes {
      minModes := .const 1
      maxModes := .const 1
      modes
      modeCosts
    }
  }

/-- Parse CR 700.2i pawprint `{P}` modal spells (`"Choose up to five {P} worth of modes.
You may choose the same mode more than once.\n{P} — ...\n{P}{P} — ...\n{P}{P}{P} — ..."`). -/
def tryParsePawprintEffect? (raw : String) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect) : Option Effect := Id.run do
  let lines := raw.splitOn "\n" |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
  let first :: rest := lines | return none
  if rest.isEmpty || !rest.all (·.startsWith "{P}") then return none
  let fLow := lower first
  let some (_, afterUpTo) := splitFirstCI? fLow "choose up to " | return none
  let some (nStr, _) := splitFirstCI? afterUpTo " {p} worth of modes" | return none
  let some budget := parseNatWord? nStr.trimAscii.copy | return none
  let allowRepeat := fLow.contains "you may choose the same mode more than once"
  let mut modes : Array Effect := #[]
  let mut modePawprints : Array Nat := #[]
  for line in rest do
    let some (pipsStr, modeStr) := splitFirstCI? line "—" | return none
    let pipsClean := pipsStr.trimAscii.copy
    let cost := (pipsClean.splitOn "{P}").length - 1
    if cost == 0 || String.join (List.replicate cost "{P}") != pipsClean then return none
    let some mEff := recParse modeStr opts | return none
    modes := modes.push mEff
    modePawprints := modePawprints.push cost
  if modes.isEmpty then return none
  return some {
    targets := .none
    body := .chooseModes {
      minModes := .const 0
      maxModes := .const (Int.ofNat budget)
      allowRepeat
      pawprintBudget? := some budget
      modePawprints
      modes
    }
  }

/-- Parse a CR 701.55 villainous choice clause inside a discourse context:
`"[Then ]<who> faces a villainous choice — <mode1>, or <mode2>"` or
`"For each of them, that creature's controller faces a villainous choice — <mode1>, or <mode2>"`. -/
def parseVillainousChoiceClause? (ctx : DiscourseCtx) (raw : String) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect) : Option (Instruction × DiscourseCtx) := Id.run do
  let cleaned := cleanClause raw
  let sNoThen := ((LowerSlice.of cleaned).dropPrefixLow? "then ").getD cleaned
  let sl := LowerSlice.of sNoThen
  let some (whoStr0, bodyStr) :=
      (sl.splitFirstLow? " faces a villainous choice — ").orElse
        (fun _ => (sl.splitFirstLow? " faces a villainous choice—").orElse
          (fun _ => sl.splitFirstLow? " face a villainous choice — ")) | return none
  let some (m1Str, m2Str) := splitFirstUnquotedCI? bodyStr ", or " | return none
  -- `Hunted by The Family`: `"For each of them, that creature's controller faces a villainous choice — ..."`
  if let some restEach := (LowerSlice.of whoStr0).dropPrefixLow? "for each of them, " then
    let rLow := lower (cleanClause restEach)
    if rLow == "that creature's controller" || rLow == "that permanent's controller" || rLow == "its controller" then
      let subj := ctx.lastSubject?.getD (.target (ctx.lastTargetSlot?.getD 0))
      let (vObj, ctx1) := ctx.allocLoopVar
      let mOpts : EffectParseOpts := {
        opts with
        initLastSubject? := some (.stepObjects vObj)
        initLastPlayer? := some (.controllerOf (.stepObjects vObj))
        initNextVarIdx := ctx1.nextVarIdx
      }
      let some e1 := recParse m1Str mOpts | return none
      let some e2 := recParse m2Str mOpts | return none
      return some (.forEach (.eachObject subj) vObj (.chooseModes {
        minModes := .const 1
        maxModes := .const 1
        modes := #[e1, e2]
        chooseAtResolution := true
        chooser? := some (.controllerOf (.stepObjects vObj))
        isVillainousChoice := true
      }), ctx1)
  if whoStr0.contains '.' then return none
  let some (who, ctx1) := (parsePlayerWithCtx ctx whoStr0).orElse
      (fun _ => (parsePlayerFilter? whoStr0).map fun pf => (.matching pf.relation pf.pred, ctx)) | return none
  match who with
  | .matching rel pred =>
    let (vLoop, ctx2) := ctx1.allocLoopVar
    let mOpts : EffectParseOpts := {
      opts with
      initLastPlayer? := some (.stepPlayers vLoop)
      initLastSubject? := ctx2.lastSubject?
      initLastActionVar? := ctx2.lastActionVar?
      initNextVarIdx := ctx2.nextVarIdx
    }
    let some e1 := recParse m1Str mOpts | return none
    let some e2 := recParse m2Str mOpts | return none
    return some (.forEach (.eachPlayer { relation := rel, pred }) vLoop (.chooseModes {
      minModes := .const 1
      maxModes := .const 1
      modes := #[e1, e2]
      chooseAtResolution := true
      chooser? := some (.stepPlayers vLoop)
      isVillainousChoice := true
    }), ctx2)
  | _ =>
    let mOpts : EffectParseOpts := {
      opts with
      initLastPlayer? := some who
      initLastSubject? := ctx1.lastSubject?
      initLastActionVar? := ctx1.lastActionVar?
      initNextVarIdx := ctx1.nextVarIdx
    }
    let some e1 := recParse m1Str mOpts | return none
    let some e2 := recParse m2Str mOpts | return none
    return some (.chooseModes {
      minModes := .const 1
      maxModes := .const 1
      modes := #[e1, e2]
      chooseAtResolution := true
      chooser? := some who
      isVillainousChoice := true
    }, ctx1)

/-- Parse a standalone CR 701.55 villainous choice effect (only when the villainous
choice header begins in the first sentence; multi-sentence effects with a preceding
sentence fall through to `InstructionGrammar` where `parseVillainousChoiceClause?` runs). -/
def tryParseVillainousChoice? (cleaned : String) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect) : Option Effect := Id.run do
  let baseCtx : DiscourseCtx := {
    cardName := opts.cardName
    isTrigger := opts.isTrigger
    isSelfTrigger := opts.isSelfTrigger
    isSpell := opts.isSpell
    lastPlayer? := opts.initLastPlayer?
    lastSubject? := opts.initLastSubject?
    triggerPlayerRole? := opts.initTriggerPlayerRole?
    lastActionVar? := opts.initLastActionVar?
    nextVarIdx := opts.initNextVarIdx
  }
  let some (body, ctx1) := parseVillainousChoiceClause? baseCtx cleaned opts recParse | return none
  return some { targets := ctx1.toTargetSpec, body }

end Mtg.Engine.Parser
