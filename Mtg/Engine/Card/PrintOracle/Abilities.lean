import Mtg.Engine.Card.TriggeredAbility
import Mtg.Engine.Card.PrintOracle.RuleHelpers

/-!
# `PrintOracle` Token, Effect & Ability Printers

Focused printers for `GrantedAbility`, `CopyModification`, `TokenSpec`, `Effect`,
`TriggeredAbility`, `ActivatedAbility`, and `StaticAbility`, parameterized over
`PrintOracleHooks` so this module compiles in parallel with `PrintOracle.Instruction`.
-/

namespace Mtg.Engine
namespace PrintOracle


def printGrantedAbilityQuoteCore? (h : PrintOracleHooks) : GrantedAbility → Option String
  | .activated ab =>
    if ab.cost == CostSpec.tapOnly &&
        ab.effect.body == .player (.addMana .you { spec := .oneOf .anyColor (.const 1) }) then
      some "{T}: Add one mana of any color."
    else if ab.cost == CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self] &&
        ab.effect.body == .player (.addMana .you { spec := .oneOf .anyColor (.const 1) }) then
      some "{T}, Sacrifice this token: Add one mana of any color."
    else if ab.cost == CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self] then
      match ab.effect.body with
      | .player (.addMana .you { spec := .oneOf .anyColor (.const n), .. }) =>
        some s!"\{T}, Sacrifice this token: Add {englishNumber n.toNat} mana of any one color."
      | _ => some (h.printActivatedAbility { selfRef := "this token" } ab)
    else if ab.tag? == some (.equip none) then
      some s!"Equip {ab.cost.mana}"
    else
      some (h.printActivatedAbility { selfRef := "this token" } ab)
  | .triggered ab =>
    match ab.pattern, ab.effect.body with
    | .thisAttacks, .optional .you none
        (.moveZone (.topOfLibrary .you (.const n)) .graveyard .mill _) .noop 1 =>
      if n == 1 then some "Whenever this token attacks, you may mill a card."
      else some s!"Whenever this token attacks, you may mill {n.toNat} cards."
    | .thisAttacks, .player (.scry .you (.const n)) =>
      some s!"Whenever this token attacks, scry {n.toNat}."
    | .thisAttacks, .player (.surveil .you (.const n)) =>
      some s!"Whenever this token attacks, surveil {n.toNat}."
    | .thisAttacks, .moveZone (.target 0) .graveyard .destroy _ =>
      if ab.effect.targets == .land then
        some "Whenever this token attacks, destroy target land."
      else some (h.printTriggeredAbility ab)
    | .gainLife .you none, .permanent (.modifyCounters (.put .plusOnePlusOne (.const n)) .this none) =>
      if n == 1 then some "Whenever you gain life, put a +1/+1 counter on this token."
      else some s!"Whenever you gain life, put {plusOnePlusOneCountersPhrase n.toNat} on this token."
    | .landYouControlEnters, .permanent (.modifyCounters (.put .plusOnePlusOne (.const n)) .this none) =>
      if n == 1 then some "Whenever a land you control enters, put a +1/+1 counter on this token."
      else some s!"Whenever a land you control enters, put {plusOnePlusOneCountersPhrase n.toNat} on this token."
    | .stepBegins .end (.player .any) false false, .moveZone .this .graveyard .sacrifice _ =>
      match ab.interveningIf? with
      | some c => some s!"At the beginning of the end step, if {toOracleStr c { capitalize := false }}, sacrifice this token."
      | none => some "At the beginning of the end step, sacrifice this token."
    | _, _ => some (h.printTriggeredAbility ab)
  | .static sa =>
    match sa with
    | .ruleModifying none (.combat (.cantBlock .self none)) =>
      some "This token can't block."
    | .ruleModifying none (.all #[
        .combat (.cantBlockMatching (.sameAs .this) (.all #[.hasType .creature, .not (.hasSubtype (.literal s1))])),
        .combat (.cantBeBlockedBy .self (.all #[.hasType .creature, .not (.hasSubtype (.literal s2))]))
      ]) =>
      if s1 == .spirit && s2 == .spirit then
        some "This token can't block or be blocked by non-Spirit creatures."
      else
        some (h.printStaticAbility { selfRef := "this token" } sa)
    | .ruleModifying none (.combat (.attacksEachCombatIfAble .self none none none none false)) =>
      some "This token attacks each combat if able."
    | .ruleModifying none (.combat (.maxBlockers .self n)) =>
      let w := if n == 1 then "one creature" else s!"{englishNumber n} creatures"
      some s!"This token can't be blocked by more than {w}."
    | .ruleModifying none (.game (.cantPhaseIn _)) =>
      some "Permanents can't phase in."
    | .continuous none sc (.modifyPT (.const p) (.const t)) =>
      if sc == StaticAbility.scopeEquippedCreature then
        let ps := if p >= 0 then s!"+{p}" else s!"{p}"
        let ts := if t >= 0 then s!"+{t}" else s!"{t}"
        some s!"Equipped creature gets {ps}/{ts}"
      else
        some (h.printStaticAbility { selfRef := "this token" } sa)
    | .characteristicDefining (.setPT (some p) (some t)) =>
      if p == t then
        some s!"This creature's power and toughness are each equal to {toOracleStr p { capitalize := false }}."
      else
        some s!"This creature's power is equal to {toOracleStr p { capitalize := false }} and its toughness is equal to {toOracleStr t { capitalize := false }}."
    | _ => some (h.printStaticAbility { selfRef := "this token" } sa)
  | .keyword _ => none

def printCopyModPhraseCore? (h : PrintOracleHooks) : CopyModification → Option String
  | .setName name => some s!"its name is {name}"
  | .setBasePT p t => some s!"it's {p}/{t}"
  | .addSupertypes sups =>
    if sups.isEmpty then none
    else some s!"it's {String.intercalate " " (sups.toList.map Supertype.oracleWord)}"
  | .addTypes tys =>
    if tys.isEmpty then none
    else some s!"it's {String.intercalate " " (tys.toList.map CardType.oracleWord)} in addition to its other types"
  | .setTypes tys =>
    if tys.isEmpty then none
    else
      let w := String.intercalate " " (tys.toList.map CardType.oracleWord)
      some s!"it's {indefinite w} {w} and it loses all other card types"
  | .addSubtypes subs =>
    if subs.isEmpty then none
    else some s!"it's a {String.intercalate " " (subs.toList.map CardSubtype.englishName)} in addition to its other types"
  | .setSubtypes subs =>
    if subs.isEmpty then none
    else
      let w := String.intercalate " " (subs.toList.map CardSubtype.englishName)
      some s!"its subtypes are {w}"
  | .replaceCreatureSubtypes subs =>
    if subs.isEmpty then none
    else some s!"its creature types are {String.intercalate " " (subs.toList.map CardSubtype.englishName)}"
  | .addColors cols =>
    let cs := cols.toList.map Color.englishName
    if cs.isEmpty then none
    else some s!"it's {String.intercalate " and " cs} in addition to its other colors"
  | .setColors cols =>
    let cs := cols.toList.map Color.englishName
    if cs.isEmpty then some "it's colorless"
    else some s!"it's {String.intercalate " and " cs}"
  | .removeSupertype s => some s!"it isn't {s.oracleWord}"
  | .addKeywords kws =>
    if kws.isEmpty then none
    else some s!"it has {KeywordAbility.joinedAnd kws}"
  | .addKeywordIfMissing tag kw =>
    some s!"it has {KeywordAbility.toOracleStr { capitalize := false } kw} if that creature doesn't have {tag.oracleName}"
  | .addAbilities abs =>
    let qs := abs.toList.filterMap (printGrantedAbilityQuoteCore? h)
    if qs.isEmpty then none
    else some s!"it has {String.intercalate " and " (qs.map fun q => s!"\"{q.replace "\"" "'"}\"")}"
  | .keepSelfAbility =>
    some "it has this ability"
  | .keepOtherAbilities =>
    some "it has this creature's other abilities"
  | .setHalfOriginalPT roundUp =>
    let roundS := if roundUp then "rounded up" else "rounded down"
    some s!"its power is half that creature's power and its toughness is half that creature's toughness, {roundS}"
  | .removeManaCost =>
    some "it has no mana cost"
  | .setStartingLoyalty n =>
    some s!"its starting loyalty is {n}"
  | .keepSelfPT =>
    some "its power and toughness are equal to this creature's power and toughness"

def printCustomTokenNounCore (h : PrintOracleHooks) (s : CustomTokenSpec) : String :=
  let supParts := s.supertypes.toList.map Supertype.oracleWord
  let isSimplePT : ValueExpr → Bool
    | .const _ | .chosenX => true
    | _ => false
  let (ptParts, ptSuffix) :=
    match s.power?, s.toughness? with
    | some p, some t =>
      if (isSimplePT p && isSimplePT t) || p == t then
        ([s!"{toOracleStr p}/{toOracleStr t}"], [])
      else
        ([], [s!"with power equal to {toOracleStr p { capitalize := false }} and toughness equal to {toOracleStr t { capitalize := false }}"])
    | _, _ => ([], [])
  let colorParts :=
    if s.colors.isColorless then ["colorless"]
    else [String.intercalate " and " (s.colors.toList.map Color.englishName)]
  let subtypeParts := s.subtypes.toList.map CardSubtype.englishName
  let typeParts := s.types.toList.map CardType.oracleWord
  let extraKws := s.abilities.filterMap fun | .keyword k => some k | _ => none
  let kwList := (s.keywords ++ extraKws).toList.map (KeywordAbility.toOracleStr { capitalize := false })
  let kwSuffix :=
    if kwList.isEmpty then []
    else ["with " ++ String.intercalate " and " kwList]
  let defaultName := String.intercalate " " subtypeParts
  let nameSuffix :=
    match s.name? with
    | some n => if n == defaultName then [] else [s!"named {n}"]
    | none => []
  let abilityQuotes := s.abilities.toList.filterMap (printGrantedAbilityQuoteCore? h)
  let abilitySuffix :=
    if abilityQuotes.isEmpty then []
    else ["with " ++ String.intercalate " and " (abilityQuotes.map fun q => s!"\"{q.replace "\"" "'"}\"")]
  String.intercalate " "
    (supParts ++ ptParts ++ colorParts ++ subtypeParts ++ typeParts ++
      ["token"] ++ ptSuffix ++ kwSuffix ++ nameSuffix ++ abilitySuffix)

/-- Structured accumulator for inline-expressible CR 111.10 predefined-token
modifications collected by `collectPredefinedInline`. -/
structure PredefinedInlineParts where
  sups : List String := []
  pt : List String := []
  cols : List String := []
  nm : List String := []
  kws : List String := []
  abs : List String := []
  addCols : Option ColorSet := none
  addTys : List CardType := []
  addSubs : List CardSubtype := []
  setTys : List CardType := []
  setSubs : List CardSubtype := []

/-- Collect inline-expressible CR 111.10 sentence-3 modifications on a predefined
token strictly in canonical parser order:
- stage `0`: `.addSupertypes` -> `1`
- stage `≤ 1`: `.setBasePT` -> `2`
- stage `≤ 2`: `.setColors` -> `3`
- stage `≤ 3`: classic inline tail (`.setName` -> `4`, `.addKeywords` -> `5`,
  non-keyword `.addAbilities` -> `6`), OR a comma-free additive `that's`/`that are`
  clause (`.addColors` -> `7`, `.addTypes` -> `8`, `.addSubtypes` -> `9`), OR a
  comma-free replacing `that's`/`that are` clause (`.setTypes` -> `10`,
  `.replaceCreatureSubtypes` / non-creature `.setSubtypes` -> `11`).
Any out-of-order modification, duplicate slot, or unsupported modification
returns `none` so callers fall back to `, except …` and preserve exact
`Array CopyModification` order for structural `ToOracle` round-tripping. -/
def collectPredefinedInline (h : PrintOracleHooks)
    (stage : Nat) (acc : PredefinedInlineParts) :
    List CopyModification → Option PredefinedInlineParts
  | [] => some acc
  | m :: rest =>
    match m with
    | .addSupertypes ss =>
      if stage > 0 || ss.isEmpty then none
      else collectPredefinedInline h 1
        { acc with sups := ss.toList.map Supertype.oracleWord } rest
    | .setBasePT p t =>
      if stage > 1 then none
      else collectPredefinedInline h 2
        { acc with pt := [s!"{p}/{t}"] } rest
    | .setColors cs =>
      if stage > 2 then none
      else
        let cPart :=
          if cs.isColorless then ["colorless"]
          else [String.intercalate " and " (cs.toList.map Color.englishName)]
        collectPredefinedInline h 3 { acc with cols := cPart } rest
    | .setName n =>
      if stage > 3 then none
      else collectPredefinedInline h 4 { acc with nm := [s!"named {n}"] } rest
    | .addKeywords ks =>
      if stage > 4 || ks.isEmpty then none
      else
        let kParts := ks.toList.map (KeywordAbility.toOracleStr { capitalize := false })
        collectPredefinedInline h 5 { acc with kws := kParts } rest
    | .addAbilities gas =>
      if stage > 5 || gas.isEmpty then none
      else if gas.toList.any (fun | .keyword _ => true | _ => false) then none
      else
        let quotes := gas.toList.filterMap (printGrantedAbilityQuoteCore? h)
        if quotes.length != gas.size then none
        else collectPredefinedInline h 6 { acc with abs := quotes } rest
    | .addColors cs =>
      if stage > 3 || cs.isColorless then none
      else collectPredefinedInline h 7 { acc with addCols := some cs } rest
    | .addTypes tys =>
      if (stage > 3 && stage != 7) || tys.isEmpty then none
      else collectPredefinedInline h 8 { acc with addTys := tys.toList } rest
    | .addSubtypes subs =>
      if (stage > 3 && stage != 7 && stage != 8) || subs.isEmpty ||
          subs.any (fun s => s.englishName.contains ' ') then none
      else collectPredefinedInline h 9 { acc with addSubs := subs.toList } rest
    | .setTypes tys =>
      if stage > 3 || tys.isEmpty ||
          (tys.contains .artifact && tys.contains .creature) then none
      else collectPredefinedInline h 10 { acc with setTys := tys.toList } rest
    | .replaceCreatureSubtypes subs =>
      if (stage > 3 && stage != 10) || subs.isEmpty ||
          !subs.all (fun s => s.kind == .creature && !s.englishName.contains ' ') then none
      else collectPredefinedInline h 11 { acc with setSubs := subs.toList } rest
    | .setSubtypes subs =>
      if (stage > 3 && stage != 10) || subs.isEmpty ||
          !subs.any (fun s => s.kind != .creature) ||
          subs.any (fun s => s.englishName.contains ' ') then none
      else collectPredefinedInline h 11 { acc with setSubs := subs.toList } rest
    | _ => none

/-- Render a modified predefined token using inline Oracle syntax (and comma-free
`that's …` / `that are …` additive or replacing clauses) when modifications are
in canonical parser order, or `none` to fall back to `, except …`. -/
def printPredefinedInlineCore? (h : PrintOracleHooks) (p : PredefinedToken)
    (mods : Array CopyModification) (plural : Bool) : Option String :=
  match collectPredefinedInline h 0 {} mods.toList with
  | none => none
  | some acc =>
    let baseNoun := if plural then s!"{p.name} tokens" else p.oracleNoun
    let kwSuffix :=
      if acc.kws.isEmpty then []
      else ["with " ++ String.intercalate " and " acc.kws]
    let abSuffix :=
      if acc.abs.isEmpty then []
      else ["with " ++ String.intercalate " and " (acc.abs.map fun q => s!"\"{q.replace "\"" "'"}\"")]
    let fmtNounPhrase (colParts : List String) (subs : List CardSubtype) (tys : List CardType) : String :=
      let subWords :=
        if plural && tys.isEmpty then
          match subs.reverse with
          | last :: revInit => revInit.reverse.map CardSubtype.englishName ++ [last.pluralName]
          | [] => []
        else subs.map CardSubtype.englishName
      let tyWords :=
        if plural then
          match tys.reverse with
          | last :: revInit =>
            revInit.reverse.map CardType.oracleWord ++ [last.pluralName.map Char.toLower]
          | [] => []
        else tys.map CardType.oracleWord
      String.intercalate " " (colParts ++ subWords ++ tyWords)
    let thatSuffix :=
      if acc.addCols.isSome || !acc.addTys.isEmpty || !acc.addSubs.isEmpty then
        let colParts :=
          match acc.addCols with
          | some cs => [String.intercalate " and " (cs.toList.map Color.englishName)]
          | none => []
        if acc.addTys.isEmpty && acc.addSubs.isEmpty then
          let cStr := String.intercalate " " colParts
          if plural then [s!"that are {cStr} in addition to their other colors"]
          else [s!"that's {cStr} in addition to its other colors"]
        else
          let phrase := fmtNounPhrase colParts acc.addSubs acc.addTys
          let kindS := if acc.addCols.isSome then "colors and types" else "types"
          if plural then [s!"that are {phrase} in addition to their other {kindS}"]
          else [s!"that's {indefinite phrase} {phrase} in addition to its other {kindS}"]
      else if !acc.setTys.isEmpty || !acc.setSubs.isEmpty then
        let phrase := fmtNounPhrase [] acc.setSubs acc.setTys
        if plural then [s!"that are {phrase}"]
        else [s!"that's {indefinite phrase} {phrase}"]
      else []
    some (String.intercalate " " (acc.sups ++ acc.pt ++ acc.cols ++ [baseNoun] ++ acc.nm ++ kwSuffix ++ abSuffix ++ thatSuffix))

def printTokenNounCore (h : PrintOracleHooks) : TokenSpec → String
  | .predefined p mods =>
    if mods.isEmpty then p.oracleNoun
    else match printPredefinedInlineCore? h p mods false with
      | some s => s
      | none =>
        let modParts := mods.toList.filterMap (printCopyModPhraseCore? h)
        if modParts.isEmpty then p.oracleNoun
        else s!"{p.oracleNoun}, except {String.intercalate ", " modParts}"
  | .namedCard c => c.oracleNoun
  | .custom s => printCustomTokenNounCore h s
  | .copyOf ref mods =>
    let refS := toOracleStr ref { capitalize := false }
    let modParts := mods.toList.filterMap (printCopyModPhraseCore? h)
    if modParts.isEmpty then s!"token that's a copy of {refS}"
    else s!"token that's a copy of {refS}, except {String.intercalate ", " modParts}"

def printTokenPluralNounCore (h : PrintOracleHooks) (t : TokenSpec) : String :=
  match t with
  | .copyOf .attachedHost #[] => "tokens that are copies of equipped creature"
  | .predefined p mods =>
    if mods.isEmpty then s!"{p.name} tokens"
    else match printPredefinedInlineCore? h p mods true with
      | some s => s
      | none =>
        let modParts := mods.toList.filterMap (printCopyModPhraseCore? h)
        if modParts.isEmpty then s!"{p.name} tokens"
        else s!"{p.name} tokens, except {String.intercalate ", " modParts}"
  | _ =>
    let s := printTokenNounCore h t
    match s.splitOn "\"" with
    | pre :: rest => String.intercalate "\"" (pre.replace "token" "tokens" :: rest)
    | [] => s

def printTokenCreatePhraseCore (h : PrintOracleHooks) (t : TokenSpec) (n : Nat) (tapped := false) : String :=
  let tappedS := if tapped then "tapped " else ""
  if n == 1 then
    s!"create a {tappedS}{printTokenNounCore h t}"
  else
    s!"create {englishNumber n} {tappedS}{printTokenPluralNounCore h t}"

def printEffectCore (h : PrintOracleHooks) (ctx : PrintCtx) (e : Effect) : String :=
  let base :=
    match e.targets.slots.toList with
    | [slot] =>
      match slot.forEach? with
      | some pf =>
        let who :=
          if pf == PlayerFilter.opponent then "each opponent"
          else if pf == PlayerFilter.any then "each player"
          else
            let raw := ToOracle.toOracle { ctx with capitalize := false } pf
            let core :=
              if raw.startsWith "an " then (raw.drop 3).copy
              else if raw.startsWith "a " then (raw.drop 2).copy
              else raw
            s!"each {core}"
        let innerDom :=
          if pf == PlayerFilter.opponent then slot.domain.substituteOpponent .thatPlayer
          else slot.domain
        let innerTargets : TargetSpec := {
          e.targets with slots := #[{ slot with domain := innerDom, forEach? := none }]
        }
        let full :=
          match e.body with
          | .seq xs =>
            if hxs : xs.size >= 2 then
              if !(instrMentionedSlots xs[0]).contains 0 then
                let s0 := h.printInstructionWith { ctx with capitalize := false } innerTargets xs[0] #[]
                let restInstr := if xs.size == 2 then xs[1] else .seq (xs.extract 1 xs.size)
                let restS := h.printInstructionWith { ctx with capitalize := false } innerTargets restInstr #[]
                let s0Dot := if s0.endsWith "." then s0 else s!"{s0}."
                s!"{s0Dot} For {who}, {restS}"
              else
                let bodyS := h.printInstructionWith { ctx with capitalize := false } innerTargets e.body #[]
                s!"for {who}, {bodyS}"
            else
              let bodyS := h.printInstructionWith { ctx with capitalize := false } innerTargets e.body #[]
              s!"for {who}, {bodyS}"
          | _ =>
            let bodyS := h.printInstructionWith { ctx with capitalize := false } innerTargets e.body #[]
            s!"for {who}, {bodyS}"
        if ctx.capitalize then capitalizeAscii full else full
      | none =>
        let handledInBody : Bool :=
          match slot.altDomainIf? with
          | some (.castPred (.wasKicked _), _) =>
            match e.body with
            | .moveZone (.target 0) (.hand .controller) .. => true
            | .bind _ (.moveZone (.target 0) (.hand .controller) ..) _ => true
            | _ => false
          | some (.castPred (.teamworkPaid _), _) =>
            match e.body with
            | .moveZone (.target 0) (.battlefield _) .put .. => true
            | _ => false
          | _ => false
        let altChoose? : Option (Condition × TargetDomain) :=
          if handledInBody then none
          else match slot.altDomainIf?, e.body with
          | some (altC, altDom), .ifCond cond _ _ => if altC == cond then none else some (altC, altDom)
          | some pair, _ => some pair
          | none, _ => none
        match altChoose? with
        | some (altC, altDom) =>
          let baseSlotS := slot.renderOracle { ctx with capitalize := false }
          let altSlotS := ({ slot with domain := altDom, altDomainIf? := none } : TargetSlot).renderOracle { ctx with capitalize := false }
          let condS := ToOracle.toOracle { ctx with capitalize := false } altC
          let bodyS := h.printInstructionWith { ctx with capitalize := true } e.targets e.body #[0]
          let full := s!"choose {baseSlotS}. If {condS}, instead choose {altSlotS}. {bodyS}"
          if ctx.capitalize then capitalizeAscii full else full
        | none =>
          if slot.count == .anyNumber && (match slot.domain with | .player _ => true | _ => false) &&
              !(instrMentionedSlots e.body).contains 0 then
            let slotS := slot.renderOracle { ctx with capitalize := false }
            let bodyS := h.printInstructionWith { ctx with capitalize := true } e.targets e.body #[]
            let full := s!"choose {slotS}. {bodyS}"
            if ctx.capitalize then capitalizeAscii full else full
          else h.printInstructionWith ctx e.targets e.body #[]
    | [slot0, slot1] =>
      match slot0.forEach?, slot1.forEach?, e.body with
      | none, some pf, .seq #[s0, s1] =>
        let who :=
          if pf == PlayerFilter.opponent then "each opponent"
          else if pf == PlayerFilter.any then "each player"
          else
            let raw := ToOracle.toOracle { ctx with capitalize := false } pf
            let core :=
              if raw.startsWith "an " then (raw.drop 3).copy
              else if raw.startsWith "a " then (raw.drop 2).copy
              else raw
            s!"each {core}"
        let innerDom :=
          if pf == PlayerFilter.opponent then slot1.domain.substituteOpponent .thatPlayer
          else slot1.domain
        let innerTargets1 : TargetSpec := {
          e.targets with slots := #[{ slot1 with domain := innerDom, forEach? := none }]
        }
        let s0Str := h.printInstructionWith { ctx with capitalize := true } { e.targets with slots := #[slot0] } s0 #[]
        let s1Str := h.printInstructionWith { ctx with capitalize := false } innerTargets1 s1 #[]
        let s0Dot := if s0Str.endsWith "." then s0Str else s!"{s0Str}."
        let full := s!"{s0Dot} For {who}, {s1Str}"
        if ctx.capitalize then capitalizeAscii full else full
      | _, _, _ => h.printInstructionWith ctx e.targets e.body #[]
    | _ => h.printInstructionWith ctx e.targets e.body #[]
  match e.targets.slots.findSome? (fun s => match s.xBound? with | some .eventAmount => none | other => other) with
  | some xv =>
    if (base.map Char.toLower).contains "where x is " then base
    else s!"{base}, where X is {ToOracle.toOracle { ctx with capitalize := false } xv}"
  | none => base

def printTriggeredAbilityCore (h : PrintOracleHooks) (ab : TriggeredAbility) : String :=
  if ab.isSagaChapter then
    s!"When a lore counter is put on this Saga, {printEffectCore h { capitalize := false } ab.effect}."
  else if ab.isManaSpentCastScry then
    let n :=
      match ab.effect.body with
      | .player (.scry _ (.const k)) => k.toNat
      | _ => 1
    s!"When that mana is spent to cast a creature spell that shares a creature type with your commander, scry {n}."
  else if ab.pattern == TriggerPattern.stepYourEndStep && ab.effect.targets.isEmpty &&
      ab.effect.body == .permanent (.setDesignation .this .solved true) && ab.limit == .unlimited then
    match ab.interveningIf? with
    | some (.all #[solveCond, .not (.all #[.exists .this, .forAll .this (.hasDesignation .solved)])]) =>
      let condS := renderConditionClause { selfRef := "this Case", capitalize := false } solveCond
      s!"To solve — {capitalizeAscii condS}."
    | _ =>
      let clause0 := printEffectCore h { capitalize := false } ab.effect
      let inter := TriggeredAbility.interveningClause ab
      let dot := if clause0.endsWith "." then "" else "."
      s!"{TriggeredAbility.eventPrefix ab}{inter}, {clause0}{dot}"
  else
    let (isSolvedTrig, ab) :=
      match ab.pattern with
      | .whenCond inner c =>
        if c == solvedCondition then (true, { ab with pattern := inner }) else (false, ab)
      | _ => (false, ab)
    let solvedPrefix := if isSolvedTrig then "Solved — " else ""
    if ab.isModal then
      let once :=
        match ab.limit with
        | .onceEachTurn => " This ability triggers only once each turn."
        | .timesEachTurn 2 => " This ability triggers only twice each turn."
        | .timesEachTurn n => s!" This ability triggers only {englishNumber n} times each turn."
        | .once => " This ability triggers only once."
        | _ => ""
      match ab.effect.body with
      | .chooseModes spec =>
        let isInlineCounterPutChoice : Bool :=
          spec.chooseAtResolution && !ab.effect.targets.isEmpty &&
            match spec.modes.toList with
            | [{ targets := t0, body := .permanent (.modifyCounters (.put _ _) obj1 none) },
               { targets := t1, body := .permanent (.modifyCounters (.put _ _) obj2 none) }] =>
              t0.isEmpty && t1.isEmpty && obj1 == obj2
            | _ => false
        let isInlineTokenChoice : Bool :=
          spec.chooseAtResolution && spec.modes.size ≥ 2 && spec.chooser?.isNone &&
            spec.modes.all fun m =>
              m.targets.isEmpty &&
              match m.body with
              | .create (.tokens .you (.const 1) _ md) => md == {}
              | _ => false
        if isInlineCounterPutChoice || isInlineTokenChoice then
          let body := printEffectCore h { capitalize := false } ab.effect
          s!"{solvedPrefix}{TriggeredAbility.eventPrefix ab}{TriggeredAbility.interveningClause ab}, {body}.{once}"
        else if h2 : spec.chooseAtResolution ∧ spec.modes.size = 2 ∧ ab.effect.targets.isEmpty then
          match spec.chooser? with
          | some who =>
            let whoS := printPlayerRef { capitalize := false } .none who
            s!"{solvedPrefix}{TriggeredAbility.eventPrefix ab}{TriggeredAbility.interveningClause ab}, {whoS} faces a villainous choice — {printEffectCore h { capitalize := true } (spec.modes[0]'(by omega))}, or {printEffectCore h { capitalize := false } (spec.modes[1]'(by omega))}.{once}"
          | none =>
            s!"{solvedPrefix}{TriggeredAbility.eventPrefix ab}{TriggeredAbility.interveningClause ab}, {printEffectCore h { capitalize := false } (spec.modes[0]'(by omega))} or {printEffectCore h { capitalize := false } (spec.modes[1]'(by omega))}.{once}"
        else
          let modeTexts := ab.modeEffects.toList.map fun m =>
            let txt := capitalizeAscii (printEffectCore h { capitalize := false } m)
            let txt := if txt.endsWith "." then txt else s!"{txt}."
            s!"• {txt}"
          let hdr0 := ModalSpec.modalHeader { capitalize := false } spec
          let hdr :=
            match spec.alwaysEffect? with
            | some ae =>
              let aeS := h.printInstructionWith { capitalize := false } ab.effect.targets ae #[]
              if hdr0.endsWith " —" then s!"{(hdr0.dropEnd 2).copy} and {aeS} —"
              else s!"{hdr0} and {aeS}"
            | none => hdr0
          s!"{solvedPrefix}{TriggeredAbility.eventPrefix ab}{TriggeredAbility.interveningClause ab}, {hdr} {" ".intercalate modeTexts}{once}"
      | _ =>
        let modeTexts := ab.modeEffects.toList.map fun m =>
          let txt := capitalizeAscii (printEffectCore h { capitalize := false } m)
          let txt := if txt.endsWith "." then txt else s!"{txt}."
          s!"• {txt}"
        s!"{solvedPrefix}{TriggeredAbility.eventPrefix ab}{TriggeredAbility.interveningClause ab}, choose one — {" ".intercalate modeTexts}{once}"
    else
      let once :=
        match ab.limit with
        | .onceEachTurn => " This ability triggers only once each turn."
        | .timesEachTurn 2 => " This ability triggers only twice each turn."
        | .timesEachTurn n => s!" This ability triggers only {englishNumber n} times each turn."
        | .once => " This ability triggers only once."
        | _ => if ab.optionalOnceEachTurn then " Do this only once each turn." else ""
      let eminencePrefix :=
        if ab.activeZones.contains .command && ab.activeZones.contains .battlefield then "Eminence — "
        else ""
      let eminenceSuffix :=
        if ab.activeZones.contains .command && ab.activeZones.contains .battlefield then
          " This ability triggers only if this creature is in the command zone or on the battlefield."
        else ""
      let clause0 :=
        match ab.interveningIf?, ab.effect.body with
        | some _, .ifCond cond t e =>
          if e != Instruction.noop then
            let eS := h.printInstructionWith { capitalize := false } ab.effect.targets e #[]
            let seen1 := instrMentionedSlots e
            let cS := ToOracle.toOracle { selfRef := "this permanent", capitalize := false } cond
            let tS := h.printInstructionWith { capitalize := false } ab.effect.targets t seen1
            let eDot := if eS.endsWith "." then eS else s!"{eS}."
            s!"{eDot} If {cS}, {tS} instead"
          else printEffectCore h { capitalize := false } ab.effect
        | none, .ifCond cond t .noop =>
          let tS := h.printInstructionWith { capitalize := false } ab.effect.targets t #[]
          let cS := ToOracle.toOracle { selfRef := "this permanent", capitalize := false } cond
          if !tS.isEmpty && !tS.contains '.' then s!"{tS} if {cS}"
          else
            match t with
            | .stack (.copyStackObject ..)
            | .optional _ (some _) (.queueReflexiveTrigger ..) .noop _ =>
              match tS.splitOn ". " with
              | first :: rest =>
                if !rest.isEmpty then s!"{first} if {cS}. {String.intercalate ". " rest}"
                else printEffectCore h { capitalize := false } ab.effect
              | [] => printEffectCore h { capitalize := false } ab.effect
            | _ => printEffectCore h { capitalize := false } ab.effect
        | none, .seq steps =>
          if hge : steps.size >= 2 then
            match steps[0]'(by omega) with
            | .ifCond cond t .noop =>
              let tS := h.printInstructionWith { capitalize := false } ab.effect.targets t #[]
              let cS := ToOracle.toOracle { selfRef := "this permanent", capitalize := false } cond
              if !tS.isEmpty && !tS.contains '.' then
                let seen1 := instrMentionedSlots (steps[0]'(by omega))
                let restS := h.printInstructionWith { capitalize := true } ab.effect.targets (.seq (steps.extract 1 steps.size)) seen1
                s!"{tS} if {cS}. {restS}"
              else printEffectCore h { capitalize := false } ab.effect
            | _ => printEffectCore h { capitalize := false } ab.effect
          else printEffectCore h { capitalize := false } ab.effect
        | none, .bind _ (.ifCond cond t .noop) rest =>
          let tS := h.printInstructionWith { capitalize := false } ab.effect.targets t #[]
          let cS := ToOracle.toOracle { selfRef := "this permanent", capitalize := false } cond
          if !tS.isEmpty && !tS.contains '.' then
            let seen1 := instrMentionedSlots (.ifCond cond t .noop)
            let restS := h.printInstructionWith { capitalize := true } ab.effect.targets rest seen1
            s!"{tS} if {cS}. {restS}"
          else printEffectCore h { capitalize := false } ab.effect
        | _, _ => printEffectCore h { capitalize := false } ab.effect
      let clause :=
        if ab.activeZones == #[.graveyard] && !(clause0.map Char.toLower).contains "graveyard" then
          clause0.replace "return this permanent " "return this card from your graveyard "
        else clause0
      let inter := TriggeredAbility.interveningClause ab
      let dot := if clause.endsWith "." then "" else "."
      s!"{solvedPrefix}{eminencePrefix}{TriggeredAbility.eventPrefix ab}{inter}, {clause}{dot}{once}{eminenceSuffix}"


def printActivatedAbilityCore (h : PrintOracleHooks) (ctx : PrintCtx) (ab : ActivatedAbility) : String :=
  match ab.tag? with
  | some (.crew n) => s!"Crew {n}"
  | some (.saddle n) => s!"Saddle {n}"
  | some .station => "Station"
  | _ =>
  match ab.effect.body with
  | .permanent (.setDesignation .this (.classLevel n) true) =>
    if ab.timing == .sorcery && ab.turnLimit?.isNone && ab.lifetimeLimit?.isNone then
      s!"{ab.cost.toNotation}: Level {n}"
    else s!"{ab.cost.toNotation}: {ctx.selfRef}'s level becomes {n}."
  | _ =>
  if ab.isEquip then
    let pay := if ab.cost.payLife != 0 then s!", Pay {ab.cost.payLife} life" else ""
    let nonManaCost := ab.cost.items.any fun | .mana _ => false | _ => true
    let subtype? :=
      ab.equipSubtype?.orElse fun _ => ab.effect.targetSpec.creatureYouControlSubtype?
    let worthy := ab.isEquipWorthy || ab.effect.targetSpec.isWorthyCreatureYouControl
    let base :=
      match subtype? with
      | some t => s!"Equip {t} {ab.cost.mana}{pay}"
      | none =>
        if worthy then s!"Equip worthy {ab.cost.mana}{pay}"
        else if pay != "" && !ab.cost.mana.symbols.isEmpty then s!"Equip—{ab.cost.mana}{pay}"
        else if nonManaCost then s!"Equip—{ab.cost.toNotation}"
        else s!"Equip {ab.cost.mana}"
    let (isSolvedEq, _) := peelSolvedCond ab.condition?
    let solvedPfx := if isSolvedEq then "Solved — " else ""
    let limParts : List String :=
      (match ab.turnLimit? with
       | some 1 => ["Activate only once each turn."]
       | some n => [s!"Activate no more than {englishNumber n} times each turn."]
       | none => []) ++
      (ab.costReductions.toList.map (renderCostReduction ctx) |>.filter (!·.isEmpty))
    if limParts.isEmpty then s!"{solvedPfx}{base}"
    else
      let baseDot := if base.endsWith "." then base else s!"{base}."
      s!"{solvedPfx}{baseDot} {String.intercalate " " limParts}"
  else if ab.isFortify then
    KeywordAbility.toOracleStr { capitalize := true } (.fortify ab.cost)
  else if ab.isAuraSwap then
    KeywordAbility.toOracleStr { capitalize := true } (.auraSwap ab.cost)
  else
  match ab.typecyclingLabel? with
  | some t => s!"{t}cycling {ab.cost.mana}"
  | none =>
    let actCtx : PrintCtx := { ctx with capitalize := true }
    let fixDeals (s : String) : String :=
      if s.startsWith "Deals " then s!"{capitalizeAscii ctx.selfRef} deals{s.drop 5}"
      else s
    let rawBody0 :=
      match ab.effect.targets.isEmpty, ab.effect.body with
      | true, .player (.addMana .you mp) => mp.toOracleSentence ctx
      | _, _ =>
        if ab.isModal then
          let modes := ab.allModes.toList.map fun (m : Effect) =>
            let s : String := fixDeals (printEffectCore h actCtx m)
            let s := if s.endsWith "." then s else s!"{s}."
            s!"• {s}"
          let hdr :=
            match ab.effect.body with
            | .chooseModes spec =>
              let hdr0 := ModalSpec.modalHeader actCtx spec
              match spec.alwaysEffect? with
              | some ae =>
                let aeS := h.printInstructionWith { actCtx with capitalize := false } ab.effect.targets ae #[]
                if hdr0.endsWith " —" then s!"{(hdr0.dropEnd 2).copy} and {aeS} —"
                else s!"{hdr0} and {aeS}"
              | none => hdr0
            | _ => "Choose one —"
          s!"{hdr} {String.intercalate " " modes}"
        else
          let s := fixDeals (printEffectCore h actCtx ab.effect)
          if s.isEmpty || s.endsWith "." || s.endsWith "\"" then s else s!"{s}."
    let rawBody :=
      if ab.activeZones == #[.graveyard] then
        let retOwnerHand := s!"Return {ctx.selfRef} to its owner's hand"
        let retSelf := s!"Return {ctx.selfRef} "
        let putBf := s!"Put {ctx.selfRef} onto the battlefield"
        if rawBody0.startsWith retOwnerHand then
          s!"Return this card from your graveyard to your hand{rawBody0.drop retOwnerHand.length}"
        else if rawBody0.startsWith retSelf then
          s!"Return this card from your graveyard {rawBody0.drop retSelf.length}"
        else if rawBody0.startsWith putBf then
          s!"Return this card from your graveyard to the battlefield{rawBody0.drop putBf.length}"
        else
          rawBody0
      else if ab.activeZones == #[.graveyard, .exile] then
        let putBf := s!"Put {ctx.selfRef} onto the battlefield"
        let retBf := s!"Return {ctx.selfRef} to the battlefield"
        let retSelf := s!"Return {ctx.selfRef} "
        if rawBody0.startsWith putBf then
          s!"Return this card from your graveyard or from exile to the battlefield{rawBody0.drop putBf.length}"
        else if rawBody0.startsWith retBf then
          s!"Return this card from your graveyard or from exile to the battlefield{rawBody0.drop retBf.length}"
        else if rawBody0.startsWith retSelf then
          s!"Return this card from your graveyard or from exile {rawBody0.drop retSelf.length}"
        else
          rawBody0
      else
        rawBody0
    let (isSolvedAct, effCond?) :=
      if ab.tag?.isNone then peelSolvedCond ab.condition?
      else if ab.tag? == some .forecast then (false, peelForecastCond ab.condition?)
      else (false, ab.condition?)
    let prefixTag :=
      match ab.tag? with
      | some .exhaust => "Exhaust — "
      | some .boast => "Boast — "
      | some .powerUp => "Power-up — "
      | some .forecast => "Forecast — "
      | _ => if isSolvedAct then "Solved — " else ""
    let clauses : List String := Id.run do
      let mut clauses : List String := []
      for r in ab.costReductions do
        let rs := renderCostReduction ctx r
        if !rs.isEmpty then clauses := clauses ++ [rs]
      if ab.anyPlayerCanActivate then
        if ab.timing == .sorcery && !ab.isPowerUp then
          clauses := clauses ++ ["Any player may activate this ability but only as a sorcery."]
        else
          clauses := clauses ++ ["Any player may activate this ability."]
      else if ab.opponentsOnlyCanActivate then
        if ab.timing == .sorcery && !ab.isPowerUp then
          clauses := clauses ++ ["Only your opponents may activate this ability and only as a sorcery."]
        else
          clauses := clauses ++ ["Only your opponents may activate this ability."]
      else if ab.timing == .sorcery && !ab.isPowerUp then
        clauses := clauses ++ ["Activate only as a sorcery."]
      let isYourTurnExile := effCond? == some .isYourTurn && ab.activeZones == #[.exile]
      if let some cond := effCond? then
        if isYourTurnExile then
          clauses := clauses ++ ["Activate only during your turn and only if this card is exiled."]
        else if !ab.isBoast || cond != ActivatedAbility.condSourceAttackedThisTurn then
          if cond == .isYourTurn then
            clauses := clauses ++ ["Activate only during your turn."]
          else if cond == .not .isYourTurn then
            clauses := clauses ++ ["Activate only during an opponent's turn."]
          else if cond == ActivatedAbility.condEnteredThisTurnOrControlBasicLand then
            clauses := clauses ++ ["Activate only if this land entered this turn or if you control a basic land."]
          else if cond == ActivatedAbility.condControlsLegendaryCreature then
            clauses := clauses ++ ["Activate only if you control a legendary creature."]
          else if cond == ActivatedAbility.condAttackedWithCreaturesAtLeast 2 then
            clauses := clauses ++ ["Activate only if you attacked with two or more creatures this turn."]
          else if cond == ActivatedAbility.condOpponentDealtNoncombatDamageThisTurn then
            clauses := clauses ++ ["Activate only if an opponent has been dealt noncombat damage this turn."]
          else if cond == ActivatedAbility.condJaceLoyaltyAtLeast 25 then
            clauses := clauses ++ ["Activate only if there are twenty-five or more loyalty counters among Jaces you control."]
          else
            match cond with
            | .exists (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .stat .toughness .ge (.const n) false])) =>
              clauses := clauses ++ [s!"Activate only if you control a creature with toughness {n.toNat} or greater."]
            | .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.isCard, .hasType .creature]))) (.const n) =>
              let cards := if n == 1 then "a creature card" else s!"{n.toNat} or more creature cards"
              clauses := clauses ++ [s!"Activate only if there are {cards} in your graveyard."]
            | .duringStep st =>
              clauses := clauses ++ [s!"Activate only during the {st.englishName}."]
            | .all #[.isYourTurn, .duringStep .upkeep] =>
              if ab.tag? != some .forecast then
                clauses := clauses ++ ["Activate only during your upkeep."]
            | .all #[.isYourTurn, c] =>
              clauses := clauses ++ [s!"Activate only during your turn and only if {toOracleStr c { ctx with capitalize := false }}."]
            | .beforeFirstCombatAttackers =>
              clauses := clauses ++ ["Activate only during your turn, before attackers are declared."]
            | _ =>
              clauses := clauses ++ [s!"Activate only if {toOracleStr cond { ctx with capitalize := false }}."]
      if let some n := ab.turnLimit? then
        if !ab.isBoast && !(ab.tag? == some .forecast && n == 1) then
          if n == 1 then clauses := clauses ++ ["Activate only once each turn."]
          else clauses := clauses ++ [s!"Activate no more than {englishNumber n} times each turn."]
      if let some n := ab.lifetimeLimit? then
        if !ab.isExhaust && !ab.isPowerUp then
          if n == 1 then clauses := clauses ++ ["Activate only once."]
          else clauses := clauses ++ [s!"Activate no more than {englishNumber n} times."]
      if ab.convokeCreatures then
        clauses := clauses ++ ["For each mana in this ability's activation cost, you may tap an untapped creature you control rather than pay that mana."]
      if ab.spendOnlyChosenColor then
        clauses := clauses ++ ["Spend only mana of the chosen color to activate this ability."]
      if let some c := ab.spendOnlyColorOnX? then
        clauses := clauses ++ [s!"Spend only {c.englishName} mana on X."]
      if ab.cantBeCopied && ab.xCantBeZero then
        clauses := clauses ++ ["This ability can't be copied and X can't be 0."]
      else if ab.cantBeCopied then
        clauses := clauses ++ ["This ability can't be copied."]
      else if ab.xCantBeZero then
        clauses := clauses ++ ["X can't be 0."]
      let costFromGy := ab.cost.exileSourceFromGraveyard ||
        ab.cost.items.any (fun | .putOnLibrary _ zs .self _ => zs.zones.contains .graveyard | _ => false)
      if ab.activeZones == #[.graveyard] && !costFromGy && !rawBody.contains "graveyard" then
        clauses := clauses ++ ["Activate only from your graveyard."]
      else if ab.activeZones == #[.hand] && !ab.isCycling && !ab.cost.discardSource && !ab.cost.exileSourceFromHand && ab.tag? != some .forecast && !ab.cost.items.contains .revealSelf then
        clauses := clauses ++ ["Activate only from your hand."]
      else if ab.activeZones == #[.exile] && !isYourTurnExile then
        clauses := clauses ++ ["Activate only if this card is exiled."]
      else if ab.activeZones == #[.command] && !rawBody.contains "command zone" then
        clauses := clauses ++ ["Activate only from the command zone."]
      return clauses
    let base := s!"{prefixTag}{ab.cost.toNotation}: {rawBody}"
    if clauses.isEmpty then base
    else s!"{base} {String.intercalate " " clauses}"


def renderStaticReplacementCore (h : PrintOracleHooks) (ctx : PrintCtx) (cond? : Option Condition)
    (spec : StaticReplacementSpec) (targets : TargetSpec := .none)
    (anaphor0 : Array Nat := #[]) : String :=
  match cond?, spec with
  | some c, .entersTappedAndAttacking sc =>
    let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
    s!"If {indefinite noun} {noun} would enter while {renderConditionClause ctx c}, instead it enters tapped and attacking."
  | some (.castPred (.escapePaid .this)), .entersWithCounters .self k v false =>
    let cnt := match printCountInt v with
      | some n => k.countersPhrase n
      | none => s!"{printVal ctx v} {k.oracleName} counters"
    s!"This creature escapes with {cnt} on it."
  | some (.castPred (.escapePaid .this)), .entersWithChosenCounter opts =>
    let parts := opts.toList.map fun (k, v) =>
      match printCountInt v with
      | some n => k.countersPhrase n
      | none => s!"{printVal ctx v} {k.oracleName} counters"
    s!"This creature escapes with your choice of {orJoin parts} on it."
  | some (.not (.castPred (.escapePaid .this))), .entersWithCounters .self k v false =>
    let cnt := match printCountInt v with
      | some n => k.countersPhrase n
      | none => s!"{printVal ctx v} {k.oracleName} counters"
    s!"This creature enters with {cnt} on it unless it escaped."
  | some (.castPred (.wasKicked .this)), .entersWithCounters .self k v false =>
    let cnt := match printCountInt v with
      | some n => k.countersPhrase n
      | none => s!"{printVal ctx v} {k.oracleName} counters"
    s!"If this creature was kicked, it enters with {cnt} on it."
  | some cond, .all xs =>
    let isEnterCombo := !xs.isEmpty && xs.all fun
      | .entersWithCounters .self _ _ false | .entersWithKeywords _ => true
      | _ => false
    if isEnterCombo then
      let ctrParts : List String := xs.toList.filterMap fun
        | .entersWithCounters .self k v false =>
          some (match printCountInt v with
            | some n => k.countersPhrase n
            | none => s!"{printVal ctx v} {k.oracleName} counters")
        | _ => none
      let kwParts : List String := xs.toList.filterMap fun
        | .entersWithKeywords kws =>
          if kws.isEmpty then none else some (KeywordAbility.joinedAnd kws)
        | _ => none
      let ctrClause := if ctrParts.isEmpty then "" else s!"{String.intercalate " and " ctrParts} on it"
      let kwClause := if kwParts.isEmpty then "" else s!"with {String.intercalate " and " kwParts}"
      let joined := match ctrClause.isEmpty, kwClause.isEmpty with
        | false, false => s!"{ctrClause} and {kwClause}"
        | false, true => ctrClause
        | true, false => (kwClause.drop 5).copy
        | true, true => ""
      match cond with
      | .castPred (.wasKicked .this) =>
        s!"If this creature was kicked, it enters with {joined}."
      | _ =>
        s!"If {renderConditionClause ctx cond}, {ctx.selfRef} enters with {joined}."
    else
      let flat := spec.flatten
      let body := String.intercalate " " (flat.toList.map fun s => h.printReplSpec ctx targets s anaphor0 true)
      match cond with
      | .castPred (.wasKicked .this) =>
        s!"As long as this spell was kicked, {lowerFirstAscii body}"
      | _ =>
        s!"As long as {renderConditionClause ctx cond}, {lowerFirstAscii body}"
  | some (.castPred (.webSlingingPaid .this)), .entersWithCounters .self k (.objectStat .manaValue .costPaidObjects) false =>
    s!"If this creature was cast using web-slinging, it enters with X {k.oracleName} counters on it, where X is the mana value of the returned creature."
  | some c@(.turnHistory _), .entersWithCounters .self k v false =>
    let body := h.printReplSpec ctx targets (.entersWithCounters .self k v false) anaphor0 true
    let bodyNoDot := if body.endsWith "." then (body.dropEnd 1).copy else body
    s!"{bodyNoDot} if {renderConditionClause ctx c}."
  | some .isYourTurn, .preventDamage .self none none false none none false false none false none false =>
    s!"Prevent all damage that would be dealt to {ctx.selfRef} during your turn."
  | _, _ =>
    let flat := spec.flatten
    let body :=
      if flat == #[.entersTapped .self none, .asEntersChoose .color] then
        "This land enters tapped. As it enters, choose a color."
      else if let #[.entersTapped .self none, .asEntersChoose (.colorExcept c)] := flat then
        s!"This land enters tapped. As it enters, choose a color other than {c.englishName}."
      else if let #[.preventDamageToPlayer w none false none (some k1) false none false false false false, .preventDamage (.matching sc) none none false (some k2) none false _ _ _ _ _] := flat then
        if k1 == k2 then
          let wS := if w == .you then "you" else toOracleStr w { ctx with capitalize := false }
          let scS := toOracleStr sc { ctx with plural := false, capitalize := false }
          s!"If a source would deal damage to {wS} or {indefinite scS} {scS}, prevent all but {k1} of that damage."
        else
          String.intercalate " " (flat.toList.map fun s => h.printReplSpec ctx targets s anaphor0 true)
      else if let #[.preventDamageToPlayer .you none false none none false none false false false true, .preventDamage (.matching sc) none none false none none false _ none true none _] := flat then
        let scS := toOracleStr sc { ctx with plural := true, capitalize := false }
        s!"Prevent all noncombat damage that would be dealt to you and {scS}."
      else if flat == #[.preventDamage .self none none true none none false false none false none false,
          .preventDamage (.matching { zones := .battlefield, pred := .anyObject }) none (some (.sameAs .this)) true none none false false none false none false,
          .preventDamageToPlayer .any none true (some (.sameAs .this)) none false none false false false false] then
        "Prevent all combat damage that would be dealt to and dealt by this creature."
      else
        String.intercalate " " (flat.toList.map fun s => h.printReplSpec ctx targets s anaphor0 true)
    let (isSolved, restCond?) := peelSolvedCond cond?
    let rendered :=
      match restCond? with
      | none => body
      | some .isYourTurn => s!"During your turn, {lowerFirstAscii body}"
      | some c => s!"As long as {renderConditionClause ctx c}, {lowerFirstAscii body}"
    if isSolved then s!"Solved — {rendered}" else rendered

@[noinline] private def renderContinuousRuleClause (ctx : PrintCtx) (isVerb : String)
    (foldedPlayerHexproof : Bool) (foldedPlayerProtQual? : Option ProtectionQuality)
    (r : RuleModification) : List String × List String :=
  match r with
  | .all #[.combat (.cantAttack .self), .combat (.cantBlock .self none)] =>
    (["can't attack or block"], [])
  | .all #[.combat (.cantAttack .self), .combat (.cantBlock .self none), .game (.cantActivateAbilitiesOf .self false .any)] =>
    (["can't attack or block and its activated abilities can't be activated"], [])
  | .game (.cantActivateAbilitiesOf .self false .any) =>
    (["its activated abilities can't be activated"], [])
  | .combat (.cantAttack .self) => (["can't attack"], [])
  | .combat (.cantAttackAlone .self) => (["can't attack alone"], [])
  | .combat (.canOnlyAttackAlone .self) => (["can only attack alone"], [])
  | .combat (.assignsNoCombatDamage .self) => (["assigns no combat damage"], [])
  | .combat (.cantBlockAlone .self) => (["can't block alone"], [])
  | .combat (.cantBlock .self none) => (["can't block"], [])
  | .combat (.cantAttackPlayer (.sameAs .this) df pp? incl) =>
    let dfS := match df with
      | .you => "you"
      | _ => toOracleStr df { ctx with capitalize := false }
    let tgtS := match incl, pp? with
      | true, some pp => s!"{dfS} or {toOracleStr pp { ctx with plural := true, capitalize := false }}"
      | true, none => dfS
      | false, some pp => toOracleStr pp { ctx with plural := true, capitalize := false }
      | false, none => dfS
    ([s!"can't attack {tgtS}"], [])
  | .combat (.cantBlockMatching (.sameAs .this) ap) =>
    ([s!"can't block {toOracleStr ap { ctx with plural := true, capitalize := false }}"], [])
  | .combat (.maxBlockers .self n) =>
    let w := if n == 1 then "one creature" else s!"{englishNumber n} creatures"
    ([s!"can't be blocked by more than {w}"], [])
  | .game (.doesntUntapDuringUntapStep .self none) =>
    (["doesn't untap during its controller's untap step"], [])
  | .game (.cantBecomeUntapped .self) => (["can't become untapped"], [])
  | .game (.cantBecomeSuspected .self) => (["can't become suspected"], [])
  | .game (.cantBeBeamedUp .self) => (["can't be beamed up"], [])
  | .combat (.goaded .self) => ([s!"{isVerb} goaded"], [])
  | .combat (.mustBeBlockedIfAble .self) => (["must be blocked if able"], [])
  | .combat (.mustBeBlockedByMatching .self bp) =>
    let bpS := toOracleStr bp { ctx with plural := false, capitalize := false }
    ([s!"must be blocked by {indefinite bpS} {bpS} if able"], [])
  | .combat (.cantBeBlockedUnlessAttackingOwner .self) =>
    (["can't be blocked unless it's attacking its owner or a permanent its owner controls"], [])
  | .game (.cantBecomeTappedExceptAttacking _) =>
    (["can't become tapped unless they're being declared as attackers"], [])
  | .combat (.mustBlockIfAble .self) => (["blocks each combat if able"], [])
  | .combat (.mustAttackOrBlockIfAble .self) => (["attacks or blocks each combat if able"], [])
  | .combat (.attacksEachCombatIfAble .self none none none none false) => (["attacks each combat if able"], [])
  | .combat (.canBlockAnyNumber .self) => (["can block any number of creatures"], [])
  | .player (.cantSacrifice .any (.sameAs .this) false) => (["can't be sacrificed"], [])
  | .player (.hexproof { relation := .you, pred := .any } none) =>
    if !foldedPlayerHexproof then ([], [renderRuleMod ctx none (.player (.hexproof .you none))])
    else ([], [])
  | .player (.protectionFrom { relation := .you, pred := .any } q) =>
    if foldedPlayerProtQual? != some q then ([], [renderRuleMod ctx none (.player (.protectionFrom .you q))])
    else ([], [])
  | .player pr => ([], [renderRuleMod ctx none (.player pr)])
  | _ => ([renderRuleMod ctx none r], [])

@[noinline] private def renderContinuousModItem (h : PrintOracleHooks) (ctx : PrintCtx)
    (isPl : Bool) (getVerb haveVerb isVerb loseVerb : String)
    (foldedPlayerHexproof : Bool) (foldedPlayerProtQual? : Option ProtectionQuality)
    (m : ContinuousModification) : List String × List String :=
  match m with
  | .modifyPT p t => ([renderDynamicModifyPT ctx getVerb p t], [])
  | .doublePower => (["have power doubled"], [])
  | .doublePT => (["have power and toughness doubled"], [])
  | .triplePT => (["have power and toughness tripled"], [])
  | .switchPT => (["have power and toughness switched"], [])
  | .setBasePT (some (.const p)) (some (.const t)) =>
    ([s!"{haveVerb} base power and toughness {p}/{t}"], [])
  | .setBasePT (some p) (some t) =>
    ([s!"{haveVerb} base power and toughness {toOracleStr p { ctx with capitalize := false }}/{toOracleStr t { ctx with capitalize := false }}"], [])
  | .setBasePT (some p) none =>
    ([s!"{haveVerb} base power {toOracleStr p { ctx with capitalize := false }}"], [])
  | .setBasePT none (some t) =>
    ([s!"{haveVerb} base toughness {toOracleStr t { ctx with capitalize := false }}"], [])
  | .setBasePT none none => ([], [])
  | .grantKeywords ks keepAura =>
    if ks.isEmpty then ([], [])
    else if keepAura then ([s!"{haveVerb} {renderKeywordsAndWards ks}"], ["This effect doesn't remove this Aura."])
    else ([s!"{haveVerb} {renderKeywordsAndWards ks}"], [])
  | .loseKeywords ks =>
    if ks.isEmpty then ([], []) else ([s!"{loseVerb} {KeywordAbility.joinedAnd ks}"], [])
  | .grantActivated abs =>
    let xs := abs.toList.map fun ab =>
      let q := printActivatedAbilityCore h ctx ab
      let qDot := if q.endsWith "." then q else q ++ "."
      s!"{haveVerb} \"{qDot.replace "\"" "'"}\""
    (xs, [])
  | .grantTriggered trs =>
    let xs := trs.toList.map fun tr =>
      let q := printTriggeredAbilityCore h tr
      let qDot := if q.endsWith "." then q else q ++ "."
      s!"{haveVerb} \"{qDot.replace "\"" "'"}\""
    (xs, [])
  | .grantStatic sas =>
    let xs := sas.toList.map fun sa =>
      match sa with
      | .ruleModifying none (.combat (.cantBeBlocked .self)) => "can't be blocked"
      | .ruleModifying none (.combat (.maxAttackersPerPermanent .self n)) =>
        let word := if n == 1 then "one creature" else s!"{englishNumber n} creatures"
        s!"{haveVerb} \"No more than {word} can attack this planeswalker each combat.\""
      | other =>
        let q := h.printStaticAbility ctx other
        let qDot := if q.endsWith "." then q else q ++ "."
        s!"{haveVerb} \"{qDot.replace "\"" "'"}\""
    (xs, [])
  | .copyActivatedFrom src includeTriggered loyaltyOnly excludeMana spendAnyColor =>
    let kindS :=
      if loyaltyOnly then "all loyalty abilities"
      else if includeTriggered then "all activated and triggered abilities"
      else "all activated abilities"
    let exclS := if excludeMana then " except mana abilities" else ""
    let extra :=
      if spendAnyColor then
        ["You may spend mana as though it were mana of any color to activate those abilities."]
      else []
    match src.pred with
    | .all #[.isCard, .hasSubtype (.literal sub)] =>
      ([s!"{haveVerb} {kindS} of all {sub} cards in your graveyard{exclS}"], extra)
    | .isKind .lastChosenBySource =>
      ([s!"{haveVerb} {kindS} of the last chosen card{exclS}"], extra)
    | .isKind .exiledWithSource =>
      ([s!"{haveVerb} {kindS} of the exiled card{exclS}"], extra)
    | _ =>
      ([s!"{haveVerb} {kindS} of {toOracleStr src { ctx with plural := true, capitalize := false }}{exclS}"], extra)
  | .copyActivatedFromExpr src onceEachTurn =>
    let srcS := toOracleStr src { ctx with plural := true, capitalize := false }
    let extra := if onceEachTurn then ["You may activate each of those abilities only once each turn."] else []
    ([s!"{haveVerb} each activated ability of {srcS}"], extra)
  | .gainOtherAbilitiesOf src =>
    ([s!"{haveVerb} {toOracleStr src { ctx with plural := false, capitalize := false }}'s other abilities"], [])
  | .setName name => ([s!"{isVerb} named {name}"], [])
  | .setChosenCardName => ([s!"{haveVerb} the last chosen name"], [])
  | .loseAllAbilities => ([s!"{loseVerb} all abilities"], [])
  | .gainControl p => ([s!"is controlled by {ToOracle.toOracle { ctx with capitalize := false } p}"], [])
  | .exchangeControl _ => (["exchanges control"], [])
  | .becomeCopyOf _ _ => (["is a copy"], [])
  | .copyLinkedCreatureStatsAndTypes keepSubs =>
    let extra :=
      match keepSubs.toList with
      | [sub] => [s!"It's still {indefinite sub.englishName} {sub.englishName}."]
      | _ => []
    ([s!"{haveVerb} the power, toughness, and creature types of the last creature card exiled with it"], extra)
  | .setEnchantRestriction sl =>
    ([s!"gains \"{lowerFirstAscii (renderEnchant ctx sl)}\""], [])
  | .shareKeywordsFrom src kws =>
    let srcS := toOracleStr src { ctx with plural := false, capitalize := false }
    match kws.toList with
    | [] => ([], [])
    | [k] => ([s!"{haveVerb} {k.oracleName} as long as {srcS} has {k.oracleName}"], [])
    | k :: rest =>
      let restS := andJoin (rest.map KeywordTag.oracleName)
      ([s!"{haveVerb} {k.oracleName} as long as {srcS} has {k.oracleName}"], [s!"The same is true for {restS}."])
  | .copyChosenCraftCard =>
    ([s!"{isVerb} a copy of the chosen card"], [])
  | .replaceSubtypeText ft tt =>
    let fromS := match ft with
      | .literal s => s.englishName
      | .chosenOnSource => "the chosen creature type"
      | .fromStep _ => "one creature type"
      | .anyFromStep _ => "a creature type chosen this way"
    let toS := match tt with
      | .literal s => s.englishName
      | .chosenOnSource => "the chosen creature type"
      | .fromStep _ => "the chosen creature type"
      | .anyFromStep _ => "a creature type chosen this way"
    ([s!"replaces all instances of {fromS} with {toS}"], [])
  | .addAllCreatureTypes => ([s!"{isVerb} all creature types"], [])
  | .addChosenCreatureType =>
    ([s!"{isVerb} the chosen type in addition to its other types"], [])
  | .setChosenCreatureType =>
    ([s!"{isVerb} the chosen creature type"], [])
  | .setCreatureTypeFromStep _ =>
    ([s!"{isVerb} the chosen creature type"], [])
  | .setBasicLandTypeFromStep _ =>
    ([s!"{isVerb} the chosen basic land type"], [])
  | .grantEmbalmEqualManaCost =>
    ([s!"{haveVerb} embalm. The embalm cost is equal to its mana cost"], [])
  | .grantScavengeEqualManaCost =>
    ([s!"{haveVerb} scavenge. The scavenge cost is equal to its mana cost"], [])
  | .grantEncoreEqualManaValue =>
    ([s!"{haveVerb} encore \{X}, where X is its mana value"], [])
  | .grantEncoreEqualManaCost =>
    ([s!"{haveVerb} encore. Its encore cost is equal to its mana cost"], [])
  | .grantEscapeEqualManaCost extraCost =>
    ([s!"{haveVerb} escape. The escape cost is equal to its mana cost plus {extraCost.toNotation}"], [])
  | .setChosenBasicLandType =>
    ([s!"{isVerb} the chosen type"], [])
  | .loseAllLandTypes =>
    ([s!"{loseVerb} all land types"], [])
  | .addAllBasicLandTypes =>
    ([s!"{isVerb} every basic land type in addition to their other types"], [])
  | .addAllLandTypes =>
    ([s!"{isVerb} every land type in addition to their other types"], [])
  | .modifyTypes tm =>
    if tm.removeAllCreatureTypes && tm.supertypes.isEmpty && tm.subtypes.isEmpty && tm.types.isEmpty then
      ([s!"{loseVerb} all creature types"], [])
    else if tm.supertypes.isEmpty && tm.subtypes.isEmpty && tm.types.isEmpty && !tm.removeTypes.isEmpty then
      let remStr := String.intercalate " or " (tm.removeTypes.toList.map CardType.oracleWord)
      let verb := if isPl then "aren't" else "isn't"
      ([s!"{verb} {indefinite remStr} {remStr}"], [])
    else
      let supStr := String.intercalate " " (tm.supertypes.toList.map Supertype.oracleWord)
      let subStr := String.intercalate " " (tm.subtypes.toList.map CardSubtype.englishName)
      let typStr := String.intercalate " " (tm.types.toList.map CardType.oracleWord)
      let desc := String.intercalate " " ([supStr, subStr, typStr].filter (!·.isEmpty))
      let inAdd := match tm.mode with
        | .add | .addDedup => " in addition to its other types"
        | .set | .setAndKeepNoncreatureSubtypes => ""
        | .setKeepCorrelatedNoncreature => " and loses all other card types and creature types"
      ([s!"{isVerb} {indefinite desc} {desc}{inAdd}"], [])
  | .modifyColors cm =>
    let desc :=
      if cm.useChosenColorOnSource then "the chosen color"
      else
        let names := Color.all.filter cm.colors.contains |>.map Color.englishName
        if names.isEmpty then "colorless"
        else if names.length == 5 then "all colors"
        else String.intercalate " and " names
    let inAdd :=
      if cm.mode == .add || cm.mode == .addDedup then
        if isPl then " in addition to their other colors" else " in addition to its other colors"
      else ""
    ([s!"{isVerb} {desc}{inAdd}"], [])
  | .applyRule r =>
    renderContinuousRuleClause ctx isVerb foldedPlayerHexproof foldedPlayerProtQual? r
  | .all _ => ([], [])

@[noinline] private def wrapContinuousCondition (ctx : PrintCtx) (sc : ObjectFilter)
    (cond? : Option Condition) (body : String) : String :=
  let (isSolved, restCond?) := peelSolvedCond cond?
  let rendered :=
    match restCond? with
    | none => body
    | some .isYourTurn =>
      let lowBody := match body.toList with
        | [] => ""
        | ch :: cs => String.ofList (ch.toLower :: cs)
      s!"During your turn, {lowBody}"
    | some (.all #[.isYourTurn, .duringStep .end]) =>
      let lowBody := match body.toList with
        | [] => ""
        | ch :: cs => String.ofList (ch.toLower :: cs)
      s!"During your end step, {lowBody}"
    | some c =>
      -- Trailing "as long as ..." for threshold / other-subtype / Jace / hexproof-until-combat / power+flying
      let trailing :=
        sc == StaticAbility.scopeSelf &&
        match c with
        | .cmp .ge (.playerMetric .graveyardSize .you) (.const _) => true
        | .exists (.inZones .battlefield (.all #[.otherThan .this, .hasSubtype (.literal _), .controlledBy .you])) => true
        | .exists (.inZones .battlefield (.all #[.hasType .planeswalker, .hasSubtype (.literal _), .controlledBy .you])) => true
        | .forAll .this (.not (.history (.dealtDamageThisTurn true none false))) => true
        | .not (.exists (.filter .this (.history (.dealtDamageThisTurn false none false)))) => true
        | _ => false
      if trailing then
        let bodyNoDot := if body.endsWith "." then (body.dropEnd 1).copy else body
        s!"{bodyNoDot} as long as {renderConditionClause ctx c}."
      else
        match c with
        | .not inner =>
          if body.contains "isn't a creature" then
            let bodyNoDot := if body.endsWith "." then (body.dropEnd 1).copy else body
            s!"{bodyNoDot} unless {renderConditionClause ctx inner}."
          else
            let lowBody := match body.toList with
              | [] => ""
              | ch :: cs => String.ofList (ch.toLower :: cs)
            s!"As long as {renderConditionClause ctx c}, {lowBody}"
        | _ =>
          let lowBody := match body.toList with
            | [] => ""
            | ch :: cs => String.ofList (ch.toLower :: cs)
          s!"As long as {renderConditionClause ctx c}, {lowBody}"
  if isSolved then s!"Solved — {rendered}" else rendered

def renderContinuousRegularCore (h : PrintOracleHooks) (ctx : PrintCtx) (cond? : Option Condition)
    (sc : ObjectFilter) (mod : ContinuousModification) : String :=
  -- CR 702.138d: `"[This permanent] escapes with [ability]"` (`If this permanent escaped, it has [ability].`)
  if cond? == some (.castPred (.escapePaid .this)) && sc == StaticAbility.scopeSelf then
    match mod with
    | .grantKeywords ks false =>
      if !ks.isEmpty then
        s!"{capitalizeAscii ctx.selfRef} escapes with {renderKeywordsAndWards ks}."
      else s!"{capitalizeAscii ctx.selfRef} escapes with no abilities."
    | .grantActivated #[ab] =>
      let q := printActivatedAbilityCore h ctx ab
      let qDot := if q.endsWith "." then q else q ++ "."
      s!"{capitalizeAscii ctx.selfRef} escapes with \"{qDot.replace "\"" "'"}\"."
    | .grantTriggered #[tr] =>
      let q := printTriggeredAbilityCore h tr
      let qDot := if q.endsWith "." then q else q ++ "."
      s!"{capitalizeAscii ctx.selfRef} escapes with \"{qDot.replace "\"" "'"}\"."
    | .grantStatic #[sa] =>
      let q := h.printStaticAbility ctx sa
      let qDot := if q.endsWith "." then q else q ++ "."
      s!"{capitalizeAscii ctx.selfRef} escapes with \"{qDot.replace "\"" "'"}\"."
    | _ =>
      let flat := mod.flatten
      let parts := flat.toList.foldl (fun acc m =>
        let (c, _) := renderContinuousModItem h ctx false "gets" "has" "is" "loses" false none m
        acc ++ c) []
      s!"As long as this creature escaped, {ctx.selfRef} {String.intercalate " and " parts}."
  else
  let flat := mod.flatten
  if cond?.isNone && flat == #[.addAllCreatureTypes] &&
      sc.zones.zones.contains .battlefield && sc.zones.zones.contains .stack &&
      sc.zones.zones.contains .graveyard then
    "Creatures you control are every creature type. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."
  else if cond?.isNone && flat == #[.addChosenCreatureType] &&
      sc.zones.zones.contains .battlefield && sc.zones.zones.contains .stack &&
      sc.zones.zones.contains .graveyard then
    match sc.pred with
    | .any #[.all #[.hasSubtype (.literal s), .controlledBy _], .all #[.isToken false, .hasType .creature, .controlledBy _]]
    | .any #[.all #[.hasSubtype (.literal s), .controlledBy _], .all #[.hasType .creature, .isToken false, .controlledBy _]] =>
      s!"{s.pluralName} you control and nontoken creatures you control are the chosen type in addition to their other creature types. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."
    | _ =>
      "Creatures you control are the chosen type in addition to their other types. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."
  else if cond?.isNone && flat == #[.setChosenCreatureType] &&
      sc.zones.zones.contains .battlefield && sc.zones.zones.contains .stack &&
      sc.zones.zones.contains .graveyard then
    "Creatures you control are the chosen type. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."
  else if cond?.isNone && sc.zones.zones.contains .battlefield && sc.zones.zones.contains .graveyard &&
      !sc.zones.zones.contains .stack && sc.pred == .all #[.hasType .land, .controlledBy .you] &&
      (match flat.toList with
       | [.modifyTypes tm] =>
         tm.mode == .add && tm.types.isEmpty && tm.supertypes.isEmpty && tm.subtypes.size == 1 &&
           tm.removeTypes.isEmpty && !tm.removeAllCreatureTypes
       | _ => false) then
    let subStr := match flat.toList with
      | [.modifyTypes tm] => match tm.subtypes[0]? with | some s => pluralizeName s.englishName | none => ""
      | _ => ""
    s!"Lands you control and land cards you own that aren't on the battlefield are {subStr} in addition to their other types."
  else if cond?.isNone && sc.zones == ZoneSetSpec.allZones &&
      sc.pred == .all #[.not (.hasType .land), .controlledBy .you] &&
      (match flat.toList with
       | [.modifyTypes tm] =>
         tm.mode == .add && tm.types.size == 1 && tm.subtypes.isEmpty && tm.supertypes.isEmpty &&
           tm.removeTypes.isEmpty && !tm.removeAllCreatureTypes
       | _ => false) then
    let typeStr := match flat.toList with
      | [.modifyTypes tm] => match tm.types[0]? with | some t => pluralizeName t.oracleWord | none => ""
      | _ => ""
    s!"Nonland permanents you control are {typeStr} in addition to their other types. The same is true for permanent spells you control and nonland permanent cards you own that aren't on the battlefield."
  else if cond?.isNone && sc.zones.zones.contains .battlefield && sc.zones.zones.contains .stack &&
      sc.zones.zones.contains .graveyard &&
      (match flat.toList with
       | [.modifyTypes tm] =>
         tm.mode == .add && tm.types.isEmpty && tm.supertypes.isEmpty && tm.subtypes.size == 1 &&
           tm.removeTypes.isEmpty && !tm.removeAllCreatureTypes
       | _ => false) then
    let subStr := match flat.toList with
      | [.modifyTypes tm] => match tm.subtypes[0]? with | some s => pluralizeName s.englishName | none => ""
      | _ => ""
    let otherPfx := match sc.pred with
      | .all ps => if ps.any (· == ObjectPred.otherThan .this) then "Other creatures" else "Creatures"
      | _ => "Creatures"
    s!"{otherPfx} you control are {subStr} in addition to their other types. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."
  else
  let kwOnlyMod := !flat.isEmpty && flat.all fun | .grantKeywords _ _ => true | _ => false
  let (subj0, isPl) :=
    if kwOnlyMod then
      match sc.zones.zones.toList, sc.pred with
      | [.battlefield], .all #[.otherThan .this, .hasType .creature, .any ps, .controlledBy .you] =>
        let subs := ps.toList.filterMap fun | .hasSubtype (.literal s) => some s | _ => none
        if subs.length == ps.size && !subs.isEmpty then
          (s!"other {joinedSubtypes subs.toArray CardSubtype.pluralName} you control", true)
        else renderScopeSubject ctx sc
      | _, _ => renderScopeSubject ctx sc
    else renderScopeSubject ctx sc
  -- Special cases that combine player rule + matching permanent keyword cleanly in one sentence
  let foldedPlayerHexproof :=
    flat.any (fun
      | .applyRule (.player (.hexproof { relation := .you, pred := .any } none)) => true
      | _ => false) &&
    flat.any (fun
      | .grantKeywords ks _ => ks.any (fun | .hexproof none => true | _ => false)
      | _ => false)
  let foldedPlayerProtQual? : Option ProtectionQuality :=
    flat.findSome? fun
      | .applyRule (.player (.protectionFrom { relation := .you, pred := .any } q)) =>
        if flat.any (fun
            | .grantKeywords ks _ => ks.any (fun | .protection q' => q' == q | _ => false)
            | _ => false) then
          some q
        else none
      | _ => none
  let (subj, isPl) :=
    if foldedPlayerHexproof || foldedPlayerProtQual?.isSome then (s!"you and {subj0}", true)
    else (subj0, isPl)
  let getVerb := if isPl then "get" else "gets"
  let haveVerb := if isPl then "have" else "has"
  let isVerb := if isPl then "are" else "is"
  let loseVerb := if isPl then "lose" else "loses"
  let (clauses, extraSentences) : List String × List String :=
    flat.foldl (fun (out, extra) m =>
      let (o1, e1) :=
        renderContinuousModItem h ctx isPl getVerb haveVerb isVerb loseVerb
          foldedPlayerHexproof foldedPlayerProtQual? m
      (out ++ o1, extra ++ e1)) ([], [])
  -- Canonical Oracle smoothing for paired clauses:
  let mainBody :=
    if clauses.isEmpty then ""
    -- Puppet Crafting: Construct creature + base P/T 5/5 in addition to its other types
    else if sc == StaticAbility.scopeEnchantedPermanent &&
        (match flat.toList with
         | [.modifyTypes tm, .setBasePT (some (.const p)) (some (.const t))] =>
           tm.subtypes == #[.construct] && p == 5 && t == 5
         | _ => false) then
      "Enchanted permanent is a Construct creature with base power and toughness 5/5 in addition to its other types."
    -- Spark Rupture: lose all abilities + set types + dynamic base P/T from counter count on candidate
    else if let [.loseAllAbilities, .modifyTypes tm, .setBasePT (some (.counterCount (some k) .candidate)) (some (.counterCount (some k') .candidate))] := flat.toList then
      if tm.mode == .set && k == k' && !tm.types.isEmpty then
        let typStr := String.intercalate " " (tm.types.toList.map CardType.oracleWord)
        let singSubj :=
          if isPl then s!"each {toOracleStr sc.pred { ctx with plural := false, capitalize := false }}"
          else subj
        s!"{capitalizeAscii singSubj} loses all abilities and is {indefinite typStr} {typStr} with power and toughness each equal to the number of {k.oracleName} counters on it."
      else
        let joined := s!"{String.intercalate ", " clauses.dropLast}, and {clauses.getLastD ""}"
        if joined.endsWith "\"" || joined.endsWith "." then s!"{capitalizeAscii subj} {joined}" else s!"{capitalizeAscii subj} {joined}."
    -- Darksteel Mutation: set types keeping correlated noncreature + base P/T + lose all abilities + grant keywords
    else if let [.modifyTypes tm, .setBasePT (some (.const p)) (some (.const t)), .loseAllAbilities, .grantKeywords ks false] := flat.toList then
      if tm.mode == .setKeepCorrelatedNoncreature && !ks.isEmpty then
        let supStr := String.intercalate " " (tm.supertypes.toList.map Supertype.oracleWord)
        let subStr := String.intercalate " " (tm.subtypes.toList.map CardSubtype.englishName)
        let typStr := String.intercalate " " (tm.types.toList.map CardType.oracleWord)
        let desc := String.intercalate " " ([supStr, subStr, typStr].filter (!·.isEmpty))
        let loseSubj := if isPl then "they lose" else "it loses"
        s!"{capitalizeAscii subj} {isVerb} {indefinite desc} {desc} with base power and toughness {p}/{t} and {haveVerb} {renderKeywordsAndWards ks}, and {loseSubj} all other abilities, card types, and creature types."
      else
        let joined := s!"{String.intercalate ", " clauses.dropLast}, and {clauses.getLastD ""}"
        if joined.endsWith "\"" || joined.endsWith "." then s!"{capitalizeAscii subj} {joined}" else s!"{capitalizeAscii subj} {joined}."
    else
      match clauses with
      -- "has flying and \"Whenever...\"" (Medic's Kitesail / Reaver Cleaver)
      | [c0, c1, c2] =>
        if c1.startsWith "has " && c2.startsWith "has \"" then
          s!"{capitalizeAscii subj} {c0} and {c1} and {(c2.drop 4).copy}"
        -- "gets +2/+2, has first strike and vigilance, and is a legendary Soldier in addition to its other types."
        else if c2.startsWith "is a " then
          s!"{capitalizeAscii subj} {c0}, {c1}, and {c2}."
        else
          let joined := s!"{c0}, {c1}, and {c2}"
          if joined.endsWith "\"" || joined.endsWith "." then s!"{capitalizeAscii subj} {joined}"
          else s!"{capitalizeAscii subj} {joined}."
      | [] => ""
      | [a] =>
        if a.endsWith "\"" || a.endsWith "." then s!"{capitalizeAscii subj} {a}"
        else s!"{capitalizeAscii subj} {a}."
      | [a, b] =>
        let joined := s!"{a} and {b}"
        if joined.endsWith "\"" || joined.endsWith "." then s!"{capitalizeAscii subj} {joined}"
        else s!"{capitalizeAscii subj} {joined}."
      | a :: b :: c :: d :: rest =>
        let xs := a :: b :: c :: d :: rest
        let joined := s!"{String.intercalate ", " xs.dropLast}, and {xs.getLast (List.cons_ne_nil _ _)}"
        if joined.endsWith "\"" || joined.endsWith "." then s!"{capitalizeAscii subj} {joined}"
        else s!"{capitalizeAscii subj} {joined}."
  let body :=
    String.intercalate " " ((if mainBody.isEmpty then [] else [mainBody]) ++ extraSentences)
  wrapContinuousCondition ctx sc cond? body

@[noinline] def renderPrefixedSelfGrant? (h : PrintOracleHooks) (ctx : PrintCtx)
    (prefixStr : String) (mod : ContinuousModification) : Option String :=
  let flat := mod.flatten
  let allGrants := !flat.isEmpty && flat.all fun
    | .grantKeywords _ false | .grantActivated _ | .grantTriggered _ | .grantStatic _ => true
    | _ => false
  if !allGrants then none
  else
    let inlineManaSpent? : Option String :=
      match flat with
      | #[.grantActivated #[ab], .grantTriggered #[tr]] =>
        let actS := printActivatedAbilityCore h ctx ab
        let trS := printTriggeredAbilityCore h tr
        if trS.startsWith "When that mana is spent " then
          some s!"{prefixStr} — {actS} {trS}"
        else
          match tr.pattern with
          | .castSpell { relation := .you, pred := .any } _ none (some .fromSource)
              false none none none none false none false false false =>
            let tail? : Option String :=
              if trS.startsWith "When you cast " then
                some (trS.drop "When you cast ".length).copy
              else if trS.startsWith "Whenever you cast " then
                some (trS.drop "Whenever you cast ".length).copy
              else none
            match tail? with
            | some tail =>
              let marker := ", if mana produced by this permanent was spent to cast it"
              match tail.splitOn marker with
              | [spS, after] =>
                some s!"{prefixStr} — {actS} When that mana is spent to cast {spS}{after}"
              | _ => none
            | none => none
          | _ => none
      | _ => none
    match inlineManaSpent? with
    | some s => some s
    | none =>
      let pairedKwGrant? : Option String :=
        match flat with
        | #[.grantStatic #[sa1@(.continuous none _ (.grantKeywords _ false)),
                           sa2@(.continuous none _ (.grantKeywords _ false))]] =>
          let s1 := h.printStaticAbility ctx sa1
          let s2 := h.printStaticAbility ctx sa2
          let s1NoDot := if s1.endsWith "." then (s1.dropEnd 1).copy else s1
          let s2Low := lowerFirstAscii s2
          some s!"{prefixStr} — {s1NoDot} and {s2Low}"
        | _ => none
      match pairedKwGrant? with
      | some s => some s
      | none =>
        let abLines : List String := Id.run do
          let mut out : List String := []
          for m in flat do
            match m with
            | .grantKeywords ks false =>
              if !ks.isEmpty then out := out ++ (KeywordAbility.renderOracleLines ks)
            | .grantActivated abs =>
              for ab in abs do out := out ++ [printActivatedAbilityCore h ctx ab]
            | .grantTriggered trs =>
              for tr in trs do out := out ++ [printTriggeredAbilityCore h tr]
            | .grantStatic sas =>
              for sa in sas do out := out ++ [h.printStaticAbility ctx sa]
            | _ => pure ()
          return out
        match abLines with
        | [single] => some s!"{prefixStr} — {single}"
        | _ => none

def renderContinuousCore (h : PrintOracleHooks) (ctx : PrintCtx) (cond? : Option Condition)
    (sc : ObjectFilter) (mod : ContinuousModification) : String :=
  -- CR 722.2: Station striation (`N+ | [P/T] <abilities>`)
  match cond? with
  | some (.cmp .ge (.counterCount (some .charge) .this) (.const n)) =>
    if sc == StaticAbility.scopeSelf && n > 0 && StaticAbility.isStationStriationMod mod then
      let flat := mod.flatten
      let ptPart? : Option String :=
        flat.findSome? fun
          | .setBasePT (some (.const p)) (some (.const t)) => some s!"[{p}/{t}]"
          | _ => none
      let abLines : List String := Id.run do
        let mut out : List String := []
        for m in flat do
          match m with
          | .modifyTypes _ | .setBasePT _ _ => pure ()
          | .grantKeywords ks _ =>
            if !ks.isEmpty then
              out := out ++ (KeywordAbility.renderOracleLines ks)
          | .grantActivated abs =>
            for ab in abs do out := out ++ [printActivatedAbilityCore h ctx ab]
          | .grantTriggered trs =>
            for tr in trs do out := out ++ [printTriggeredAbilityCore h tr]
          | .grantStatic sas =>
            for sa in sas do out := out ++ [h.printStaticAbility ctx sa]
          | _ => pure ()
        return out
      let pfx := match ptPart? with
        | some pt => s!"{n.toNat}+ | {pt}"
        | none => s!"{n.toNat}+ |"
      match abLines with
      | [] => pfx
      | first :: rest =>
        let head := s!"{pfx} {first}"
        String.intercalate "\n" (head :: rest)
    else renderContinuousRegularCore h ctx cond? sc mod
  | some (.all #[.exists .this, .forAll .this (.hasDesignation (.classLevel n))]) =>
    if sc == StaticAbility.scopeSelf then
      let flat := mod.flatten
      let abLines : List String := Id.run do
        let mut out : List String := []
        for m in flat do
          match m with
          | .grantKeywords ks _ =>
            if !ks.isEmpty then out := out ++ (KeywordAbility.renderOracleLines ks)
          | .grantActivated abs =>
            for ab in abs do out := out ++ [printActivatedAbilityCore h ctx ab]
          | .grantTriggered trs =>
            for tr in trs do out := out ++ [printTriggeredAbilityCore h tr]
          | .grantStatic sas =>
            for sa in sas do out := out ++ [h.printStaticAbility ctx sa]
          | _ => pure ()
        return out
      match abLines with
      | [single] => s!"Level {n} — {single}"
      | first :: rest => String.intercalate "\n" (s!"Level {n} — {first}" :: rest.map (s!"Level {n} — " ++ ·))
      | [] => renderContinuousRegularCore h ctx cond? sc mod
    else renderContinuousRegularCore h ctx cond? sc mod
  | some (.all #[.cmp .ge (.counterCount (some .level) .this) (.const lo),
                 .cmp .le (.counterCount (some .level) .this) (.const hi)]) =>
    if sc == StaticAbility.scopeSelf then
      let flat := mod.flatten
      let ptLine? : Option String :=
        flat.findSome? fun
          | .setBasePT (some (.const p)) (some (.const t)) => some s!"{p}/{t}"
          | _ => none
      let abLines : List String := Id.run do
        let mut out : List String := []
        for m in flat do
          match m with
          | .setBasePT _ _ => pure ()
          | .grantKeywords ks _ =>
            if !ks.isEmpty then out := out ++ (KeywordAbility.renderOracleLines ks)
          | .grantActivated abs =>
            for ab in abs do out := out ++ [printActivatedAbilityCore h ctx ab]
          | .grantTriggered trs =>
            for tr in trs do out := out ++ [printTriggeredAbilityCore h tr]
          | .grantStatic sas =>
            for sa in sas do out := out ++ [h.printStaticAbility ctx sa]
          | _ => pure ()
        return out
      let hdr := s!"LEVEL {lo.toNat}-{hi.toNat}"
      let ptLines := match ptLine? with | some pt => [pt] | none => []
      String.intercalate "\n" (hdr :: ptLines ++ abLines)
    else renderContinuousRegularCore h ctx cond? sc mod
  | some (.cmp .ge (.counterCount (some .level) .this) (.const lo)) =>
    if sc == StaticAbility.scopeSelf && lo > 0 then
      let flat := mod.flatten
      let ptLine? : Option String :=
        flat.findSome? fun
          | .setBasePT (some (.const p)) (some (.const t)) => some s!"{p}/{t}"
          | _ => none
      let abLines : List String := Id.run do
        let mut out : List String := []
        for m in flat do
          match m with
          | .setBasePT _ _ => pure ()
          | .grantKeywords ks _ =>
            if !ks.isEmpty then out := out ++ (KeywordAbility.renderOracleLines ks)
          | .grantActivated abs =>
            for ab in abs do out := out ++ [printActivatedAbilityCore h ctx ab]
          | .grantTriggered trs =>
            for tr in trs do out := out ++ [printTriggeredAbilityCore h tr]
          | .grantStatic sas =>
            for sa in sas do out := out ++ [h.printStaticAbility ctx sa]
          | _ => pure ()
        return out
      let hdr := s!"LEVEL {lo.toNat}+"
      let ptLines := match ptLine? with | some pt => [pt] | none => []
      String.intercalate "\n" (hdr :: ptLines ++ abLines)
    else renderContinuousRegularCore h ctx cond? sc mod
  | some (.all #[.exists .this, .forAll .this (.hasDesignation .harnessed)]) =>
    if StaticAbility.isScopeSelf sc then
      (renderPrefixedSelfGrant? h ctx "∞" mod).getD (renderContinuousRegularCore h ctx cond? sc mod)
    else renderContinuousRegularCore h ctx cond? sc mod
  | some (.cmp .ge (.playerMetric .speed .you) (.const 4)) =>
    if sc == StaticAbility.scopeSelf then
      (renderPrefixedSelfGrant? h ctx "Max speed" mod).getD (renderContinuousRegularCore h ctx cond? sc mod)
    else renderContinuousRegularCore h ctx cond? sc mod
  | _ => renderContinuousRegularCore h ctx cond? sc mod

def renderPlaytestStaticCore (h : PrintOracleHooks) (ctx : PrintCtx) (ps : PlaytestStaticSpec) : String :=
  match ps with
  | .secretMission objs rew =>
    let objLines := objs.toList.map fun c => s!"• {capitalizeAscii (toOracleStr c { ctx with capitalize := false })}."
    let rewS := h.printEffect { ctx with capitalize := false } rew
    let rewDot := if rewS.endsWith "." then rewS else s!"{rewS}."
    s!"Secret Mission — {String.intercalate " " objLines} Reward: {capitalizeAscii rewDot}"
  | .questChecklist objs rew =>
    let objLines := objs.toList.map fun p => s!"□ {capitalizeAscii (p.renderClause { ctx with capitalize := false })}."
    let rewS := h.printEffect { ctx with capitalize := false } rew
    let rewDot := if rewS.endsWith "." then rewS else s!"{rewS}."
    s!"Quest checklist — {String.intercalate " " objLines} Completion: {capitalizeAscii rewDot}"
  | .legacyOptions costs abs =>
    let items := (costs.toList.zip abs.toList).map fun (c, ga) =>
      let abS := match ga with
        | .keyword kw => KeywordAbility.toOracleStr { capitalize := false } kw
        | other => (printGrantedAbilityQuoteCore? h other).getD ""
      s!"[{c}] {abS}"
    s!"Legacy options: {String.intercalate "; " items}."
  | .grantAdventureInHand pred advName mc tys eff =>
    let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
    let tyS := String.intercalate " " (tys.toList.map CardType.oracleWord)
    let effS := h.printEffect { ctx with capitalize := true } eff
    let effDot := if effS.endsWith "." then effS else s!"{effS}."
    s!"Each {pS} card in your hand has Adventure \"{advName} {mc} ({tyS}) — {effDot}\""

def printStaticAbilityCore (h : PrintOracleHooks) (ctx : PrintCtx) (ab : StaticAbility) : String :=
  match ab with
  | .characteristicDefining cda => renderCda ctx cda
  | .continuous cond? sc mod => renderContinuousCore h ctx cond? sc mod
  | .ruleModifying cond? rule => renderRuleMod ctx cond? rule
  | .costModifier cond? tgt mod => renderCostMod ctx cond? tgt mod
  | .replacement cond? spec => renderStaticReplacementCore h ctx cond? spec
  | .enchantRestriction slot => renderEnchant ctx slot
  | .playtest ps => renderPlaytestStaticCore h ctx ps

end PrintOracle
end Mtg.Engine
