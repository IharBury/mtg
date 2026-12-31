import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.CardDef
import Mtg.Engine.Card.Keywords
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.FrameSplit
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.KeywordGrammar
import Mtg.Engine.Card.Parser.AbilityGrammar

/-!
# Stage-3 Deterministic Paragraph Classifier & Full Compositional Card Parser

Classifies and parses every rules paragraph of a card face or sub-face using
Stages 1–5 exclusively (zero prototype tables, zero legacy fallback matchers):
1. CR 100.2a `DeckLimit` (`"A deck can have any number of / up to N cards named ..."`).
2. CR 715.2b Saga chapter headers (`I, II — ...`).
3. CR 606 loyalty & CR 602 / 605.1a activated abilities (unquoted top-level `:`,
   plus Equip-with-cost-reduction).
4. CR 603 triggered abilities (`When` / `Whenever` / `At` after optional mechanic/ability word).
5. CR 702 keywords (`parseKeywordLine`, including `Equip` and `Cycling` directly on
   `CardDef.keywords`).
6. CR 113.3a spell abilities on Instants / Sorceries / `SubFace`s (`additionalCosts`,
   spell-modifying `StaticAbility`s, and one-shot `Effect` bodies).
7. CR 113.3d static abilities (`Enchant`, CDAs, continuous, rule-modifying, cost-modifying,
   replacement).
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### Paragraph Grouping & Modal Bullet Reassembly -/

/-- True when `line` starts with a CR 722.2 Station striation prefix `<N>+ |` (e.g. `8+ | [3/4] Flying`). -/
def isStationStriationHeader (line : String) : Bool :=
  let s := line.trimAscii.copy
  let digits := (s.takeWhile Char.isDigit).copy
  !digits.isEmpty && ((s.drop digits.length).copy.startsWith "+ |")

/-- True when `line` starts with a CR 702.87 Leveler striation header (`LEVEL 6-11`, `LEVEL 12+`). -/
def isLevelStriationHeader (line : String) : Bool :=
  let s := line.trimAscii.copy
  if let some rest := pDropPrefixCI? s "level " then
    let r := rest.trimAscii.copy
    let digits := (r.takeWhile Char.isDigit).copy
    let after := (r.drop digits.length).copy
    !digits.isEmpty && (after.startsWith "+" || after.startsWith "-" || after.startsWith "−" || after.startsWith "–")
  else false

/-- True when `line` starts with a `Comet, Stellar Pup` die-roll result row (`1 or 2 — ...`, `3 — ...`, `4 or 5 — ...`, `6 — ...`). -/
private def isDieRollTableRow (line : String) : Bool :=
  let s := line.trimAscii.copy
  (s.front?.map Char.isDigit |>.getD false) && (s.contains '—' || s.contains " - ")

/-- Reassemble raw rules lines into logical paragraphs by attaching `• ...` modal
bullet lines to their preceding modal header line, attaching trailing lines inside
a CR 722.2 Station striation (`8+ | [3/4] Flying\nWhenever ...`) or CR 702.87 Leveler
striation (`LEVEL 6-11\n6/6\nLifelink`) or MB2 multi-line blocks (`Catch of the Day`,
`Secret Mission`, `Quest checklist`, `Legacy options`, `Planeswalkerificate`, `Comet`),
and skipping blank/pure-reminder lines. -/
def groupRulesParagraphs (lines : List String) : Array String := Id.run do
  let mut out : Array String := #[]
  for raw in lines do
    let pre := (preprocessOracleLine raw).trimAscii.copy
    if pre.isEmpty then continue
    if hout : 0 < out.size then
      let prev := out[out.size - 1]
      let prevLow := pLower prev
      let preLow := pLower pre
      if pre.startsWith "•" then
        let isModalHeader :=
          prevLow.contains "choose one" || prevLow.contains "choose two" ||
          prevLow.contains "choose three" || prevLow.contains "choose up to" ||
          prevLow.contains "choose both" || prevLow.contains "choose any number" ||
          prevLow.contains "choose x" || prev.endsWith "—"
        if isModalHeader then
          out := out.set (out.size - 1) (prev ++ " " ++ pre) (by omega)
        else if prevLow == "tiered" then
          out := out.push pre
        else if prev.startsWith "•" || prevLow.contains "the chosen base power and toughness" then
          out := out.set (out.size - 1) (prev ++ "\n" ++ pre) (by omega)
        else
          let stripped := (pre.drop 1).trimAscii.copy
          if !stripped.isEmpty then
            out := out.push stripped
      else if prev.startsWith "•" && preLow.startsWith "reward — " then
        out := out.set (out.size - 1) (prev ++ "\n" ++ pre) (by omega)
      else if pre.startsWith "□" && prevLow.contains "objectives" then
        out := out.set (out.size - 1) (prev ++ "\n" ++ pre) (by omega)
      else if pre.contains '→' && (prevLow.contains "choose one for each of the following" || (prev.contains '→' && prevLow.contains "point")) then
        out := out.set (out.size - 1) (prev ++ "\n" ++ pre) (by omega)
      else if prevLow.contains "gains the following abilities —" &&
          (pre.startsWith "+" || pre.startsWith "-" || pre.startsWith "−") && pre.contains ':' then
        out := out.set (out.size - 1) (prev ++ "\n" ++ pre) (by omega)
      else if isDieRollTableRow pre && (prevLow.contains "roll a six-sided die" || prevLow.contains "roll a d6") then
        out := out.set (out.size - 1) (prev ++ "\n" ++ pre) (by omega)
      else if prev.startsWith "+ " && pre.startsWith "+ " then
        out := out.set (out.size - 1) (prev ++ "\n" ++ pre) (by omega)
      else if pre.startsWith "{P}" && (prevLow.contains "worth of modes" || prev.contains "\n{P}") then
        out := out.set (out.size - 1) (prev ++ "\n" ++ pre) (by omega)
      else if isStationStriationHeader prev && !isStationStriationHeader pre then
        out := out.set (out.size - 1) (prev ++ "\n" ++ pre) (by omega)
      else if isLevelStriationHeader prev && !isLevelStriationHeader pre then
        out := out.set (out.size - 1) (prev ++ "\n" ++ pre) (by omega)
      else
        out := out.push pre
    else
      out := out.push pre
  return out

/-! ### CR 100.2a Deck-Limit Line Parser -/

/-- Parse `"A deck can have any number of cards named <X>."` or
`"A deck can have up to <N> cards named <X>."` (CR 100.2a). -/
def parseDeckLimitLine? (line : String) : Option DeckLimit :=
  let low := pLower (pClean line)
  if low.startsWith "a deck can have any number of cards named " then
    some .unlimited
  else if let some rest := pDropPrefixCI? low "a deck can have up to " then
    match (pSplitFirstCI? rest " cards named ").orElse (fun _ => pSplitFirstCI? rest " card named ") with
    | some (nStr, _) => (parseNatWord? nStr).map .maxCopies
    | none => none
  else none

/-! ### CR 305.6 Intrinsic Basic-Land Mana Line Detection -/

private def isRedundantBasicLandManaLine (c : CardDef) (line : String) : Bool :=
  if !c.isLand then false
  else
    let l := pLower (pClean line)
    c.basicLandMana.any fun col =>
      l == s!"\{t}: add \{{pLower col.letter}}"

/-! ### Spell Effect Merging -/

private def appendSpellEffect (c : CardDef) (eff : Effect) : CardDef :=
  let sa : SpellAbility :=
    match c.spellAbility with
    | none => { effect := eff }
    | some cur =>
      if cur.effect.body == .noop && cur.effect.targets.isEmpty then
        { cur with effect := eff }
      else
        let mergedTargets : TargetSpec := {
          slots := cur.effect.targets.slots ++ eff.targets.slots
          crossSlotConstraints := cur.effect.targets.crossSlotConstraints ++ eff.targets.crossSlotConstraints
        }
        { cur with effect := { targets := mergedTargets, body := flattenInstrSeq #[cur.effect.body, eff.body] } }
  { c with spellAbility := some sa }

private def appendAdditionalCost (c : CardDef) (ac : AdditionalCostSpec) : CardDef :=
  let sa : SpellAbility :=
    match c.spellAbility with
    | none => { effect := { body := .noop }, additionalCosts := #[ac] }
    | some cur => { cur with additionalCosts := cur.additionalCosts.push ac }
  { c with spellAbility := some sa }

private def linkedObjectsFold : AstFold Bool := {
  expr := {
    shortCircuit := id
    onObjectExpr := fun o acc => acc || match o with | .linkedObjects .this => true | _ => false
  }
}

private def chosenObjectRefFold : AstFold Bool := {
  expr := {
    shortCircuit := id
    onObjectRef := fun r acc => acc || r == .chosenObject
  }
}

private def markChooseObjectsLinkedTransform : AstTransform := {
  onInstrPost := fun
    | .player (.chooseObjects w o cnt _ rand gc?) => .player (.chooseObjects w o cnt true rand gc?)
    | other => other
}

private def instrMentionsLinkedObjects (i : Instruction) : Bool :=
  linkedObjectsFold.foldInstruction false i

private def markAssimilateLinkedTransform : AstTransform := {
  onInstrPost := fun
    | .permanent (.assimilate o ch _) => .permanent (.assimilate o ch true)
    | other => other
}

private def markAssimilateLinked (i : Instruction) : Instruction :=
  markAssimilateLinkedTransform.mapInstruction i

/-! ### Stage-3 Rules Paragraph Classifier -/

@[noinline] private def classifyRulesParaEarly? (c : CardDef) (pre body bLow : String)
    (lbl? : Option MechanicLabel) : Option (Except String CardDef) := Id.run do
  -- 1. Redundant basic land mana reminder (`({T}: Add {W}.)` already dropped, handle unparenthesized too)
  if isRedundantBasicLandManaLine c pre then
    return some (.ok c)

  -- 1b. Default Aura `Enchant creature` (CR 303.4a — represented by empty `enchantRestriction`)
  if bLow == "enchant creature" then
    return some (.ok c)

  -- 2. CR 100.2a `DeckLimit`
  if let some dl := parseDeckLimitLine? pre then
    return some (.ok { c with deckLimitOverride := some dl })

  -- 3. Additional cost on spells (`"As an additional cost to cast this spell, ..."`)
  if bLow.startsWith "as an additional cost to cast " then
    let norm := replaceCardNameOutsideQuotes body c.name "this spell"
    if let some ac := parseAdditionalCostSpec norm then
      return some (.ok (appendAdditionalCost c ac))
    if let some (addSent, restSent) := pSplitFirstCI? norm ". this spell costs " then
      if let some ac := parseAdditionalCostSpec addSent then
        if let some sas := parseStaticAbilityComp ("This spell costs " ++ restSent) c.name then
          let c' := appendAdditionalCost c ac
          return some (.ok { c' with staticAbilities := c'.staticAbilities ++ sas })
    if let some (addSent, maxXRest) := pSplitFirstCI? norm ". x can't be greater than " then
      if let some ac := parseAdditionalCostSpec addSent then
        if let some sas := parseStaticAbilityComp ("X can't be greater than " ++ maxXRest) c.name then
          let c' := appendAdditionalCost c ac
          return some (.ok { c' with staticAbilities := c'.staticAbilities ++ sas })
    if let some (addSent, whenRest) := pSplitFirstCI? norm ". when you do, " then
      if let some ac := parseAdditionalCostSpec addSent then
        let copyTrigLine := "When you cast this spell, if this spell's additional cost was paid, " ++ whenRest
        let copyTrigLine := copyTrigLine.replace "for each creature sacrificed this way" "X times, where X is the number of those exiled cards"
        let copyTrigLine := copyTrigLine.replace "for each permanent sacrificed this way" "X times, where X is the number of those exiled cards"
        if let some trs := parseTriggeredAbilityComp copyTrigLine c.name then
          let c' := appendAdditionalCost c ac
          return some (.ok { c' with triggeredAbilities := c'.triggeredAbilities ++ trs })

  -- 4. CR 715.2b Saga chapter line (`"I — ..."`, `"I, II — ..."`)
  if (parseChapterHeader pre).isSome then
    return some <| match parseTriggeredAbilityComp pre c.name with
      | some trs => .ok { c with triggeredAbilities := c.triggeredAbilities ++ trs }
      | none => .error s!"unrecognized chapter on {c.name}: {pre}"

  -- 4a. CR 720.3a Case `To solve — <condition>` triggered ability
  if lbl? == some .toSolve then
    return some <| match parseTriggeredAbilityComp pre c.name with
      | some trs => .ok { c with triggeredAbilities := c.triggeredAbilities ++ trs }
      | none => .error s!"unrecognized Case solve condition on {c.name}: {pre}"

  -- 4b. CR 722.2 Station striation (`N+ | [P/T] <abilities>`), CR 702.87 Leveler striation (`LEVEL lo-hi`),
  -- and MB2 structured static blocks (`Secret Mission`, `Quest checklist`, `Legacy options`, `Catch of the Day`,
  -- `Vuzzle Spaceship` arrows, `Planeswalkerificate`).
  let preLow := pLower pre
  let isStructuredStaticBlock :=
    isStationStriationHeader pre || isLevelStriationHeader pre ||
    preLow.startsWith "secret mission — " || (pre.startsWith "•" && preLow.contains "reward — ") ||
    preLow.startsWith "quest checklist — " || (preLow.startsWith "whenever you complete one of the following objectives" && pre.contains '□') ||
    preLow.startsWith "legacy options: " ||
    preLow.startsWith "once on each of your odd-numbered" ||
    (pre.contains '→' && !pre.contains '"') ||
    (preLow.startsWith "enchanted creature is a planeswalker in addition to its other types" && pre.contains '\n')
  if isStructuredStaticBlock then
    return some <| match parseStaticAbilityComp pre c.name with
      | some sas => .ok { c with staticAbilities := c.staticAbilities ++ sas }
      | none => .error s!"unrecognized Oracle line on {c.name}: {pre}"

  -- 4c. CR 702.186a–b: ∞ (Infinity) static ability (`"∞ — [Ability]"`)
  -- and CR 702.178a–b: Max speed static ability (`"Max speed — [Ability]"`)
  if lbl? == some .infinity || lbl? == some .maxSpeed then
    return some <| match parseStaticAbilityComp pre c.name with
      | some sas => .ok { c with staticAbilities := c.staticAbilities ++ sas }
      | none => .error s!"unrecognized Oracle line on {c.name}: {pre}"

  -- 5. Equip-with-cost-reduction / turn-limit (`"Equip {3}. This ability costs ..."`, `"Equip—Sacrifice ... Activate only once each turn."`)
  if (bLow.startsWith "equip " || bLow.startsWith "equip—") && !hasTopLevelColon body && body.contains '.' then
    if let some ab := parseActivatedAbilityComp pre c.name then
      return some (.ok { c with activatedAbilities := c.activatedAbilities.push ab })

  -- 5a. Disguise / Flashback with trailing cost reduction (`Fugitive Codebreaker`, `Visions of Glory`)
  if (bLow.startsWith "disguise " || bLow.startsWith "flashback ") && !hasTopLevelColon body && body.contains '.' then
    if let some (disgPart, redPart) := pSplitFirstCI? body ". " then
      if let some kws := parseKeywordLine disgPart then
        if !kws.isEmpty then
          if let some sas := parseStaticAbilityComp redPart c.name then
            return some (.ok { c with keywords := c.keywords ++ kws, staticAbilities := c.staticAbilities ++ sas })

  -- 6. Keyword line (`parseKeywordLine` — includes plain `Equip`, `Equip <Subtype>`,
  -- `Equip worthy`, `Cycling`, `<Type>cycling`, `Ward`, `Kicker`, `Flashback`, `Gift`,
  -- `Morph`, `Impending`, `Crew`, `Sneak`, `Affinity`, `Protection`, `Toxic`, etc.)
  -- Note: must not have a top-level `:` (which denotes an activated ability).
  if !hasTopLevelColon pre && !pre.contains '"' && (pLower pre).startsWith "companion" then
    if let some kws := parseKeywordLine pre then
      if !kws.isEmpty then
        return some (.ok { c with keywords := c.keywords ++ kws })
  if !hasTopLevelColon body && !body.contains '"' then
    let kwBody :=
      if let some (pre, tail) := pSplitFirstCI? body "firebending x, where x is " then
        pre ++ "Firebending X, where X is " ++ replaceCardNameOutsideQuotes tail c.name "this creature"
      else if let some (pre, tail) := pSplitFirstCI? body "mobilize x, where x is " then
        pre ++ "Mobilize X, where X is " ++ replaceCardNameOutsideQuotes tail c.name "this creature"
      else if let some (pre, tail) := pSplitFirstCI? body "annihilator x, where x is " then
        pre ++ "Annihilator X, where X is " ++ replaceCardNameOutsideQuotes tail c.name "this creature"
      else if bLow.startsWith "ward—" || bLow.startsWith "ward - " || bLow.startsWith "ward " then
        replaceCardNameOutsideQuotes body c.name "this permanent"
      else body
    if let some kws := parseKeywordLine kwBody then
      if !kws.isEmpty then
        if lbl? == some .solved then
          let solvedCond : Condition := Condition.thisMatches (.hasDesignation .solved)
          let sa : StaticAbility := .continuous (some solvedCond) StaticAbility.scopeSelf (.grantKeywords kws)
          return some (.ok { c with staticAbilities := c.staticAbilities.push sa })
        else
          return some (.ok { c with keywords := c.keywords ++ kws })
  return none

@[noinline] private def classifyRulesParaStep (isSpell : Bool) (c : CardDef)
    (spellParas : Array String) (para : String) : Except String (CardDef × Array String) := Id.run do
  let pre := para.trimAscii.copy
  if pre.isEmpty then return .ok (c, spellParas)
  let (lbl?, body) :=
    if pre.startsWith "•" then (none, pre)
    else extractLeadingLabel pre
  let bLow := pLower body

  if let some res := classifyRulesParaEarly? c pre body bLow lbl? then
    return res.map (·, spellParas)

  -- 7. Top-level unquoted `:` -> Activated ability (loyalty, mana, or general),
  -- plus any linked trailing `"When that mana is spent ..."` triggered ability (`Path of Ancestry`).
  -- Replace card name first so names containing `:` (e.g. `Ultimate Magic: Meteor`) are not misclassified.
  let bodyForColon := replaceCardNameOutsideQuotes body c.name "this permanent"
  if hasTopLevelColon bodyForColon then
    let (actText, trailingTrig?) :=
      match pSplitFirstCI? pre " When that mana is spent " with
      | some (a, b) => (a, some ("When that mana is spent " ++ b))
      | none => (pre, none)
    match parseActivatedAbilityComp actText c.name c.isCreature with
    | some ab =>
      let mut c1 := { c with activatedAbilities := c.activatedAbilities.push ab }
      if let some trigLine := trailingTrig? then
        match parseTriggeredAbilityComp trigLine c1.name c1.isCreature with
        | some trs => c1 := { c1 with triggeredAbilities := c1.triggeredAbilities ++ trs }
        | none => return .error s!"unrecognized Oracle line on {c1.name}: {trigLine}"
      return .ok (c1, spellParas)
    | none => return .error s!"unrecognized Oracle line on {c.name}: {pre}"

  -- 8. Starts with `When` / `Whenever` / `At` (unless it's a delayed trigger on a spell
  -- like `"When you next cast ..."` / `"At the beginning of the next end step, ..."`)
  let isSpellDelayed :=
    isSpell && (bLow.startsWith "when you next " || bLow.startsWith "at the beginning of the next " ||
      bLow.startsWith "at the beginning of your next " ||
      (bLow.startsWith "at the beginning of each " && bLow.contains " this turn,") ||
      (bLow.startsWith "whenever " && bLow.contains " this turn,"))
  if !isSpellDelayed &&
      (bLow.startsWith "when " || bLow.startsWith "whenever " || bLow.startsWith "at ") then
    match parseTriggeredAbilityComp pre c.name c.isCreature with
    | some trs =>
      return .ok ({ c with triggeredAbilities := c.triggeredAbilities ++ trs }, spellParas)
    | none => return .error s!"unrecognized Oracle line on {c.name}: {pre}"

  -- 9. Spell-modifying static abilities on Instants/Sorceries (`"This spell costs..."`,
  -- `"This spell can't be countered"`, `"You may cast this spell as though it had flash..."`,
  -- `"You can't cast this spell unless..."`, `"If you control a commander, you may cast this spell without paying its mana cost"`,
  -- `"<This> can be your commander."`, `"If ~ would be put into a graveyard from anywhere, ..."`)
  if isSpell then
    let bNoDot := if bLow.endsWith "." then (bLow.dropEnd 1).copy else bLow
    if bNoDot == "if you have no cards in hand, this spell can't be countered and the damage can't be prevented" then
      let noHand : Condition := .cmp .eq (.playerMetric .handSize .you) (.const 0)
      let sa : StaticAbility := .ruleModifying (some noHand) (.play (.spellCantBeCountered none false))
      let prevLine := "If you have no cards in hand, damage that would be dealt by this spell can't be prevented."
      return .ok ({ c with staticAbilities := c.staticAbilities.push sa }, #[prevLine] ++ spellParas)
    if bNoDot == "if x is 5 or more, this spell can't be countered and the damage can't be prevented" then
      let xGe5 : Condition := .cmp .ge .chosenX (.const 5)
      let sa : StaticAbility := .ruleModifying (some xGe5) (.play (.spellCantBeCountered none false))
      let prevLine := "If X is 5 or more, damage that would be dealt by this spell can't be prevented."
      return .ok ({ c with staticAbilities := c.staticAbilities.push sa }, #[prevLine] ++ spellParas)
    let normSpellLow := pLower (replaceCardNameOutsideQuotes body c.name "this spell")
    let looksLikeSpellStatic :=
      bLow.startsWith "this spell costs " ||
      (bLow.startsWith "during " && bLow.contains "this spell costs ") ||
      bLow.startsWith "x can't be greater than " ||
      bLow.startsWith "this spell can't be countered" ||
      bLow.contains "this spell can't be countered" ||
      bLow.startsWith "this spell can't be copied" ||
      bLow.startsWith "you can't cast this spell" ||
      bLow.startsWith "cast this spell only " ||
      bLow.startsWith "you may cast this spell as though it had flash" ||
      normSpellLow.startsWith "this spell has flash " ||
      normSpellLow == "this spell is all colors." ||
      normSpellLow == "this spell is all colors" ||
      bLow == "this card is all colors." ||
      bLow == "this card is all colors" ||
      bLow == "this permanent is all colors." ||
      bLow == "this permanent is all colors" ||
      bLow == "this creature is all colors." ||
      bLow == "this creature is all colors" ||
      bLow.endsWith " can be your commander." ||
      bLow.endsWith " can be your commander" ||
      (bLow.contains "you may cast this spell without paying its mana cost") ||
      (bLow.contains " rather than pay this spell's mana cost") ||
      (bLow.contains "this card is in your graveyard, it has flashback ") ||
      (bLow.contains "this card in your graveyard has flashback ") ||
      (bLow.startsWith "if " && bLow.contains "would be put into a graveyard from anywhere")
    if looksLikeSpellStatic then
      if let some sas := parseStaticAbilityComp pre c.name then
        return .ok ({ c with staticAbilities := c.staticAbilities ++ sas }, spellParas)
    -- Otherwise accumulate as one-shot spell text!
    return .ok (c, spellParas.push body)

  -- 9b. Combined exert-as-it-attacks + `"When you do, ..."` paragraph (`Combat Celebrant`, `Anep, Vizier of Hazoret`, CR 701.43d / 607.2h)
  if !isSpell && (bLow.contains "you may exert it as it attacks. when you do, " ||
      bLow.contains "you may exert this creature as it attacks. when you do, " ||
      (bLow.startsWith "you may exert " && bLow.contains " as it attacks. when you do, ")) then
    if let some (exertSent, whenDoRest) := pSplitFirstCI? body ". when you do, " then
      match parseStaticAbilityComp exertSent c.name,
            parseTriggeredAbilityComp ("Whenever you exert this creature as it attacks, " ++ whenDoRest) c.name with
      | some sas, some trs =>
        return .ok ({ c with staticAbilities := c.staticAbilities ++ sas,
                             triggeredAbilities := c.triggeredAbilities ++ trs }, spellParas)
      | _, _ => pure ()

  -- 9c. Combined first-spell-assist static + `"When you cast that spell, ..."` trigger (`Yume, Chronicler of Valor`)
  if !isSpell && bLow.startsWith "the first spell you cast during each of your turns has assist. when you cast that spell, " then
    if let some (statSent, trigRest) := pSplitFirstCI? body ". when you cast that spell, " then
      match parseStaticAbilityComp statSent c.name,
            parseTriggeredAbilityComp ("Whenever you cast your first spell during each of your turns, " ++ trigRest) c.name with
      | some sas, some trs =>
        return .ok ({ c with staticAbilities := c.staticAbilities ++ sas,
                             triggeredAbilities := c.triggeredAbilities ++ trs }, spellParas)
      | _, _ => pure ()

  -- 9d. CR 702.138c–d Escape static/replacement abilities and linked `"When it enters this way, ..."`
  -- triggers (e.g. *Chainweb Aracnir*, *Pharika's Spawn*, *Polukranos, Unchained*, *Tizerus Charger*,
  -- and CR 702.138d `"[This permanent] escapes with [ability]"` / `"If this permanent escaped, it has [ability]"`).
  if !isSpell then
    let selfNoun := if c.isCreature then "this creature" else "this permanent"
    let normBody := replaceCardNameOutsideQuotes body c.name selfNoun
    let parseEscapeAbilityMod (rawAb : String) : Option StaticAbility := Id.run do
      let s0 := rawAb.trimAscii.copy
      let s1 := if s0.endsWith "." then (s0.dropEnd 1).copy.trimAscii.copy else s0
      let isQuoted := s1.startsWith "\"" && s1.endsWith "\"" && s1.length ≥ 2
      let inner :=
        if isQuoted then ((s1.drop 1).copy.dropEnd 1).copy.trimAscii.copy
        else s1
      if inner.isEmpty then return none
      let escCond : Condition := .castPred (.escapePaid .this)
      if !isQuoted && !hasTopLevelColon inner && !inner.contains '"' then
        if let some kws := parseKeywordList? inner then
          if !kws.isEmpty then
            return some (.continuous (some escCond) StaticAbility.scopeSelf (.grantKeywords kws))
      let innerForColon := replaceCardNameOutsideQuotes inner c.name selfNoun
      if hasTopLevelColon innerForColon then
        if let some ab := parseActivatedAbilityComp inner c.name c.isCreature then
          return some (.continuous (some escCond) StaticAbility.scopeSelf (.grantActivated #[ab]))
      let iLow := pLower inner
      if iLow.startsWith "when " || iLow.startsWith "whenever " || iLow.startsWith "at " then
        if let some trs := parseTriggeredAbilityComp inner c.name c.isCreature then
          return some (.continuous (some escCond) StaticAbility.scopeSelf (.grantTriggered trs))
      if !hasTopLevelColon inner && !inner.contains '"' then
        if let some kws := parseKeywordLine inner then
          if !kws.isEmpty then
            return some (.continuous (some escCond) StaticAbility.scopeSelf (.grantKeywords kws))
      if let some sas := parseStaticAbilityComp inner c.name then
        return some (.continuous (some escCond) StaticAbility.scopeSelf (.grantStatic sas))
      return none
    let parseEscapeStaticChunk (chunk : String) : Option (Array StaticAbility) := Id.run do
      if let some sas := parseStaticAbilityComp chunk c.name then
        return some sas
      let normChunk := replaceCardNameOutsideQuotes chunk c.name selfNoun
      -- Explicit CR 702.138c expanded phrasing: `"If [this permanent] escaped, it enters with ..."`
      if let some afterIf := pDropPrefixCI? normChunk "if " then
        if let some (subj, rest) := pSplitFirstCI? afterIf " escaped, it enters with " then
          if isSelfObjectPhrase subj then
            if let some sas := parseStaticAbilityComp (s!"{selfNoun} escapes with {rest}") c.name then
              return some sas
        -- Explicit CR 702.138d expanded phrasing: `"If [this permanent] escaped, it has [ability]."`
        if let some (subj, rest) := pSplitFirstCI? afterIf " escaped, it has " then
          if isSelfObjectPhrase subj then
            if let some sa := parseEscapeAbilityMod rest then
              return some #[sa]
      -- Combined CR 702.138c + 702.138d: `"[this permanent] escapes with [counters] on it and [with] [ability]"`
      if let some (head, afterEsc) := pSplitFirstCI? normChunk " escapes with " then
        if isSelfObjectPhrase head then
          if let some (ctrPart, abPart0) := pSplitFirstCI? afterEsc " on it and " then
            let abPart := (pDropPrefixCI? abPart0 "with ").getD abPart0
            match parseStaticAbilityComp (s!"{selfNoun} escapes with {ctrPart} on it.") c.name,
                  parseEscapeAbilityMod abPart with
            | some ctrSas, some abSa => return some (ctrSas.push abSa)
            | _, _ => pure ()
          -- Pure CR 702.138d: `"[this permanent] escapes with [ability]"`
          if let some abSa := parseEscapeAbilityMod afterEsc then
            return some #[abSa]
      return none
    let splitEntersThisWay? : Option (String × String) :=
      (pSplitFirstCI? normBody ". when it enters this way, ").orElse fun _ =>
        (pSplitFirstCI? normBody ". when this creature enters this way, ").orElse fun _ =>
          pSplitFirstCI? normBody ". when this permanent enters this way, "
    if let some (escChunk, trigRest) := splitEntersThisWay? then
      match parseEscapeStaticChunk escChunk,
            parseTriggeredAbilityComp ("When it enters this way, " ++ trigRest) c.name c.isCreature with
      | some sas, some trs =>
        return .ok ({ c with staticAbilities := c.staticAbilities ++ sas,
                             triggeredAbilities := c.triggeredAbilities ++ trs }, spellParas)
      | _, _ => pure ()
    if (pLower normBody).contains " escapes with " || (pLower normBody).contains " escaped, it " then
      if let some sas := parseEscapeStaticChunk body then
        return .ok ({ c with staticAbilities := c.staticAbilities ++ sas }, spellParas)

  -- 10. Permanent non-activated/non-triggered paragraph -> Static ability
  -- (Plane cards may also carry standalone one-shot `{CHAOS}` effects.)
  match parseStaticAbilityComp pre c.name with
  | some sas =>
    return .ok ({ c with staticAbilities := c.staticAbilities ++ sas }, spellParas)
  | none =>
    if c.hasType .plane then
      return .ok (c, spellParas.push body)
    return .error s!"unrecognized Oracle line on {c.name}: {pre}"

private def parseClassLevelAbility (n : Nat) (body : String) (cardName : String) :
    Option StaticAbility := Id.run do
  let pre := body.trimAscii.copy
  if pre.isEmpty then return none
  let cond := Condition.thisMatches (.hasDesignation (.classLevel n))
  let (_, inner) := extractLeadingLabel pre
  let iLow := pLower inner
  if !hasTopLevelColon inner && !inner.contains '"' then
    if let some kws := parseKeywordLine inner then
      if !kws.isEmpty then
        return some (.continuous (some cond) StaticAbility.scopeSelf (.grantKeywords kws))
  if hasTopLevelColon inner then
    if let some ab := parseActivatedAbilityComp pre cardName then
      return some (.continuous (some cond) StaticAbility.scopeSelf (.grantActivated #[ab]))
  if iLow.startsWith "when " || iLow.startsWith "whenever " || iLow.startsWith "at " then
    if let some trs := parseTriggeredAbilityComp pre cardName then
      return some (.continuous (some cond) StaticAbility.scopeSelf (.grantTriggered trs))
  if let some sas := parseStaticAbilityComp pre cardName then
    return some (.continuous (some cond) StaticAbility.scopeSelf (.grantStatic sas))
  return none

private def classLevelActivated? (c : CardDef) (prevLen : Nat) : Option Nat :=
  if h : prevLen < c.activatedAbilities.size then
    match c.activatedAbilities[c.activatedAbilities.size - 1]'(by omega) |>.effect.body with
    | .permanent (.setDesignation .this (.classLevel n) true) => some n
    | _ => none
  else none

/-- Parse all rules paragraphs of a `CardDef` face using the compositional Stage 2–5
pipeline. Every paragraph must parse cleanly; unrecognized lines return `.error`. -/
def parseRulesCompositional (base : CardDef) (rules : List String) : Except String CardDef := Id.run do
  let paras := groupRulesParagraphs rules
  let mut c := base
  let isSpell := c.isInstantOrSorcery
  let hasExplicitLevelLabels := paras.any fun p =>
    match (extractLeadingLabel p.trimAscii.copy).1 with
    | some (.classLevel _) => true
    | _ => false
  let mut curClassLevel : Option Nat := none

  -- Group consecutive pure one-shot spell paragraphs on Instants/Sorceries that share
  -- discourse anaphora (`"Exile target creature."` / `"Its controller..."`) when needed,
  -- while classifying keywords, additional costs, static cost/cast modifiers, and
  -- triggered/activated abilities individually.
  let mut spellParas : Array String := #[]
  let flushSpell (card : CardDef) (sp : Array String) : Except String CardDef :=
    if sp.isEmpty then .ok card
    else
      let joined := String.intercalate " " sp.toList
      match parseEffectComp joined card.name false isSpell with
      | some eff => .ok (appendSpellEffect card eff)
      | none => .error s!"unrecognized spell text on {card.name}: {joined}"

  for para in paras do
    let pre := para.trimAscii.copy
    if pre.startsWith "//Level_" && pre.endsWith "//" then
      let mid := ((pre.drop 8).copy.dropEnd 2).copy
      if let some n := mid.toNat? then
        if !hasExplicitLevelLabels then curClassLevel := some n
      continue
    let (lbl?, body) :=
    if pre.startsWith "•" then (none, pre)
    else extractLeadingLabel pre
    if let some (.classLevel n) := lbl? then
      match parseClassLevelAbility n body c.name with
      | some sa => c := { c with staticAbilities := c.staticAbilities.push sa }
      | none => return .error s!"unrecognized Oracle line on {c.name}: {pre}"
      continue
    let isLevelUpLine : Bool :=
      if hasTopLevelColon body then
        match splitTopLevelColon body with
        | some (_, rhs) =>
          let rLow := pLower (pClean rhs)
          (pDropPrefixCI? rLow "level ").isSome
        | none => false
      else false
    if !hasExplicitLevelLabels && !isLevelUpLine then
      if let some lvl := curClassLevel then
        match parseClassLevelAbility lvl pre c.name with
        | some sa =>
          c := { c with staticAbilities := c.staticAbilities.push sa }
          continue
        | none => return .error s!"unrecognized Oracle line on {c.name}: {pre}"
    let prevActLen := c.activatedAbilities.size
    match classifyRulesParaStep isSpell c spellParas para with
    | .ok (c', sp') =>
      c := c'; spellParas := sp'
      if !hasExplicitLevelLabels then
        if let some n := classLevelActivated? c prevActLen then
          curClassLevel := some n
    | .error err => return .error err

  match flushSpell c spellParas with
  | .error e => return .error e
  | .ok c' => c := c'
  -- CR 607 linked-abilities auto-linking:
  -- 1. If any ability on `c` queries `ObjectExpr.linkedObjects .this`, mark `PermanentOp.assimilate` with `linkToSource := true`.
  -- 2. If any ability on `c` queries `ObjectExpr.linkedExile .this` or `ManaSpec.anyColorAmongLinkedExile`,
  --    mark exile `MoveZone` instructions on `c` with `linkToSource := true` (e.g. `Chrome Mox` Imprint).
  let hasLinkedObjRef :=
    c.staticAbilities.any (fun sa => linkedObjectsFold.foldStaticAbility false sa) ||
    c.triggeredAbilities.any (fun tr => instrMentionsLinkedObjects tr.effect.body) ||
    c.activatedAbilities.any (fun ab => instrMentionsLinkedObjects ab.effect.body) ||
    (c.spellAbility.map (fun sa => instrMentionsLinkedObjects sa.effect.body) |>.getD false)
  if hasLinkedObjRef then
    c := { c with
      staticAbilities := c.staticAbilities.map markAssimilateLinkedTransform.mapStaticAbility
      triggeredAbilities := c.triggeredAbilities.map fun tr =>
        { tr with effect := { tr.effect with body := markAssimilateLinked tr.effect.body } }
      activatedAbilities := c.activatedAbilities.map fun ab =>
        { ab with effect := { ab.effect with body := markAssimilateLinked ab.effect.body } } }
  let hasChosenObjRef :=
    c.staticAbilities.any (fun sa => chosenObjectRefFold.foldStaticAbility false sa) ||
    c.triggeredAbilities.any (fun tr => chosenObjectRefFold.foldTriggerPattern false tr.pattern || chosenObjectRefFold.foldEffect false tr.effect) ||
    c.activatedAbilities.any (fun ab => chosenObjectRefFold.foldEffect false ab.effect) ||
    (c.spellAbility.map (fun sa => chosenObjectRefFold.foldEffect false sa.effect) |>.getD false)
  if hasChosenObjRef then
    c := { c with
      triggeredAbilities := c.triggeredAbilities.map fun tr =>
        { tr with effect := { tr.effect with body := markChooseObjectsLinkedTransform.mapInstruction tr.effect.body } }
      activatedAbilities := c.activatedAbilities.map fun ab =>
        { ab with effect := { ab.effect with body := markChooseObjectsLinkedTransform.mapInstruction ab.effect.body } } }
  let manaMentionsLinkedExile : ManaProductionSpec → Bool := fun mp =>
    match mp.spec with
    | .oneOf (.colorsAmong (.linkedExile .this)) _ => true
    | .colorAmong (.colorsAmong (.linkedExile .this)) _ => true
    | _ => false
  let effectMentionsLinkedExile (eff : Effect) : Bool :=
    ({ expr := {
        shortCircuit := id
        onObjectExpr := fun o acc => acc || match o with | .linkedExile .this => true | _ => false
        onObjectPred := fun p acc => acc || p == .isKind .exiledWithSource
      }
       onInstruction := fun instr acc => acc || match instr with
        | .player (.addMana _ mp) => manaMentionsLinkedExile mp
        | .player (.chooseLinkedObject .this _) => true
        | _ => false
    } : AstFold Bool).foldEffect false eff
  let rec staticHasLinkedExilePlayRule : Nat → StaticAbility → Bool
    | 0, _ => false
    | _ + 1, .ruleModifying _ (.play (.mayPlayFrom _ .exile _ _ true ..)) => true
    | fuel + 1, .continuous _ _ mod =>
      mod.flatten.any fun
        | .grantStatic sas => sas.any (staticHasLinkedExilePlayRule fuel)
        | _ => false
    | _ + 1, _ => false
  let staticMentionsLinkedExile (sa : StaticAbility) : Bool :=
    staticHasLinkedExilePlayRule 4 sa ||
      ({ expr := {
          shortCircuit := id
          onObjectExpr := fun o acc => acc || match o with | .linkedExile .this => true | _ => false
          onObjectPred := fun p acc => acc || p == .isKind .exiledWithSource
        }
         onInstruction := fun instr acc => acc || match instr with
          | .player (.addMana _ mp) => manaMentionsLinkedExile mp
          | _ => false
      } : AstFold Bool).foldStaticAbility false sa
  let condMentionsLinkedExile (c : Condition) : Bool :=
    ({ shortCircuit := id
       onObjectExpr := fun o acc => acc || match o with | .linkedExile .this => true | _ => false
       onObjectPred := fun p acc => acc || p == .isKind .exiledWithSource
    } : ExprFold Bool).foldCondition false c
  let patternMentionsLinkedExile (pat : TriggerPattern) : Bool :=
    ({ expr := {
        shortCircuit := id
        onObjectExpr := fun o acc => acc || match o with | .linkedExile .this => true | _ => false
        onObjectPred := fun p acc => acc || p == .isKind .exiledWithSource
      }
    } : AstFold Bool).foldTriggerPattern false pat
  let hasLinkedExileRef :=
    c.staticAbilities.any staticMentionsLinkedExile ||
    c.triggeredAbilities.any (fun tr => patternMentionsLinkedExile tr.pattern || effectMentionsLinkedExile tr.effect || (tr.interveningIf?.map condMentionsLinkedExile |>.getD false)) ||
    c.activatedAbilities.any (fun ab => effectMentionsLinkedExile ab.effect)
  if hasLinkedExileRef then
    let markExileLinkedTr : AstTransform := {
      onInstrPost := fun
        | .moveZone o .exile .exile mods => .moveZone o .exile .exile { mods with linkToSource := true }
        | .player (.inspectLibrary spec) =>
          match spec.action with
          | .moveAll .exile mods flt =>
            .player (.inspectLibrary { spec with action := .moveAll .exile { mods with linkToSource := true } flt })
          | .takeMatching pred cnt .exile mods reveal =>
            .player (.inspectLibrary { spec with action := .takeMatching pred cnt .exile { mods with linkToSource := true } reveal })
          | _ => .player (.inspectLibrary spec)
        | other => other
    }
    let markExileLinked : Instruction → Instruction := markExileLinkedTr.mapInstruction
    let fixLinkedReturn (tr : TriggeredAbility) : TriggeredAbility :=
      let body1 := markExileLinked tr.effect.body
      let body2 :=
        if tr.interveningIf?.map condMentionsLinkedExile |>.getD false then
          match body1 with
          | .bind v (.moveZone .this .graveyard .sacrifice sm)
              (.ifCond (.stepSucceeded v') (.moveZone (.stepObjects v'') (.battlefield u) .put rm) .noop) =>
            if v == v' && v == v'' then
              .bind v (.moveZone .this .graveyard .sacrifice sm)
                (.ifCond (.stepSucceeded v') (.moveZone (.linkedExile .this) (.battlefield u) .put rm) .noop)
            else body1
          | _ => body1
        else body1
      { tr with effect := { tr.effect with body := body2 } }
    c := { c with
      staticAbilities := c.staticAbilities.map markExileLinkedTr.mapStaticAbility
      triggeredAbilities := c.triggeredAbilities.map fixLinkedReturn
      activatedAbilities := c.activatedAbilities.map fun ab =>
        { ab with effect := { ab.effect with body := markExileLinked ab.effect.body } } }
  -- Cloud Key: when a card chooses a card type as it enters, `"of the chosen type"` refers
  -- to `.isKind .ofChosenCardType` rather than a chosen creature subtype.
  let choosesCardType := c.staticAbilities.any fun
    | .replacement _ (.asEntersChoose (.cardType _)) => true
    | _ => false
  if choosesCardType then
    let rebindChosenCardType : StaticAbility → StaticAbility :=
      ({ expr := {
          onObjectPred := fun
            | .hasSubtype .chosenOnSource => .isKind .ofChosenCardType
            | other => other
      } } : AstTransform).mapStaticAbility
    c := { c with staticAbilities := c.staticAbilities.map rebindChosenCardType }
  let isPlainCycling : KeywordAbility → Bool
    | .cycling none _ => true
    | _ => false
  if c.keywords.any isPlainCycling then
    c := { c with keywords := c.keywords.filter (!isPlainCycling ·) ++ c.keywords.filter isPlainCycling }
  return .ok c

/-! ### Stage 1 + Stage 3 Full Face, Sub-Face & Card Entry Points -/

/-- Parse a Stage-1 `SubFaceFrame` (`//ADV//` or `//PREP//`) into `SubFace`. -/
def parseSubFaceCompositional (sf : SubFaceFrame) : Except String SubFace := do
  let c ← parseRulesCompositional sf.base sf.rules
  pure {
    kind := sf.kind
    name := c.name
    manaCost := c.manaCost
    colorIndicator := c.colorIndicator
    supertypes := c.supertypes
    types := c.types
    subtypes := c.subtypes
    keywords := c.keywords
    spellAbility := c.spellAbility
    activatedAbilities := c.activatedAbilities
    triggeredAbilities := c.triggeredAbilities
    staticAbilities := c.staticAbilities
  }

/-- Parse a Stage-1 `FaceFrame` into a `CardDef`. -/
def parseFaceCompositional (ff : FaceFrame) : Except String CardDef := do
  let mut c ← parseRulesCompositional ff.base ff.rules
  for sf in ff.subFaces do
    let parsed ← parseSubFaceCompositional sf
    c := c.withSubFace parsed
  pure c

/-- Parse a complete printed Oracle card (including `//` back faces and `//ADV//` /
`//PREP//` sub-faces) exclusively through the Stage 1–5 compositional pipeline. -/
def parseOracleCardCompositional (text : String) : Except String CardDef := do
  let frame ← splitCardFrame text
  let front ← parseFaceCompositional frame.front
  let full ←
    match frame.back? with
    | none => pure front
    | some bf =>
      let back ← parseFaceCompositional bf
      pure { front with otherFace := some back, isModalDfc := frame.isModalDfc }
  .ok full

end Mtg.Engine.Parser
