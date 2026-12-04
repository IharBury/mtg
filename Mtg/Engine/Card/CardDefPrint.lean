import Mtg.Engine.Card.CardDef
import Mtg.Engine.Card.PrintOracle

/-!
# `CardDef` Oracle Formatting & Modelling Validation (`Mtg.Engine.CardPrint`)

Canonical full-card Oracle rendering (`renderFullOracle`, `summary`, `abilitiesText`,
`abilityOracleLines`, `renderSpellEffectLines`, `renderSpellAbilityLines`, `spellLines`,
`subFaceSummaryLines`) and `faceModellingError?` / `modellingError?`, decoupled from
`Mtg.Engine.Card.CardDef` into `-O0` `Mtg.Engine.CardPrint` so `Mtg.Engine.GameCore`
and Stage 1–5 parser modules do not wait on `PrintOracle`.
-/

namespace Mtg.Engine
namespace CardDef

/-- Modal header string matching `parseModes` for round-trip Oracle rendering. -/
abbrev modalHeader (ms : ModalSpec) : String :=
  ModalSpec.modalHeader { capitalize := true } ms

/-- Render a spell `Effect` as canonical capitalized, punctuated Oracle line(s). -/
def renderSpellEffectLines (e : Effect) : List String :=
  match e.modalSpec? with
  | some ms =>
    if !ms.chooseAtResolution then
      let modeStrs := ms.modes.toList.map fun (m : Effect) =>
        let s := m.toOracle { capitalize := true }
        if s.isEmpty || s.endsWith "." || s.endsWith "\"" then s else s!"{s}."
      [s!"{modalHeader ms} • {String.intercalate " • " modeStrs}"]
    else
      let s := e.toOracle { capitalize := true }
      if s.isEmpty then []
      else if s.endsWith "." || s.endsWith "\"" then [s]
      else [s!"{s}."]
  | none =>
    let s := e.toOracle { capitalize := true }
    if s.isEmpty then []
    else if s.endsWith "." || s.endsWith "\"" then [s]
    else [s!"{s}."]

/-- Render a `SpellAbility`'s rules lines (additional costs + effect or modal block). -/
def renderSpellAbilityLines (sa : SpellAbility) (isInstantOrSorcery : Bool := true) : List String :=
  let addLines := sa.additionalCosts.toList.map AdditionalCostSpec.toOracleLine
  let effLines :=
    if sa.effect.body == .noop && !isInstantOrSorcery then []
    else renderSpellEffectLines sa.effect
  addLines ++ effLines

/-- Spell effect, or `Choose one —` when the spell is modal. -/
def spellLines (c : CardDef) : List String :=
  match c.spellEffect with
  | some e => renderSpellEffectLines e
  | none => []

/-- Oracle line for a triggered ability; Saga chapter triggers render with
their printed Roman numeral chapter header so `renderFullOracle` round-trips
through `parseChapterHeader`. -/
def triggeredNotation (ab : TriggeredAbility) : String :=
  match ab.chapterNumbers? with
  | some ns =>
    let body := (TriggeredAbility.resolutionPhrase ab.effect).trimAscii.copy
    let body := if body.endsWith "." || body.endsWith "\"" then body else s!"{body}."
    s!"{formatChapterRoman ns} — {capitalizeAscii body}"
  | none => ab.toNotation

/-- Render a `SubFace`'s summary lines for demo `abilitiesText` (omitting `//ADV//` / `//PREP//`
markers and sub-face type line). -/
def subFaceSummaryLines (a : SubFace) : List String :=
  let header :=
    if a.manaCost.symbols.isEmpty then a.name else s!"{a.name} {a.manaCost}"
  let kwLines := KeywordAbility.renderOracleLines a.keywords
  let staticLines := a.staticAbilities.toList.map StaticAbility.toNotation
  let spellPart :=
    match a.spellAbility with
    | some sa => renderSpellAbilityLines sa true
    | none => []
  header :: (kwLines ++ staticLines ++ spellPart)

/-- Canonical rules-text ability lines for this face (basic-land reminders, deck
limit, additional costs, activated abilities, static abilities, triggered
abilities, station striations, and spell ability). Activated bare-cycling
abilities duplicated by `KeywordAbility.cycling none _` are deduplicated when
`dedupCycling` is true. -/
def abilityOracleLines (c : CardDef) (dedupCycling : Bool := false) : List String :=
  let hasCyclingKw := c.keywords.any fun | .cycling none _ => true | _ => false
  let acts :=
    if dedupCycling && hasCyclingKw then
      c.activatedAbilities.filter fun ab =>
        !(ab.isCycling && ab.effect.body == Instruction.drawFixed 1)
    else c.activatedAbilities
  let regularStatics := c.staticAbilities.filter (!·.isStationStriation)
  let stationStatics := c.staticAbilities.filter (·.isStationStriation)
  c.basicLandReminderLines ++
  c.deckLimitLines ++
  c.additionalCostLines ++
  acts.toList.map (ActivatedAbility.toOracle {}) ++
  regularStatics.toList.map StaticAbility.toNotation ++
  c.triggeredAbilities.toList.map triggeredNotation ++
  stationStatics.toList.map StaticAbility.toNotation ++
  c.spellLines

/-- Modeled ability lines for display and leftover checks. Keyword-only lines are
omitted; those print with `KeywordAbility`. -/
def leftoverOracleLines (c : CardDef) : List String :=
  let all := c.abilityOracleLines ++ c.subFaces.toList.flatMap subFaceSummaryLines
  all.filter fun line => !isKeywordRestatement c.keywords line

/-- Abilities to print in the demo, taken from the modeled fields. -/
def abilitiesText (c : CardDef) : String :=
  let all := c.abilityOracleLines ++ c.subFaces.toList.flatMap subFaceSummaryLines
  String.intercalate "; " all

/-- Keywords `k` plus modeled abilities. -/
def keywordsAndAbilitiesOf (c : CardDef) (k : Array KeywordAbility) : String :=
  String.intercalate " "
    ([KeywordAbility.renderSummary k, c.abilitiesText].filter (fun s => !s.isEmpty))

/-- Keywords and abilities shown next to a card in the demo. -/
def keywordsAndAbilities (c : CardDef) : String :=
  c.keywordsAndAbilitiesOf c.keywords

/-- Name, printed mana cost if any, type line, P/T, then keywords and abilities.
Cards with no mana cost (lands, and other objects whose cost cannot be paid)
omit the cost rather than printing `{0}` (CR 202.1b / 118.6). -/
def summary (c : CardDef) : String :=
  String.intercalate " "
    ([c.name, toString c.manaCost, c.typeLine, c.ptString, c.keywordsAndAbilities].filter
      (fun s => !s.isEmpty))

instance : ToString CardDef where
  toString := summary

private def renderModifierInt (n : Int) : String :=
  if n > 0 then s!"+{n}" else toString n

private def renderColorSetNames (cs : ColorSet) : String :=
  String.intercalate ", " (Color.all.filter cs.contains |>.map Color.englishName)

/-- Canonical full Oracle lines for a `SubFace` (`//ADV//` or `//PREP//` block). -/
def renderSubFaceOracleLines (a : SubFace) : List String :=
  let marker := match a.kind with | .adventure => "//ADV//" | .prepare => "//PREP//"
  let cost := if a.manaCost.symbols.isEmpty then [] else [toString a.manaCost]
  let color :=
    match a.colorIndicator with
    | some cs => [s!"Color indicator: {renderColorSetNames cs}"]
    | none => []
  let kwLines := KeywordAbility.renderOracleLines a.keywords
  let staticLines := a.staticAbilities.toList.map StaticAbility.toNotation
  let spellPart :=
    match a.spellAbility with
    | some sa => renderSpellAbilityLines sa true
    | none => []
  [marker, a.name] ++ cost ++ [formatTypeLine a.supertypes a.types a.subtypes] ++
    color ++ kwLines ++ staticLines ++ spellPart

/-- Canonical full Oracle text for one face of `c` (excluding `otherFace`),
reconstructed purely via `ToOracle`. -/
def renderFaceOracle (c : CardDef) : String :=
  let cost := if c.manaCost.symbols.isEmpty then [] else [toString c.manaCost]
  let pt := match formatPowerToughness c.power c.toughness c.isCreature with
    | some s => [s]
    | none => []
  let color :=
    match c.colorIndicator with
    | some cs => [s!"Color indicator: {renderColorSetNames cs}"]
    | none => []
  let token := if c.isToken then ["Token"] else []
  let isPlainCycling : KeywordAbility → Bool
    | .cycling none _ => true
    | _ => false
  let nonCyclingKws := c.keywords.filter (!isPlainCycling ·)
  let cyclingKws := c.keywords.filter isPlainCycling
  let kwLines := KeywordAbility.renderOracleLines nonCyclingKws
  let cyclingLines := KeywordAbility.renderOracleLines cyclingKws
  let abilityLines := c.abilityOracleLines (dedupCycling := true)
  let loyalty := match c.loyalty with | some n => [s!"Loyalty: {n}"] | none => []
  let defense := match c.defense with | some n => [s!"Defense: {n}"] | none => []
  let handMod := match c.handModifier with | some n => [s!"Hand: {renderModifierInt n}"] | none => []
  let lifeMod := match c.lifeModifier with | some n => [s!"Life: {renderModifierInt n}"] | none => []
  let subLines := c.subFaces.toList.flatMap renderSubFaceOracleLines
  String.intercalate "\n"
    ([c.name] ++ cost ++ [c.typeLine] ++ pt ++ color ++ token ++
      kwLines ++ abilityLines ++ cyclingLines ++ loyalty ++ defense ++ handMod ++ lifeMod ++ subLines)

/-- Canonical full Oracle text for `c` (including `//` back face and `//ADV//` /
`//PREP//` sub-faces), reconstructed purely from the AST via `ToOracle`. -/
partial def renderFullOracle (c : CardDef) : String :=
  let face := c.renderFaceOracle
  match c.otherFace with
  | none => face
  | some back => face ++ "\n//\n" ++ renderFullOracle back

instance : ToOracle CardDef where
  toOracle _ c := c.renderFullOracle

/-- Why this face is not fully parsed or its effects are not fully modelled.
Does not look at `otherFace`. -/
def faceModellingError? (c : CardDef) : Option String :=
  let spell : Option String :=
    c.spellLikeEffects.foldl (fun acc e =>
      match acc with
      | some err => some err
      | none =>
        if e.doesNothingAsSpell then
          some s!"{c.name} is not fully modelled: {e.toNotation}"
        else none) none
  let activated : Option String :=
    c.activatedAbilities.foldl (fun acc ab =>
      match acc with
      | some err => some err
      | none =>
        if ab.manaProduction?.isNone && ab.effect.doesNothingAsActivated then
          some s!"{c.name} activated ability is not fully modelled: {ab.effect.toNotation}"
        else none) none
  let triggered : Option String :=
    c.triggeredAbilities.foldl (fun acc ab =>
      match acc with
      | some err => some err
      | none =>
        if ab.activeZones.isEmpty then
          some s!"{c.name} triggered ability has empty activeZones: {ab.toNotation}"
        else
          match ab.modalSpec? with
          | some ms =>
            let minNeeded := match ms.minModes with | .const n => n.toNat | _ => 1
            if ms.modes.size < minNeeded then
              some s!"{c.name} modal triggered ability requires {minNeeded} modes but has {ms.modes.size}: {ab.toNotation}"
            else
              ms.modes.foldl (fun mAcc m =>
                match mAcc with
                | some err => some err
                | none =>
                  if m.doesNothingAsTrigger then
                    some s!"{c.name} modal triggered ability mode is not fully modelled: {m.toNotation}"
                  else none) none
          | none =>
            if ab.effect.doesNothingAsTrigger then
              some s!"{c.name} triggered ability is not fully modelled: {ab.toNotation}"
            else none) none
  spell <|> activated <|> triggered

/-- Why `c` or its back face is not fully parsed or fully modelled.
`none` when every rules line was recognized and every spell, mode,
sub-face, Saga chapter, activated ability, and triggered ability resolves. -/
def modellingError? (c : CardDef) : Option String :=
  c.faceModellingError? <|> (c.otherFace.bind faceModellingError?)

end CardDef
end Mtg.Engine
