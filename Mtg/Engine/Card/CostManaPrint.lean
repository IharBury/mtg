import Mtg.Engine.Card.ExprPrint
import Mtg.Engine.Card.Cost
import Mtg.Engine.Card.ManaSpec
import Mtg.Engine.Card.Keywords

/-!
# Layer-2 Cost, Mana & Keyword Oracle Printing (`Mtg.Engine.CardPrint`)

Canonical `ToOracle` / `ToString` / `toNotation` / Oracle-phrase formatting for
`LoyaltySymbol`, `CostItem`, `CostSpec`, `AdditionalCostSpec`, `SpellRiderSpec`,
`ManaSpendRestriction`, `ManaPoolPalette`, `ManaSpec`, `ManaProductionSpec`,
`QualityFilter`, `ProtectionQuality`, and `KeywordAbility`, kept in `-O0`
`Mtg.Engine.CardPrint` so `-O1` `Mtg.Engine.CardModel`, `Mtg.Engine.GameCore`,
and Stage 1–5 `Mtg.Engine.OracleParser` stay free of `ToOracle` dependencies.
-/

namespace Mtg.Engine

/-! ### `LoyaltySymbol`, `CostItem`, `CostSpec`, and `AdditionalCostSpec` -/

namespace LoyaltySymbol

/-- Rules notation: `[+N]`, `[-N]`, `[0]`, `[+X]`, or `[-X]`. -/
def toNotation : LoyaltySymbol → String
  | .plus n => s!"[+{n}]"
  | .minus n => s!"[-{n}]"
  | .zero => "[0]"
  | .plusX => "[+X]"
  | .minusX => "[-X]"


instance : ToString LoyaltySymbol := ⟨toNotation⟩
instance : ToOracle LoyaltySymbol := ⟨fun _ => toNotation⟩

end LoyaltySymbol

-- Canonical Oracle printing for `CostItem` / `CostSpec`.

private def renderCostPredNoun (pred : ObjectPred) (plural : Bool) (isCard : Bool)
    (ctx : PrintCtx := {}) : String :=
  let effPred : ObjectPred :=
    if !isCard then pred
    else
      match pred with
      | .anyObject => .isKind .card
      | .all ps => if ps.contains (.isKind .card) then pred else .all (ps.push (.isKind .card))
      | p => if p == .isKind .card then p else .all #[p, .isKind .card]
  match effPred with
  | .hasSubtype (.literal sub) => if plural then sub.pluralName else sub.englishName
  | .all #[.otherThan .this, .hasSubtype (.literal sub)]
  | .all #[.hasSubtype (.literal sub), .otherThan .this] =>
    if plural then s!"other {sub.pluralName}" else s!"another {sub.englishName}"
  | _ =>
    ToOracle.toOracle { ctx with capitalize := false, plural } effPred

private def renderCountedNoun (cnt : CostCountSpec) (pred : ObjectPred) (isCard : Bool)
    (ctx : PrintCtx := {}) : String :=
  match cnt with
  | .count (.const 1) =>
    let noun := renderCostPredNoun pred false isCard ctx
    if noun.startsWith "another " then noun
    else s!"{indefinite noun} {noun}"
  | .count (.const n) =>
    let k := n.toNat
    let noun := renderCostPredNoun pred (k != 1) isCard ctx
    if k == 1 then
      if noun.startsWith "another " then noun else s!"{indefinite noun} {noun}"
    else
      s!"{englishNumber k} {noun}"
  | .count (.binary .divCeil (.aggregate .count .one (.inZones .battlefield _)) (.const 2)) =>
    let noun := renderCostPredNoun pred true isCard ctx
    s!"half the {noun} you control, rounded up"
  | .count (.binary .divFloor (.aggregate .count .one (.inZones .battlefield _)) (.const 2)) =>
    let noun := renderCostPredNoun pred true isCard ctx
    s!"half the {noun} you control, rounded down"
  | .count e =>
    let noun := renderCostPredNoun pred true isCard ctx
    s!"{ToOracle.toOracle { ctx with capitalize := false } e} {noun}"
  | .countDistinctNames (.const n) =>
    let k := n.toNat
    let noun := renderCostPredNoun pred (k != 1) isCard ctx
    if k == 1 then
      if noun.startsWith "another " then s!"{noun} with different names" else s!"{indefinite noun} {noun} with different names"
    else
      s!"{englishNumber k} {noun} with different names"
  | .countDistinctNames e =>
    let noun := renderCostPredNoun pred true isCard ctx
    s!"{ToOracle.toOracle { ctx with capitalize := false } e} {noun} with different names"
  | .anyNumber =>
    let noun := renderCostPredNoun pred true isCard ctx
    s!"any number of {noun}"
  | .oneOrMore =>
    let noun := renderCostPredNoun pred true isCard ctx
    s!"one or more {noun}"
  | .totalPowerAtLeast n =>
    let noun := renderCostPredNoun pred true isCard ctx
    s!"any number of {noun} with total power {ToOracle.toOracle { ctx with capitalize := false } n} or more"
  | .totalManaValueAtLeast n =>
    let noun := renderCostPredNoun pred true isCard ctx
    s!"any number of {noun} with total mana value {ToOracle.toOracle { ctx with capitalize := false } n} or more"
  | .totalManaValueExact n nonEmpty =>
    let noun := renderCostPredNoun pred true isCard ctx
    let pfx := if nonEmpty then "one or more" else "any number of"
    s!"{pfx} {noun} with total mana value {ToOracle.toOracle { ctx with capitalize := false } n}"
  | .totalManaSymbolsAtLeast col? n =>
    let noun := renderCostPredNoun pred true isCard ctx
    let colStr := match col? with | some c => s!"{c.englishName} " | none => ""
    s!"any number of {noun} with {ToOracle.toOracle { ctx with capitalize := false } n} or more {colStr}mana symbols among their mana costs"
  | .distinctCardTypesAtLeast n =>
    let noun := renderCostPredNoun pred true isCard ctx
    s!"any number of {noun} with {englishNumber n} or more card types among them"
  | .atLeast n =>
    let noun := renderCostPredNoun pred true isCard ctx
    s!"{englishNumber n} or more {noun}"
  | .countSharingCardType n =>
    s!"{englishNumber n} that share a card type"
  | .countSharingCreatureType n =>
    let noun := renderCostPredNoun pred true isCard ctx
    s!"{englishNumber n} {noun} that share a creature type"
  | .oneOfEach preds =>
    let parts := preds.toList.map fun p =>
      let n := renderCostPredNoun p false false ctx
      s!"{indefinite n} {n}"
    match parts.reverse with
    | [] => ""
    | [a] => a
    | [last, first] => s!"{first} and {last}"
    | last :: restRev => s!"{String.intercalate ", " restRev.reverse}, and {last}"

private def renderCounterCount (cnt : CostCountSpec) (kind? : Option CounterKind) : String :=
  match cnt, kind? with
  | .count (.const 1), some k => k.countersPhrase 1
  | .count (.const n), some k => k.countersPhrase n.toNat
  | .anyNumber, some k => s!"any number of {k.oracleName} counters"
  | .anyNumber, none => "any number of counters"
  | .oneOrMore, some k => s!"one or more {k.oracleName} counters"
  | .oneOrMore, none => "one or more counters"
  | .count (.const 1), none => "a counter"
  | .count (.const n), none => s!"{englishNumber n.toNat} counters"
  | .count e, some k => s!"{ToOracle.toOracle {} e} {k.oracleName} counters"
  | .count e, none => s!"{ToOracle.toOracle {} e} counters"
  | _, some k => s!"{k.oracleName} counters"
  | _, none => "counters"

mutual

/-- Render one `CostItem` in canonical Oracle wording. -/
partial def renderCostItem (ctx : PrintCtx) (item : CostItem) : String :=
  let raw :=
    match item with
    | .mana m => toString m
    | .loyalty sym => sym.toNotation
    | .tapSelf => "{T}"
    | .tapGrantor => "tap the permanent that granted this ability"
    | .untapSelf => "{Q}"
    | .exertSelf => s!"exert {ctx.selfRef}"
    | .tapObjects cnt pred => s!"tap {renderCountedNoun cnt pred false ctx}"
    | .untapObjects cnt pred => s!"untap {renderCountedNoun cnt pred false ctx}"
    | .payLife (.const n) => s!"pay {n} life"
    | .payLife (.binary .divCeil (.playerMetric .life .you) (.const 2)) => "pay half your life, rounded up"
    | .payLife (.binary .divFloor (.playerMetric .life .you) (.const 2)) => "pay half your life, rounded down"
    | .payLife e => s!"pay life equal to {ToOracle.toOracle { ctx with capitalize := false } e}"
    | .payGenericValue (.playerMetric .graveyardSize .you) => "pay {1} for each card in your graveyard"
    | .payGenericValue (.playerMetric .partySize .you) => "pay {1} for each creature in your party"
    | .payGenericValue (.binary .add (.const k) (.playerMetric .partySize .you)) =>
      s!"pay \{{k.toNat}} plus an additional \{1} for each creature in your party"
    | .payGenericValue e => s!"pay \{1} for each {ToOracle.toOracle { ctx with capitalize := false } e}"
    | .manaBoundedX mc maxX =>
      s!"pay {mc}, where X is less than or equal to {ToOracle.toOracle { ctx with capitalize := false } maxX}"
    | .payAnyLife => "pay any amount of life"
    | .payAnyMana c => s!"pay any amount of \{{c.letter}}"
    | .sacrifice _ .self => "sacrifice this"
    | .sacrifice _ .grantor => "sacrifice the permanent that granted this ability"
    | .sacrifice cnt (.filter pred) => s!"sacrifice {renderCountedNoun cnt pred false ctx}"
    | .discard _ .self => "discard this card"
    | .discard (.count (.const 1)) .hand => "discard a card"
    | .discard (.count (.const n)) .hand => s!"discard {englishNumber n.toNat} cards"
    | .discard cnt .hand => s!"discard {renderCountedNoun cnt .anyObject true ctx}"
    | .discard (.count (.const 1)) .random => "discard a card at random"
    | .discard cnt .random => s!"discard {renderCountedNoun cnt .anyObject true ctx} at random"
    | .discard cnt (.matching pred) => s!"discard {renderCountedNoun cnt pred true ctx}"
    | .discard _ .entireHand => "discard your hand"
    | .exile _ zones .self _ =>
      if zones.zones == #[.graveyard] then "exile this card from your graveyard"
      else if zones.zones == #[.hand] then "exile this card from your hand"
      else if zones.zones == #[.stack] then "exile this spell"
      else "exile this permanent"
    | .exile _ _ .grantor _ => "exile the permanent that granted this ability"
    | .exile cnt zones (.filter pred) isCollectEvidence =>
      if isCollectEvidence then
        match cnt with
        | .totalManaValueAtLeast n => s!"collect evidence {ToOracle.toOracle { ctx with capitalize := false } n}"
        | _ => s!"exile {renderCountedNoun cnt pred true ctx} from your graveyard"
      else
        let fromClause :=
          if zones.zones == #[.graveyard] then " from your graveyard"
          else if zones.zones == #[.hand] then " from your hand"
          else ""
        match cnt with
        | .distinctCardTypesAtLeast n =>
          let noun := renderCostPredNoun pred true (zones.zones != #[.battlefield]) ctx
          s!"exile any number of {noun}{fromClause} with {englishNumber n} or more card types among them"
        | _ =>
          s!"exile {renderCountedNoun cnt pred (zones.zones != #[.battlefield]) ctx}{fromClause}"
    | .removeCounters cnt kind? .self _ allowedKinds =>
      let ctrS :=
        if kind?.isNone && !allowedKinds.isEmpty then
          orJoin (allowedKinds.toList.map fun k => renderCounterCount cnt (some k))
        else renderCounterCount cnt kind?
      s!"remove {ctrS} from this"
    | .removeCounters cnt kind? .grantor _ allowedKinds =>
      let ctrS :=
        if kind?.isNone && !allowedKinds.isEmpty then
          orJoin (allowedKinds.toList.map fun k => renderCounterCount cnt (some k))
        else renderCounterCount cnt kind?
      s!"remove {ctrS} from the permanent that granted this ability"
    | .removeCounters cnt kind? (.filter pred) zones allowedKinds =>
      let zoneSfx :=
        if zones == .battlefield then ""
        else if zones.zones == #[.exile] then " in exile"
        else if zones == .yourGraveyard then " in your graveyard"
        else if zones == .anyGraveyard then " in a graveyard"
        else ""
      let ctrS :=
        if kind?.isNone && !allowedKinds.isEmpty then
          orJoin (allowedKinds.toList.map fun k => renderCounterCount cnt (some k))
        else renderCounterCount cnt kind?
      s!"remove {ctrS} from {renderCountedNoun (.exact 1) pred (zones.zones != #[.battlefield]) ctx}{zoneSfx}"
    | .payPlayerCounters cnt kind =>
      if kind == .energy then
        match cnt with
        | .count (.const n) =>
          if n ≥ 1 && n ≤ 4 then
            s!"pay {String.join (List.replicate n.toNat "{E}")}"
          else
            s!"pay {englishNumber n.toNat} \{E}"
        | .count val =>
          s!"pay an amount of \{E} equal to {ToOracle.toOracle { ctx with capitalize := false } val}"
        | .oneOrMore => "pay one or more {E}"
        | .anyNumber => "pay any amount of {E}"
        | _ => s!"pay {renderCounterCount cnt (some .energy)}"
      else
        s!"pay {renderCounterCount cnt (some kind)}"
    | .putCounters (.const n) kind .payer =>
      let phrase :=
        if n == 1 then s!"{indefinite kind.oracleName} {kind.oracleName} counter"
        else s!"{englishNumber n.toNat} {kind.oracleName} counters"
      s!"get {phrase}"
    | .putCounters e kind .payer =>
      s!"get {ToOracle.toOracle { ctx with capitalize := false } e} {kind.oracleName} counters"
    | .putCounters (.const n) kind .self =>
      s!"put {kind.countersPhrase n.toNat} on this"
    | .putCounters e kind .self =>
      s!"put {ToOracle.toOracle { ctx with capitalize := false } e} {kind.oracleName} counters on this"
    | .putCounters (.const n) kind (.filter pred) =>
      s!"put {kind.countersPhrase n.toNat} on {renderCountedNoun (.exact 1) pred false ctx}"
    | .putCounters e kind (.filter pred) =>
      s!"put {ToOracle.toOracle { ctx with capitalize := false } e} {kind.oracleName} counters on {renderCountedNoun (.exact 1) pred false ctx}"
    | .returnToHand _ .self => "return this permanent to its owner's hand"
    | .returnToHand _ .grantor => "return the permanent that granted this ability to its owner's hand"
    | .returnToHand cnt (.filter pred) =>
      s!"return {renderCountedNoun cnt pred false ctx} to its owner's hand"
    | .putOnLibrary cnt zones what pos =>
      let posStr :=
        match pos with
        | .top => "on top of its owner's library"
        | .bottom => "on the bottom of its owner's library"
        | .fromTop k => s!"{k} from the top of its owner's library"
        | .shuffledIn => "shuffled into its owner's library"
      let fromStr :=
        if zones.zones == #[.graveyard] then " from your graveyard"
        else if zones.zones == #[.hand] then " from your hand"
        else if zones.zones == #[.exile] then " from exile"
        else ""
      let subjStr :=
        match what with
        | .self => if zones.zones == #[ZoneKind.battlefield] then "this permanent" else "this card"
        | .grantor => "the permanent that granted this ability"
        | .filter pred => renderCountedNoun cnt pred (zones.zones != #[ZoneKind.battlefield]) ctx
      s!"put {subjStr}{fromStr} {posStr}"
    | .putIntoGraveyard cnt zones what =>
      let fromStr :=
        if zones.zones == #[.exile] then " from exile"
        else if zones.zones == #[.hand] then " from your hand"
        else ""
      let oppOwn :=
        match zones.owner with
        | .matching { relation := .opponent, pred := .any } => true
        | _ => false
      let subjStr :=
        match what with
        | .self => if zones.zones == #[ZoneKind.battlefield] then "this permanent" else "this card"
        | .grantor => "the permanent that granted this ability"
        | .filter pred =>
          if oppOwn && (pred == ObjectPred.isKind .card || pred == ObjectPred.anyObject) then
            let nStr := match cnt with
              | .count (.const 1) => "a card"
              | .count (.const n) => s!"{englishNumber n.toNat} cards"
              | .count v => s!"{ToOracle.toOracle { ctx with capitalize := false } v} cards"
              | _ => "cards"
            s!"{nStr} an opponent owns"
          else renderCountedNoun cnt pred (zones.zones != #[ZoneKind.battlefield]) ctx
      let destStr := if oppOwn then "into that player's graveyard" else "into its owner's graveyard"
      s!"put {subjStr}{fromStr} {destStr}"
    | .behold sub cnt exileBeheld =>
      let core :=
        if cnt == 1 then s!"behold {indefinite sub.englishName} {sub.englishName}"
        else s!"behold {englishNumber cnt} {pluralSubtype sub.englishName}"
      if exileBeheld then s!"{core} and exile it" else core
    | .chooseTypeAndBehold cnt creaturesOnly =>
      let noun := if creaturesOnly then (if cnt == 1 then "creature" else "creatures")
                  else (if cnt == 1 then "card" else "cards")
      s!"choose a creature type and behold {englishNumber cnt} {noun} of that type"
    | .blight (.const n) => s!"blight {n}"
    | .blight .chosenX => "blight X"
    | .blight e => s!"blight {ToOracle.toOracle { ctx with capitalize := false } e}"
    | .reveal cnt pred => s!"reveal {renderCountedNoun cnt pred true ctx} from your hand"
    | .revealSelf => "reveal this card from your hand"
    | .waterbend (.const n) => s!"waterbend \{{n}}"
    | .waterbend e => s!"waterbend {ToOracle.toOracle { ctx with capitalize := false } e}"
    | .havePlayerDraw who cnt =>
      let cardsS :=
        match cnt with
        | .const 1 => "a card"
        | .const n => s!"{englishNumber n.toNat} cards"
        | _ => s!"{ToOracle.toOracle { ctx with capitalize := false } cnt} cards"
      s!"have {ToOracle.toOracle { ctx with capitalize := false } who} draw {cardsS}"
    | .havePlayerGainLife who amt =>
      let whoS :=
        match who with
        | .chosenBy .you (.exact 1) { relation := .opponent, pred := .any } => "an opponent"
        | _ => ToOracle.toOracle { ctx with capitalize := false } who
      s!"have {whoS} gain {ToOracle.toOracle { ctx with capitalize := false } amt} life"
    | .haveSourceDealDamage amt =>
      s!"have {ctx.selfRef} deal {ToOracle.toOracle { ctx with capitalize := false } amt} damage to you"
    | .forage => "forage"
    | .unattach cnt flt fromObj =>
      let predS := ToOracle.toOracle { ctx with capitalize := false } flt
      let fromS := match fromObj with
        | .self => ctx.selfRef
        | .grantor => "the permanent that granted this ability"
        | .filter fp => ToOracle.toOracle { ctx with capitalize := false } fp
      let objS := match cnt with
        | .count (.const 1) => s!"{indefinite predS} {predS}"
        | .count (.const n) => s!"{englishNumber n.toNat} {ToOracle.toOracle { ctx with plural := true, capitalize := false } flt}"
        | _ => s!"{predS}"
      s!"unattach {objS} from {fromS}"
    | .mill (.const 1) => "mill a card"
    | .mill (.const n) => s!"mill {englishNumber n.toNat} cards"
    | .mill e => s!"mill {ToOracle.toOracle { ctx with capitalize := false } e} cards"
    | .chooseObject cnt opts =>
      let parts := opts.toList.map fun flt =>
        let base := ToOracle.toOracle { ctx with plural := false, capitalize := false } flt
        s!"{indefinite base} {base}"
      let joined := String.intercalate " or " parts
      match cnt with
      | .count (.const 1) => s!"choose {joined}"
      | .count e => s!"choose {ToOracle.toOracle { ctx with capitalize := false } e} of {joined}"
      | _ => s!"choose {joined}"
    | .revealSecretChoice => "reveal the creature type you chose"
    | .revealSecretPlayer => "reveal the player you chose"
    | .or choices =>
      let parts := choices.toList.map fun c =>
        match c.items.toList with
        | [.mana m] => s!"pay {m}"
        | _ => renderCostSpec { ctx with capitalize := false } c
      orJoin parts
  if ctx.capitalize && !raw.startsWith "{" && !raw.startsWith "[" then
    capitalizeAscii raw
  else raw

/-- Render a `CostSpec` in canonical Oracle wording (`{1}, {T}, Pay 2 life`). -/
partial def renderCostSpec (ctx : PrintCtx) (spec : CostSpec) : String :=
  -- Keep `"Sacrifice this and a legendary artifact"` merged when both appear.
  let hasSelfSac := spec.items.any fun
    | .sacrifice _ .self => true
    | _ => false
  let hasLegArtSac := spec.items.any fun
    | .sacrifice (.count (.const 1)) (.filter (.all #[.hasSupertype .legendary, .hasType .artifact])) => true
    | _ => false
  let parts : List String :=
    if hasSelfSac && hasLegArtSac then
      let merged := if ctx.capitalize then "Sacrifice this and a legendary artifact"
                    else "sacrifice this and a legendary artifact"
      let rest := spec.items.toList.filter fun
        | .sacrifice _ .self => false
        | .sacrifice (.count (.const 1)) (.filter (.all #[.hasSupertype .legendary, .hasType .artifact])) => false
        | _ => true
      rest.map (renderCostItem ctx) ++ [merged]
    else
      spec.items.toList.map (renderCostItem ctx)
  String.intercalate ", " parts

end

instance : ToOracle CostItem := ⟨renderCostItem⟩
instance : ToOracle CostSpec := ⟨renderCostSpec⟩


namespace CostSpec

/-- Canonical Oracle notation (capitalized items joined by `", "`, e.g. `"{1}, {T}"`). -/
def toNotation (c : CostSpec) : String :=
  renderCostSpec { capitalize := true } c

/-- Lowercase inline Oracle phrase (e.g. `"discard a card or pay {2}"`). -/
def toInlinePhrase (c : CostSpec) : String :=
  renderCostSpec { capitalize := false } c

instance : ToString CostSpec := ⟨toNotation⟩


end CostSpec

namespace AdditionalCostSpec

/-- Render `"As an additional cost to cast this spell, ..."` in Oracle wording. -/
def toOracleLine (s : AdditionalCostSpec) : String :=
  if s.optional then
    if s.repeatable then
      s!"As an additional cost to cast this spell, you may {s.cost.toInlinePhrase} any number of times."
    else
      s!"As an additional cost to cast this spell, you may {s.cost.toInlinePhrase}."
  else
    s!"As an additional cost to cast this spell, {s.cost.toInlinePhrase}."

instance : ToOracle AdditionalCostSpec := ⟨fun _ s => s.toOracleLine⟩
instance : ToString AdditionalCostSpec := ⟨toOracleLine⟩

end AdditionalCostSpec

/-! ### `SpellRiderSpec`, `ManaSpendRestriction`, `ManaPoolPalette`, `ManaSpec`, and `ManaProductionSpec` -/

namespace SpellRiderSpec

/-- Trailing clause appended inside a `Spend this mana only to cast ...` sentence. -/
def toClause : SpellRiderSpec → String
  | .cantBeCountered => ", and that spell can't be countered"
  | .cantBeCounteredIf pred =>
    s!", and if that mana is spent on {indefinite pred.label} {pred.label} spell, that spell can't be countered"
  | .gainsHaste => ", and that creature gains haste"
  | .gainsHasteIf pred =>
    s!", and if that mana is spent on {indefinite pred.label} {pred.label} spell, it gains haste until end of turn"
  | .entersWithPlusOneCounters 1 =>
    ", and that creature enters with an additional +1/+1 counter on it"
  | .entersWithPlusOneCounters n =>
    s!", and that creature enters with {n} additional +1/+1 counters on it"
  | .entersWithPlusOneCountersIf pred 1 =>
    s!", and if that mana is spent to cast {indefinite pred.label} {pred.label} spell, that creature enters with an additional +1/+1 counter on it"
  | .entersWithPlusOneCountersIf pred n =>
    s!", and if that mana is spent to cast {indefinite pred.label} {pred.label} spell, that creature enters with {n} additional +1/+1 counters on it"
  | .commanderCastCountPlusOneCounters =>
    ", and that commander enters with a number of additional +1/+1 counters on it equal to the number of times it's been cast from the command zone this game"
  | .onCommanderCastScryCount =>
    ", and when you spend this mana to cast your commander, scry X, where X is the number of times it's been cast from the command zone this game"
  | .copySpellOrAbility =>
    ", and when you spend this mana to cast a spell or activate an ability, copy that spell or ability. You may choose new targets for the copy"
  | .onCastMayExileLinkedToSource pred =>
    s!", and when you spend this mana to cast {indefinite pred.label} {pred.label} spell, you may exile that spell instead of putting it into its owner's graveyard as it resolves"

/-- Standalone sentence for an unrestricted mana rider (CR 106.6). -/
def toStandaloneSentence : SpellRiderSpec → String
  | .cantBeCountered => "If that mana is spent on a spell, that spell can't be countered."
  | .cantBeCounteredIf pred =>
    s!"If that mana is spent on {indefinite pred.label} {pred.label} spell, that spell can't be countered."
  | .gainsHaste => "If that mana is spent on a creature spell, it gains haste."
  | .gainsHasteIf pred =>
    s!"If that mana is spent on {indefinite pred.label} {pred.label} spell, it gains haste until end of turn."
  | .entersWithPlusOneCounters 1 =>
    "If that mana is spent to cast a creature spell, that creature enters with an additional +1/+1 counter on it."
  | .entersWithPlusOneCounters n =>
    s!"If that mana is spent to cast a creature spell, that creature enters with {n} additional +1/+1 counters on it."
  | .entersWithPlusOneCountersIf pred 1 =>
    s!"If that mana is spent to cast {indefinite pred.label} {pred.label} spell, that creature enters with an additional +1/+1 counter on it."
  | .entersWithPlusOneCountersIf pred n =>
    s!"If that mana is spent to cast {indefinite pred.label} {pred.label} spell, that creature enters with {n} additional +1/+1 counters on it."
  | .commanderCastCountPlusOneCounters =>
    "If you spend this mana to cast your commander, it enters with a number of additional +1/+1 counters on it equal to the number of times it's been cast from the command zone this game."
  | .onCommanderCastScryCount =>
    "When you spend this mana to cast your commander, scry X, where X is the number of times it's been cast from the command zone this game."
  | .copySpellOrAbility =>
    "When you spend this mana to cast a spell or activate an ability, copy that spell or ability. You may choose new targets for the copy."
  | .onCastMayExileLinkedToSource (.and (.or (.hasType .instant) (.hasType .sorcery)) (.manaValueAtMost n)) =>
    s!"When you spend this mana to cast an instant or sorcery spell with mana value {n} or less, you may exile that spell instead of putting it into its owner's graveyard as it resolves."
  | .onCastMayExileLinkedToSource pred =>
    s!"When you spend this mana to cast {indefinite pred.label} {pred.label} spell, you may exile that spell instead of putting it into its owner's graveyard as it resolves."

end SpellRiderSpec

namespace ManaSpendRestriction

/-- Canonical Oracle sentence for `r` (round-trips with `parseOracle?`, CR 106.6). -/
def toOracleSentence (r : ManaSpendRestriction) : String :=
  let riderText (rs : Array SpellRiderSpec) : String :=
    String.join (rs.toList.map SpellRiderSpec.toClause)
  match r with
  | .onlyForSpells .isMonocoloredOfChosenColor rs =>
    s!"Spend this mana only to cast monocolored spells of the chosen color{riderText rs}."
  | .onlyForSpells (.isMonocoloredOfColor c) rs =>
    s!"Spend this mana only to cast monocolored {c.englishName} spells{riderText rs}."
  | .onlyForSpells .isCommander rs =>
    s!"Spend this mana only to cast your commander{riderText rs}."
  | .onlyForSpells .notOwnedByCaster rs =>
    s!"Spend this mana only to cast spells you don't own{riderText rs}."
  | .onlyForSpells (.and (.hasType ty) (.or (.manaValueAtLeast n) .hasXInManaCost)) rs =>
    s!"Spend this mana only to cast {ty.oracleWord} spells with mana value {n} or greater or {ty.oracleWord} spells with \{X} in their mana costs{riderText rs}."
  | .onlyForSpells (.or (.manaValueAtLeast n) .hasXInManaCost) rs =>
    s!"Spend this mana only to cast spells with mana value {n} or greater or spells with \{X} in their mana costs{riderText rs}."
  | .onlyForSpells (.manaValueAtLeast n) rs =>
    s!"Spend this mana only to cast spells with mana value {n} or greater{riderText rs}."
  | .onlyForSpells .hasXInManaCost rs =>
    s!"Spend this mana only to cast spells with \{X} in their mana costs{riderText rs}."
  | .onlyForSpells pred rs =>
    let objPhrase :=
      match pred with
      | .any => "spells"
      | .hasDevoid => "a spell with devoid"
      | .isOutlaw => "outlaw spells"
      | .and (.hasType .creature) .hasChosenSubtype => "a creature spell of the chosen type"
      | .or _ (.or _ _) => s!"{pred.label} spells"
      | .hasSubtype _ =>
        if rs.isEmpty then s!"{pred.label} spells"
        else s!"{indefinite pred.label} {pred.label} spell"
      | _ =>
        s!"{indefinite pred.label} {pred.label} spell"
    s!"Spend this mana only to cast {objPhrase}{riderText rs}."
  | .onlyForAbilities (.sourceMatches .any _) =>
    "Spend this mana only to activate abilities."
  | .onlyForAbilities .unlockDoor =>
    "Spend this mana only to unlock doors."
  | .onlyForAbilities (.turnFaceUp false) =>
    "Spend this mana only to turn permanents face up."
  | .onlyForAbilities (.turnFaceUp true) =>
    "Spend this mana only to turn creatures face up."
  | .onlyForAbilities (.or a b) =>
    let renderAct : ManaAbilityPred → String
      | .unlockDoor => "unlock a door"
      | .turnFaceUp false => "turn a permanent face up"
      | .turnFaceUp true => "turn creatures face up"
      | .equip => "activate equip abilities"
      | .powerUp => "activate power-up abilities"
      | .sourceMatches .any _ => "activate abilities"
      | .sourceMatches ap true => s!"activate abilities of {ap.pluralLabel}"
      | .sourceMatches ap false => s!"activate abilities of {ap.label} sources"
      | .or x y => s!"{x.label}, or {y.label}"
    s!"Spend this mana only to {renderAct a} or {renderAct b}."
  | .onlyForAbilities pred =>
    s!"Spend this mana only to activate {pred.label}."
  | .onlyForSpellsOrAbilities sp ab rs =>
    match sp, ab with
    | .and (.hasType .creature) .hasChosenSubtype, .sourceMatches (.and (.hasType .creature) .hasChosenSubtype) false =>
      s!"Spend this mana only to cast a creature spell of the chosen type or activate an ability of a creature source of the chosen type{riderText rs}."
    | .hasChosenSubtype, .sourceMatches .hasChosenSubtype false =>
      s!"Spend this mana only to cast a spell of the chosen type or activate an ability of a source of the chosen type{riderText rs}."
    | .hasType .enchantment, .or .unlockDoor (.turnFaceUp false) =>
      s!"Spend this mana only to cast an enchantment spell, unlock a door, or turn a permanent face up{riderText rs}."
    | .or (.hasSubtype sub) .hasFreerunning, .sourceMatches (.hasSubtype sub2) false =>
      s!"Spend this mana only to cast {indefinite sub.englishName} {sub.englishName} spell or a spell that has freerunning, or to activate an ability of {indefinite sub2.englishName} {sub2.englishName} source{riderText rs}."
    | _, _ =>
      let abClause :=
        match ab with
        | .equip => "or activate equip abilities"
        | .powerUp => "or activate power-up abilities"
        | .unlockDoor => "and unlock doors"
        | .turnFaceUp false => "or turn permanents face up"
        | .turnFaceUp true => "or to turn creatures face up"
        | .or x y => s!"or {x.label}, or {y.label}"
        | .sourceMatches .any _ => "or activate abilities"
        | .sourceMatches ap true => s!"or activate abilities of {ap.pluralLabel}"
        | .sourceMatches ap false => s!"and activate abilities of {ap.label} sources"
      s!"Spend this mana only to cast {sp.label} spells {abClause}{riderText rs}."
  | .cantSpendOnSpells (.not (.hasType .artifact)) =>
    "This mana can't be spent to cast a nonartifact spell."
  | .cantSpendOnSpells pred =>
    s!"This mana can't be spent to cast {indefinite pred.label} {pred.label} spell."
  | .notFromZone .hand =>
    "This mana can't be spent to cast spells from your hand."
  | .notFromZone z =>
    s!"This mana can't be spent to cast spells from your {z}."
  | .onlyForSpellsFromZone z pred =>
    let zS :=
      match z with
      | .exile => "exile"
      | .graveyard => "your graveyard"
      | .hand => "your hand"
      | .library => "your library"
      | other => toString other
    let spS := if pred == .any then "spells" else s!"{pred.label} spells"
    s!"Spend this mana only to cast {spS} from {zS}."
  | .onlyForSpellsNotFromZone z pred =>
    let zS :=
      match z with
      | .hand => "your hand"
      | .exile => "exile"
      | .graveyard => "your graveyard"
      | .library => "your library"
      | other => toString other
    let spS := if pred == .any then "a spell" else s!"{indefinite pred.label} {pred.label} spell"
    s!"Spend this mana only to cast {spS} from anywhere other than {zS}."
  | .onlyForCostsWithX =>
    "Spend this mana only on costs that contain {X}."
  | .cantPayGeneric =>
    "This mana can't be spent to pay generic mana costs."
end ManaSpendRestriction

instance : ToOracle ManaPoolPalette where
  toOracle ctx
    | .explicit ts => manaSymbolsText ts " or "
    | .explicitPlusChosenColor ts => s!"{manaSymbolsText ts " or "} or one mana of the chosen color"
    | .anyColor => "any color"
    | .chosenColorOnSource | .chosenColorFromStep _ => "the chosen color"
    | .lastNotedManaType => "this artifact's last noted type"
    | .typesProducedByTrigger => "any type that land produced"
    | .commanderColorIdentity .you => "any color in your commander's color identity"
    | .commanderColorIdentity who =>
      s!"any color in {toOracleStr who { ctx with capitalize := false }}'s commander's color identity"
    | .colorsAmong objs =>
      if objs == .this then
        "any of this creature's colors"
      else if objs == .legendaryCreaturesAndPlaneswalkersYouControl then
        "any color among legendary creatures and planeswalkers you control"
      else
        s!"any color among {toOracleStr objs { ctx with plural := true, capitalize := false }}"
    | .typesLandsCouldProduce lands =>
      if lands == .landsOpponentsControl then
        "any color that a land an opponent controls could produce"
      else if lands == .otherLandsYouControl || lands == .landsYouControl then
        "any type that a land you control could produce"
      else
        s!"any type that {toOracleStr lands { ctx with plural := true, capitalize := false }} could produce"


private def andOrJoin (xs : List String) : String :=
  match xs with
  | [] => ""
  | [a] => a
  | [a, b] => s!"{a} and/or {b}"
  | _ =>
    let init := xs.dropLast
    let last := xs.getLastD ""
    s!"{String.intercalate ", " init}, and/or {last}"

instance : ToOracle ManaSpec where
  toOracle ctx s :=
    let res :=
      match s with
      | .sequence items =>
        let parts := items.toList.map fun (t, amt) =>
          match amt with
          | .const 1 => s!"\{{t.letter}}"
          | .const n =>
            if n ≤ 0 then "" else String.join (List.replicate n.toNat s!"\{{t.letter}}")
          | .aggregate .count _ objs =>
            s!"\{{t.letter}} for each {toOracleStr objs { ctx with plural := false, capitalize := false }}"
          | other =>
            s!"{toOracleStr other { ctx with capitalize := false }} \{{t.letter}}"
        String.intercalate "" (parts.filter (!·.isEmpty))
      | .oneOf (.explicit ts) (.const 1) => manaSymbolsText ts " or "
      | .oneOf (.explicit ts) amt =>
        let xs := String.intercalate " or " (ts.toList.map fun t => s!"X \{{t.letter}}")
        s!"{xs}, where X is {toOracleStr amt { ctx with capitalize := false }}"
      | .oneOf (.explicitPlusChosenColor ts) (.const 1) =>
        s!"{manaSymbolsText ts " or "} or one mana of the chosen color"
      | .oneOf .anyColor (.const 1) => "one mana of any color"
      | .oneOf .anyColor (.const n) => s!"{englishNumber n.toNat} mana of any one color"
      | .oneOf .anyColor amt =>
        s!"X mana of any one color, where X is {toOracleStr amt { ctx with capitalize := false }}"
      | .oneOf .chosenColorOnSource (.const 1) => "one mana of the chosen color"
      | .oneOf .lastNotedManaType (.const 1) => "one mana of this artifact's last noted type"
      | .oneOf .typesProducedByTrigger (.const 1) => "one mana of any type that land produced"
      | .oneOf pal (.const 1) =>
        s!"one mana of {toOracleStr pal { ctx with capitalize := false }}"
      | .oneOf pal (.const n) =>
        s!"{englishNumber n.toNat} mana of {toOracleStr pal { ctx with capitalize := false }}"
      | .oneOf pal (.binary .mul (.const n) (.aggregate .count .one .costPaidObjects)) =>
        s!"{englishNumber n.toNat} mana of {toOracleStr pal { ctx with capitalize := false }} for each object sacrificed this way"
      | .oneOf pal amt =>
        s!"X mana of {toOracleStr pal { ctx with capitalize := false }}, where X is {toOracleStr amt { ctx with capitalize := false }}"
      | .combination .anyColor (.const n) =>
        s!"{englishNumber n.toNat} mana in any combination of colors"
      | .combination (.explicit ts) (.const n) =>
        s!"{englishNumber n.toNat} mana in any combination of {andOrJoin (ts.toList.map fun t => s!"\{{t.letter}}")}"
      | .combination pal (.const n) =>
        s!"{englishNumber n.toNat} mana in any combination of {toOracleStr pal { ctx with capitalize := false }}"
      | .combination pal amt =>
        s!"{toOracleStr amt { ctx with capitalize := false }} mana in any combination of {toOracleStr pal { ctx with capitalize := false }}"
      | .colorAmong (.typesLandsCouldProduce lands) false =>
        if lands == .landsOpponentsControl then
          "one mana of any color that a land an opponent controls could produce"
        else
          s!"one mana of any color that {toOracleStr lands { ctx with plural := true, capitalize := false }} could produce"
      | .colorAmong (.typesLandsCouldProduce lands) true =>
        if lands == .otherLandsYouControl || lands == .landsYouControl then
          "one mana of any type that a land you control could produce"
        else
          s!"one mana of any type that {toOracleStr lands { ctx with plural := true, capitalize := false }} could produce"
      | .colorAmong pal _ =>
        s!"one mana of {toOracleStr pal { ctx with capitalize := false }}"
      | .oneOfEachColor objs =>
        s!"one mana of each color among {toOracleStr objs { ctx with plural := true, capitalize := false }}"
      | .distinctColors .anyColor (.const n) =>
        s!"{englishNumber n.toNat} mana of different colors"
      | .distinctColors pal (.const n) =>
        s!"{englishNumber n.toNat} mana of different colors from {toOracleStr pal { ctx with capitalize := false }}"
      | .distinctColors .anyColor amt =>
        s!"{toOracleStr amt { ctx with capitalize := false }} mana of different colors"
      | .distinctColors pal amt =>
        s!"{toOracleStr amt { ctx with capitalize := false }} mana of different colors from {toOracleStr pal { ctx with capitalize := false }}"
    if ctx.capitalize then capitalizeAscii res else res


namespace ManaProductionSpec

/-- Render the effect body of a mana ability (everything after `":"`), e.g.
`"Add {G}."`, `"Add {U} or {B}. This land deals 1 damage to you."`, or
`"Add one mana of any color. Spend this mana only to cast an instant or sorcery spell."`. -/
def toOracleSentence (m : ManaProductionSpec) (ctx : PrintCtx := {}) : String :=
  let addSentence := s!"Add {toOracleStr m.spec { ctx with capitalize := false }}."
  let dmgSentence :=
    if m.damageYou > 0 then [s!"{capitalizeAscii ctx.selfRef} deals {m.damageYou} damage to you."]
    else []
  let keepSentence :=
    if m.dontLoseUntilEot then ["Until end of turn, you don't lose this mana as steps and phases end."]
    else if m.dontLoseUntilEndOfCombat then ["Until end of combat, you don't lose this mana as steps and phases end."]
    else []
  let restrSentence :=
    match m.restriction with
    | some r => [r.toOracleSentence]
    | none => []
  let restrRiders := match m.restriction with | some r => r.riders | none => #[]
  let extraRiderSentences :=
    (m.riders.filter fun r => !restrRiders.contains r).toList.map SpellRiderSpec.toStandaloneSentence
  String.intercalate " " ([addSentence] ++ dmgSentence ++ restrSentence ++ keepSentence ++ extraRiderSentences)

end ManaProductionSpec

instance : ToOracle ManaProductionSpec where
  toOracle ctx m := m.toOracleSentence ctx

/-! ### `QualityFilter`, `ProtectionQuality`, and `KeywordAbility` -/

namespace QualityFilter

def toOraclePhrase (ctx : PrintCtx) : QualityFilter → String
  | .color (.literal c) => c.englishName
  | .color .chosenOnSource | .color (.fromStep _) => "the chosen color"
  | .color .commanderIdentity => "a color in your commander's color identity"
  | .cardType t => pluralizeName t.englishName.toLower
  | .subtype (.literal s) => pluralizeName s.englishName
  | .subtype .chosenOnSource => "the chosen type"
  | .subtype (.fromStep _) => "the chosen type"
  | .subtype (.anyFromStep _) => "a type chosen this way"
  | .objectPred p => ToOracle.toOracle { ctx with capitalize := false } p
  | .multicolored => "multicolored"
  | .eachOfItsColors => "each of its colors"
  | .allColors => "each color"
  | .activatedOrTriggeredAbilities => "activated and triggered abilities"

instance : ToOracle QualityFilter := ⟨toOraclePhrase⟩

end QualityFilter

namespace ProtectionQuality

def toOraclePhrase (ctx : PrintCtx) : ProtectionQuality → String
  | .color (.literal c) => c.englishName
  | .color .chosenOnSource | .color (.fromStep _) => "the chosen color"
  | .color .commanderIdentity => "a color in your commander's color identity"
  | .cardType t => pluralizeName t.englishName.toLower
  | .chosenCardType => "the chosen card type"
  | .subtype (.literal s) => pluralizeName s.englishName
  | .subtype .chosenOnSource => "the chosen type"
  | .subtype (.fromStep _) => "the chosen type"
  | .subtype (.anyFromStep _) => "a type chosen this way"
  | .quality (.hasDesignation .ringBearer) => "Ring-bearers"
  | .quality p => ToOracle.toOracle { ctx with capitalize := false } p
  | .everything => "everything"
  | .allColors => "all colors"
  | .colorless => "colorless"
  | .notInCommanderIdentity => "each color that's not in your commander's color identity"
  | .opponents => "each of your opponents"
  | .colorOrColorlessFromStep _ => "the chosen color or colorless"
  | .cardTypeFromStep _ => "the chosen card type"
  | .eachColorOf obj => s!"each of {ToOracle.toOracle { ctx with capitalize := false } obj}'s colors"
  | .spellsAndPermanentsCastThisTurn => "spells and from permanents that were cast this turn"
  | .any => ""

instance : ToOracle ProtectionQuality := ⟨toOraclePhrase⟩

end ProtectionQuality

namespace KeywordAbility

/-- True when `kw` prints inline on a comma-separated keyword line
(e.g. `"Flying, vigilance, hexproof, islandwalk"`). -/
def isInlineKeyword : KeywordAbility → Bool
  | .simple _ => true
  | .hexproof none => true
  | .landwalk (.hasSubtype (.literal _)) => true
  | .landwalk (.all #[.hasType .land, .not (.hasSupertype .basic)]) => true
  | .landwalk (.all #[.hasType .land, .hasSupertype .legendary]) => true
  | .landwalk (.all #[.hasType .land, .hasSupertype .snow]) => true
  | _ => false

@[noinline] private def formatCostKeyword (name : String) (cost : CostSpec) : String :=
  if cost.isManaOnly && !cost.isEmpty then s!"{name} {cost.manaCost}"
  else s!"{name}—{cost.toNotation}."

@[noinline] private def toOracleStrParameterized (ctx : PrintCtx) (kw : KeywordAbility) : String :=
  match kw with
  | .landwalk (.hasSubtype (.literal sub)) => s!"{sub.englishName.toLower}walk"
  | .landwalk (.all #[.hasType .land, .not (.hasSupertype .basic)]) => "nonbasic landwalk"
  | .landwalk (.all #[.hasType .land, .hasSupertype .legendary]) => "legendary landwalk"
  | .landwalk (.all #[.hasType .land, .hasSupertype .snow]) => "snow landwalk"
  | .landwalk (.all #[]) => "all landwalk abilities"
  | .landwalk pred => s!"{ToOracle.toOracle { ctx with capitalize := false } pred}walk"
  | .affinity f =>
    let what :=
      match f.pred with
      | .all #[.hasSubtype (.literal sub), .controlledBy .you]
      | .hasSubtype (.literal sub) => pluralizeName sub.englishName
      | .all #[.hasType t, .controlledBy .you]
      | .hasType t => pluralizeName t.englishName.toLower
      | .all #[.isKind .outlaw, .controlledBy .you]
      | .isKind .outlaw => "outlaws"
      | other => ToOracle.toOracle { ctx with capitalize := false } other
    s!"affinity for {what}"
  | .equip pred cost =>
    let qual :=
      if pred == ObjectPred.all #[.hasType .creature, .controlledBy .you] || pred == .hasType .creature then ""
      else if pred == ObjectPred.worthy then " worthy"
      else if pred == ObjectPred.all #[.hasType .creature, .isCommander, .controlledBy .you] || pred == .isCommander then " commander"
      else
        match pred with
        | .all #[.hasType .creature, .hasSubtype (.literal sub), .controlledBy .you]
        | .hasSubtype (.literal sub) => s!" {sub.englishName}"
        | .all ps =>
          -- CR 702.6a: `"you control"` is implicit in the Equip keyword quality wording.
          let displayPred := ObjectPred.andAll (ps.filter (· != .controlledBy .you))
          s!" {ToOracle.toOracle { ctx with capitalize := false } displayPred}"
        | _ => s!" {ToOracle.toOracle { ctx with capitalize := false } pred}"
    formatCostKeyword s!"equip{qual}" cost
  | .cycling none cost => formatCostKeyword "cycling" cost
  | .cycling (some pred) cost =>
    let prefix_ :=
      match pred with
      | .hasSubtype (.literal sub) => sub.englishName
      | .all #[.hasSupertype .basic, .hasType .land] => "basic land"
      | .hasSupertype s => s.englishName.toLower
      | .hasType t => t.englishName.toLower
      | other => ToOracle.toOracle { ctx with capitalize := false } other
    formatCostKeyword s!"{prefix_}cycling" cost
  | .champion pred =>
    let noun := ToOracle.toOracle { ctx with capitalize := false } pred
    s!"champion {indefinite noun} {noun}"
  | _ => ""

/-- Canonical `[quality]` phrase for `Emerge from [quality] [cost]` (CR 702.119b). -/
def emergeQualityPhrase (ctx : PrintCtx) (pred : ObjectPred) : String :=
  match pred with
  | .anyObject => "permanent"
  | .hasType ct => ct.englishName.toLower
  | .hasSubtype (.literal sub) => sub.englishName
  | .hasSupertype sup => sup.englishName.toLower
  | .hasColor (.literal col) => col.englishName.toLower
  | other => ToOracle.toOracle { ctx with capitalize := false } other

/-- Render `kw` in canonical Oracle wording. -/
def toOracleStr (ctx : PrintCtx) (kw : KeywordAbility) : String :=
  let raw :=
    match kw with
    | .simple s => s.oracleName
    | .hexproof none => "hexproof"
    | .hexproof (some q) => s!"hexproof from {QualityFilter.toOraclePhrase ctx q}"
    | .ward cost =>
      if cost.isEmpty then "ward" else formatCostKeyword "ward" cost
    | .protection .any => "protection"
    | .protection q => s!"protection from {ProtectionQuality.toOraclePhrase ctx q}"
    | .landwalk .. | .affinity .. | .equip .. | .cycling .. | .champion .. =>
      toOracleStrParameterized ctx kw
    | .toxic n => s!"toxic {n}"
    | .kicker cost false => formatCostKeyword "kicker" cost
    | .kicker cost true => s!"{formatCostKeyword "kicker" cost}. X can't be 0."
    | .gift kind => s!"gift {kind.oraclePhrase}"
    | .flashback cost => formatCostKeyword "flashback" cost
    | .harmonize cost => formatCostKeyword "harmonize" cost
    | .morph cost => formatCostKeyword "morph" cost
    | .megamorph cost => formatCostKeyword "megamorph" cost
    | .disguise cost => formatCostKeyword "disguise" cost
    | .impending n cost => s!"impending {n}—{cost.toNotation}"
    | .sneak cost => s!"sneak {cost.toNotation}"
    | .crew n false => s!"crew {n}"
    | .crew n true => s!"crew {n}. Activate only once each turn."
    | .teamwork n => s!"teamwork {n}"
    | .beamMeUp cost => formatCostKeyword "beam me up" cost
    | .squad cost => formatCostKeyword "squad" cost
    | .multikicker cost => formatCostKeyword "multikicker" cost
    | .suspend n cost => s!"suspend {n}—{cost.toNotation}"
    | .replicate cost => formatCostKeyword "replicate" cost
    | .livingWeapon => "living weapon"
    | .assist => "assist"
    | .demonstrate => "demonstrate"
    | .startYourEngines => "start your engines!"
    | .evoke cost => formatCostKeyword "evoke" cost
    | .escape cost => s!"escape—{cost.toNotation}."
    | .overload cost => formatCostKeyword "overload" cost
    | .cleave cost => formatCostKeyword "cleave" cost
    | .recover cost =>
      if cost.isEmpty then "recover" else formatCostKeyword "recover" cost
    | .fortify cost =>
      if cost.isEmpty then "fortify" else formatCostKeyword "fortify" cost
    | .auraSwap cost =>
      if cost.isEmpty then "aura swap" else formatCostKeyword "aura swap" cost
    | .mutate cost => formatCostKeyword "mutate" cost
    | .webSlinging cost => formatCostKeyword "web-slinging" cost
    | .mayhem cost =>
      if cost.isEmpty then "mayhem" else formatCostKeyword "mayhem" cost
    | .unearth cost => formatCostKeyword "unearth" cost
    | .miracle cost => formatCostKeyword "miracle" cost
    | .escalate cost => formatCostKeyword "escalate" cost
    | .entwine cost => formatCostKeyword "entwine" cost
    | .buyback cost => formatCostKeyword "buyback" cost
    | .echo cost => formatCostKeyword "echo" cost
    | .cumulativeUpkeep cost => formatCostKeyword "cumulative upkeep" cost
    | .outlast cost => formatCostKeyword "outlast" cost
    | .warp cost => formatCostKeyword "warp" cost
    | .ninjutsu cost => formatCostKeyword "ninjutsu" cost
    | .commanderNinjutsu cost => formatCostKeyword "commander ninjutsu" cost
    | .blitz cost => formatCostKeyword "blitz" cost
    | .dash cost => formatCostKeyword "dash" cost
    | .spectacle cost => formatCostKeyword "spectacle" cost
    | .freerunning cost => formatCostKeyword "freerunning" cost
    | .surge cost => formatCostKeyword "surge" cost
    | .prowl cost => formatCostKeyword "prowl" cost
    | .reinforce count? cost =>
      let nStr := match count? with | some n => toString n | none => "X"
      if cost.isManaOnly && !cost.isEmpty then s!"reinforce {nStr}—{cost.manaCost}"
      else s!"reinforce {nStr}—{cost.toNotation}."
    | .transfigure cost => formatCostKeyword "transfigure" cost
    | .transmute cost => formatCostKeyword "transmute" cost
    | .encore cost => formatCostKeyword "encore" cost
    | .eternalize cost => formatCostKeyword "eternalize" cost
    | .embalm cost => formatCostKeyword "embalm" cost
    | .madness cost => formatCostKeyword "madness" cost
    | .emerge cost none => formatCostKeyword "emerge" cost
    | .emerge cost (some qual) =>
      formatCostKeyword s!"emerge from {emergeQualityPhrase ctx qual}" cost
    | .offering qual => s!"{emergeQualityPhrase ctx qual} offering"
    | .disturb cost => formatCostKeyword "disturb" cost
    | .moreThanMeetsTheEye cost => formatCostKeyword "More Than Meets the Eye" cost
    | .splice sub cost => formatCostKeyword s!"splice onto {sub.englishName}" cost
    | .bestow cost => formatCostKeyword "bestow" cost
    | .foretell cost => formatCostKeyword "foretell" cost
    | .companion req => s!"companion — {req.oracleText}"
    | .partnerLabel lbl => s!"partner—{lbl}"
    | .partnerWith name => s!"partner with {name}"
    | .counted .vanishing 0 => "vanishing"
    | .counted kind n => s!"{kind.oracleName} {n}"
    | .firebendingX amt => s!"firebending X, where X is {ToOracle.toOracle { ctx with capitalize := false } amt}"
    | .mobilizeX amt => s!"mobilize X, where X is {ToOracle.toOracle { ctx with capitalize := false } amt}"
    | .annihilatorX amt => s!"annihilator X, where X is {ToOracle.toOracle { ctx with capitalize := false } amt}"
    | .prototype mc p t =>
      s!"prototype {mc} — {p}/{t}"
    | .plot cost => formatCostKeyword "plot" cost
    | .levelUp cost => formatCostKeyword "level up" cost
    | .scavenge cost => formatCostKeyword "scavenge" cost
    | .offspring cost => formatCostKeyword "offspring" cost
    | .reconfigure cost => formatCostKeyword "reconfigure" cost
    | .craft materials count cost graveyardOnly =>
      let matPhrase :=
        if materials == .anyObject && count == .oneOrMore && !graveyardOnly then
          "one or more"
        else
          renderCountedNoun count materials graveyardOnly ctx
      formatCostKeyword s!"craft with {matPhrase}" cost
    | .playtest pk =>
      match pk with
      | .equipmentSwap cost => formatCostKeyword "equipment swap" cost
      | .shackle cost => formatCostKeyword "shackle" cost
      | .libraryNinjutsu cost => formatCostKeyword "library ninjutsu" cost
      | .multicleave cost => formatCostKeyword "multicleave" cost
      | .spliceInstantOrSorcery cost => formatCostKeyword "splice onto instant or sorcery" cost
      | .assistKicker cost => formatCostKeyword "assist kicker" cost
      | .flashforward cost => formatCostKeyword "flashforward" cost
      | .host cost => formatCostKeyword "host" cost
      | .teach cost => formatCostKeyword "teach" cost
      | .spaceship n => s!"spaceship {n}"
      | .negamorph cost => formatCostKeyword "negamorph" cost
      | .landCasualty n => s!"land casualty {n}"
  if ctx.capitalize then capitalizeAscii raw else raw

instance : ToOracle KeywordAbility := ⟨toOracleStr⟩
instance : ToString KeywordAbility := ⟨toOracleStr { capitalize := false }⟩


/-- Canonical ordered lowercase Oracle names of keywords in `ks`, deduplicating
identical non-cumulative entries while keeping cumulative multiplicity. -/
def toOracleList (ks : Array KeywordAbility) : List String :=
  let sorted := if ks.size ≤ 1 then ks else ks.qsort (fun a b => a.displayOrder < b.displayOrder)
  sorted.toList.map (toOracleStr { capitalize := false })

/-- Oracle-style keyword list for ability sentences: one keyword prints as
itself, two join with `and`, more join with commas. -/
def joinedAnd (ks : Array KeywordAbility) : String :=
  match toOracleList ks with
  | [a, b] => s!"{a} and {b}"
  | xs => String.intercalate ", " xs

/-- Comma-separated lowercase summary of `ks` (for `CardDef.summary` / demo rendering). -/
def renderSummary (ks : Array KeywordAbility) : String :=
  let xs := toOracleList ks
  if xs.isEmpty then "" else String.intercalate ", " xs

/-- Full Oracle lines for `renderFullOracle`: inline evergreen keywords share
one comma-separated capitalized line; parameterized keywords print on their own
capitalized lines. -/
def renderOracleLines (ks : Array KeywordAbility) : List String :=
  Id.run do
    let mut lines : List String := []
    let mut run : List String := []
    let flush (ls : List String) (r : List String) : List String :=
      match r with
      | [] => ls
      | first :: rest => ls ++ [String.intercalate ", " (capitalizeAscii first :: rest)]
    for k in ks do
      if isInlineKeyword k then
        run := run ++ [toOracleStr { capitalize := false } k]
      else
        lines := flush lines run
        run := []
        lines := lines ++ [toOracleStr { capitalize := true } k]
    return flush lines run

end KeywordAbility

end Mtg.Engine
