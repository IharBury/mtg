import Mtg.Engine.Card.TriggerPattern
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue

/-!
# Stage-4 Player-Led & Damage/Counter Trigger Sub-Parsers (`TriggerGrammarPlayer`)

Decoupled trigger-subject, player-led trigger, and passive counter/damage
trigger sub-parsers shared with `TriggerGrammar`. Depends only on `ExprNounValue`
(not `ExprCondition`), so it compiles in parallel with `ExprConditionGeneral`
and `ExprCondition` while splitting `TriggerGrammar`'s `-O1` C unit in half.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine

/-- Result tuple of an atomic trigger event parser:
`(pattern, grouping, limit, activeZones)`. -/
abbrev AtomicTriggerResult :=
  TriggerPattern × BatchGrouping × TriggerLimit × Array ZoneKind

/-- Lightweight single-symbol mana type check (`{W}`/`{U}`/`{B}`/`{R}`/`{G}`/`{C}`) so
`TriggerGrammarPlayer` compiles in parallel with `CostKeywordGrammar` and `ManaGrammar`. -/
private def parseSingleManaType? (raw : String) : Option ManaType :=
  match raw.trimAscii.copy.map Char.toUpper with
  | "{W}" => some (.colored .white)
  | "{U}" => some (.colored .blue)
  | "{B}" => some (.colored .black)
  | "{R}" => some (.colored .red)
  | "{G}" => some (.colored .green)
  | "{C}" => some .colorless
  | _ => none

private def thisOrOtherPrefixes : Array String := #[
  "this or another ",
  "this permanent or another ",
  "this creature or another ",
  "this land or another ",
  "this artifact or another ",
  "this enchantment or another ",
  "this enchantment or ",
  "this artifact or ",
  "this creature or ",
  "this permanent or ",
  "this or "
]

def parseTriggerSubjectPred? (raw : String) (cardName : String) :
    Option (ObjectPred × Bool) := Id.run do
  let s0 := cleanClause (replaceCardNameOutsideQuotes raw cardName "this permanent")
  let s :=
    if let some r := dropPrefixCI? s0 "a permanent permanent that is this permanent or " then
      "this or " ++ r
    else if let some r := dropPrefixCI? s0 "a permanent that is this permanent or " then
      "this or " ++ r
    else s0
  let (rest, isBatch) : String × Bool :=
    match dropPrefixCI? s "one or more " with
    | some r => (r, true)
    | none => (s, false)
  let rLow := lower rest
  if isSelfObjectPhrase rLow then
    return some (.sameAs .this, isBatch)
  if rLow == "enchanted creature" || rLow == "enchanted permanent" || rLow == "enchanted land" ||
      rLow == "enchanted planeswalker" ||
      rLow == "enchanted forest" || rLow == "enchanted island" || rLow == "enchanted swamp" ||
      rLow == "enchanted mountain" || rLow == "enchanted plains" ||
      rLow == "equipped creature" || rLow == "fortified land" then
    return some (.sameAs .attachedHost, isBatch)
  if rLow == "fortified land" then
    return some (.all #[.hasType .land, .sameAs .attachedHost], isBatch)
  if rLow == "the chosen creature" || rLow == "the chosen permanent" then
    return some (.sameAs .chosenObject, isBatch)
  if rLow == "a source you control" then
    return some (.controlledBy .you, isBatch)
  if rLow == "a source an opponent controls" then
    return some (.controlledBy .opponent, isBatch)
  if rLow == "a source" then
    return some (.isKind .damageSource, isBatch)
  if let some rhs := thisOrOtherPrefixes.findSome? (dropPrefixCI? rest ·) then
    let rhsLow := lower rhs
    if rhsLow == "a creature it's paired with" || rhsLow == "a creature paired with it" ||
        rhsLow == "a creature that's paired with it" || rhsLow == "a creature that's paired with this permanent" ||
        rhsLow == "a creature that's paired with this creature" then
      return some (.any #[.sameAs .this, .all #[.hasType .creature, .pairedWith .this]], isBatch)
    if rhsLow == "enchanted creature" || rhsLow == "enchanted permanent" || rhsLow == "enchanted land" || rhsLow == "equipped creature" then
      return some (.any #[.sameAs .this, .sameAs .attachedHost], isBatch)
    if rhsLow == "fortified land" then
      return some (.any #[.sameAs .this, .all #[.hasType .land, .sameAs .attachedHost]], isBatch)
    if let some np := parseNounPhrase rhs then
      return some (.any #[.sameAs .this, np.filter.pred], isBatch)
  for andOrPfx in #[
      "this permanent and/or one or more ",
      "this creature and/or one or more ",
      "this and/or one or more "
    ] do
    if let some rhs := dropPrefixCI? rest andOrPfx then
      if let some np := parseNounPhrase rhs then
        return some (.any #[.sameAs .this, np.filter.pred], true)
  if let some np := parseNounPhrase rest then
    return some (np.filter.pred, isBatch)
  if let some (lhsS, rhsS) := splitFirstCI? rest " or a " then
    match parseNounPhrase lhsS, parseNounPhrase ("a " ++ rhsS) with
    | some np1, some np2 => return some (.any #[np1.filter.pred, np2.filter.pred], isBatch)
    | _, _ => pure ()
  if let some (lhsS, rhsS) := splitFirstCI? rest " or an " then
    match parseNounPhrase lhsS, parseNounPhrase ("an " ++ rhsS) with
    | some np1, some np2 => return some (.any #[np1.filter.pred, np2.filter.pred], isBatch)
    | _, _ => pure ()
  if let some (lhsS, rhsS) := splitFirstCI? rest " or " then
    match parseNounPhrase lhsS, parseNounPhrase rhsS with
    | some np1, some np2 => return some (.any #[np1.filter.pred, np2.filter.pred], isBatch)
    | _, _ => pure ()
  return none

@[noinline] private def parsePlayerLedCastTriggerTargetAndNth?
    (who : PlayerFilter) (cSl : LowerSlice) (manaSymColor? : Option Color) (hasXCost : Bool)
    (cardName : String := "") :
    Option AtomicTriggerResult := Id.run do
  let cLow := cSl.low
  if cLow == "this spell" || cLow == "this card" || cLow == "this permanent" then
    return some (.castSpell who (.sameAs .this) (hasXInManaCost := hasXCost), .perOccurrence, .unlimited, #[.stack])
  if let some zStr := cSl.dropPrefixLow? "this spell from anywhere other than " then
    let zClean := (dropPrefixCI? zStr "your ").orElse (fun _ => dropPrefixCI? zStr "their ") |>.getD zStr
    if let some z := parseZoneKind? zClean then
      return some (.castSpell who (.sameAs .this) (notFromZone? := some z) (hasXInManaCost := hasXCost), .perOccurrence, .unlimited, #[.stack])
  if let some zStr := cSl.dropPrefixLow? "this spell from " then
    if let some z := parseZoneKind? zStr then
      return some (.castSpell who (.sameAs .this) (fromZone? := some z) (hasXInManaCost := hasXCost), .perOccurrence, .unlimited, #[.stack])
  if cLow == "enchanted card" then
    return some (.castSpell who (.sameAs .attachedHost), .perOccurrence, .unlimited, #[.battlefield])
  if let some (spellPart, tgtPart0) := cSl.splitFirstLow? " that targets " false then
    let (tgtPart, onlySingle) : String × Bool :=
      match dropPrefixCI? tgtPart0 "only " with
      | some r => (r, true)
      | none => (tgtPart0, false)
    let tgtPartClean :=
      if let some r := dropPrefixCI? tgtPart "a single " then "a " ++ r else tgtPart
    let tgtNorm := cleanClause (replaceCardNameOutsideQuotes tgtPartClean cardName "this permanent")
    let tLow := lower tgtNorm
    let recip? : Option RecipientFilter :=
      if tLow == "an opponent or a creature an opponent controls" then
        some (.playerOrObject .opponent { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .opponent] })
      else if tLow == "this creature" || tLow == "this permanent" || tLow == "this" || isSelfObjectPhrase tLow then
        some (.object { zones := .battlefield, pred := .sameAs .this })
      else if let some pf := parsePlayerFilter? tgtNorm then
        some (.player pf)
      else if let some np := parseNounPhrase tgtNorm then
        some (.object np.filter)
      else none
    let spellPred? : Option ObjectPred :=
      let spLow := lower spellPart
      if spLow == "a spell" || spLow == "spell" then some .anyObject
      else
        let spCore := (dropSuffixCI? spellPart " spell").getD spellPart
        ((parseNounPhrase spCore).orElse fun _ => parseNounPhrase spellPart).map fun np =>
          match np.filter.pred with
          | .isKind .spell => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
          | other => other
    if let (some sp, some recip) := (spellPred?, recip?) then
      return some (.castSpell who sp (targets? := some recip) (manaSymbolColor? := manaSymColor?) (hasXInManaCost := hasXCost) (onlySingleTarget := onlySingle),
        .perOccurrence, .unlimited, #[.battlefield])
  -- `"your/their <ordinal> [<pred>] spell [each turn | during each of your turns | during each opponent's turn]"`
  let turnSplit? : Option (String × Option PlayerFilter) :=
    (cSl.dropSuffixLow? " during each of your turns").map (·, some .you)
    |>.orElse (fun _ => (cSl.dropSuffixLow? " during each opponent's turn").map (·, some .opponent))
    |>.orElse (fun _ => (cSl.dropSuffixLow? " each turn").map (·, none))
    |>.orElse (fun _ => (cSl.dropSuffixLow? " in a turn").map (·, none))
  if let some (coreTurn, duringTurn?) := turnSplit? then
    let afterPoss? := (dropPrefixCI? coreTurn "your ").orElse (fun _ => dropPrefixCI? coreTurn "their ")
    if let some afterPoss := afterPoss? then
      let cws := splitWords afterPoss
      if hcws : cws.size >= 2 then
        if let some ord := parseOrdinalWord? cws[0] then
          let tailW := String.intercalate " " (cws.extract 1 cws.size).toList
          let tailCore := (dropSuffixCI? tailW " spell").getD tailW
          let pred : ObjectPred :=
            if lower tailCore == "spell" || tailCore.isEmpty then .anyObject
            else if lower tailCore == "noncreature" then .not (.hasType .creature)
            else (parseNounPhrase ("a " ++ tailCore)).map (·.filter.pred) |>.getD .anyObject
          return some (.castSpell who pred (nthOfFilter? := some ord) (manaSymbolColor? := manaSymColor?)
            (duringTurnOf? := duringTurn?) (hasXInManaCost := hasXCost),
            .perOccurrence, .unlimited, #[.battlefield])
  return none

@[noinline] private def parsePlayerLedCastTriggerBody?
    (who : PlayerFilter) (castBody0 : String) (cSl0 : LowerSlice)
    (manaSymColor? : Option Color) (hasXCost : Bool) : Option AtomicTriggerResult := Id.run do
  let (castBody0a, otherThanFirst) : String × Bool :=
    match (cSl0.dropSuffixLow? " other than your first spell that turn").orElse
        (fun _ => (cSl0.dropSuffixLow? " other than your first spell this turn").orElse
          (fun _ => (cSl0.dropSuffixLow? " other than their first spell that turn").orElse
            (fun _ => cSl0.dropSuffixLow? " other than their first spell this turn"))) with
    | some pre => (pre, true)
    | none => (castBody0, false)
  let cSl0a := LowerSlice.of castBody0a
  let (castBody0b, reqTgts) : String × Bool :=
    match cSl0a.dropSuffixLow? " with one or more targets" with
    | some pre => (pre, true)
    | none => (castBody0a, false)
  let cSl0b := LowerSlice.of castBody0b
  let (castBody1, onlySingleTgt) : String × Bool :=
    match (cSl0b.dropSuffixLow? " with a single target").orElse
        (fun _ => cSl0b.dropSuffixLow? " that has a single target") with
    | some pre => (pre, true)
    | none => (castBody0b, false)
  let cSl1 := LowerSlice.of castBody1
  let (castBody1b, duringCombat) : String × Bool :=
    match (cSl1.dropSuffixLow? " during combat").orElse
        (fun _ => cSl1.dropSuffixLow? " during the combat phase") with
    | some pre => (pre, true)
    | none => (castBody1, false)
  let peelFromZone (s : String) : String × Option ZoneKind × Option ZoneKind × Bool :=
    let sSl := LowerSlice.of s
    match (sSl.dropSuffixLow? " from anywhere other than your hand").orElse
        (fun _ => sSl.dropSuffixLow? " from anywhere other than their hand") with
    | some pre => (pre, none, some .hand, false)
    | none =>
      match (sSl.dropSuffixLow? " from your hand").orElse
          (fun _ => sSl.dropSuffixLow? " from their hand") with
      | some pre => (pre, some .hand, none, false)
      | none =>
        match sSl.dropSuffixLow? " from your graveyard" with
        | some pre => (pre, some .graveyard, none, true)
        | none =>
          match sSl.dropSuffixLow? " from a graveyard" with
          | some pre => (pre, some .graveyard, none, false)
          | none =>
            match sSl.dropSuffixLow? " from exile" with
            | some pre => (pre, some .exile, none, false)
            | none => (s, none, none, false)
  let (castBody1b', preFromZ?, preNotFromZ?, preFromYourGy) := peelFromZone castBody1b
  let cSl1b' := LowerSlice.of castBody1b'
  let (castBody, duringTurn?) : String × Option PlayerFilter :=
    match (cSl1b'.dropSuffixLow? " during an opponent's turn").orElse
        (fun _ => cSl1b'.dropSuffixLow? " during each opponent's turn") with
    | some pre => (pre, some .opponent)
    | none =>
      match (cSl1b'.dropSuffixLow? " during your turn").orElse
          (fun _ => cSl1b'.dropSuffixLow? " during each of your turns") with
      | some pre => (pre, some .you)
      | none =>
        match (cSl1b'.dropSuffixLow? " during their turn").orElse (fun _ => cSl1b'.dropSuffixLow? " during that player's turn") with
        | some pre => (pre, some .thatPlayer)
        | none => (castBody1b', none)
  let cSl1c := LowerSlice.of castBody
  let (castBody, manaFromSource?) : String × Option ManaSpentPred :=
    match cSl1c.splitLastLow? " using mana produced by " false with
    | some (pre, srcStr) =>
      if isSelfObjectPhrase srcStr || lower (cleanClause srcStr) == "it" then (pre, some .fromSource)
      else (castBody, none)
    | none => (castBody, none)
  let cSl1d := LowerSlice.of castBody
  let (castBody, notOwnedByCaster) : String × Bool :=
    match (cSl1d.dropSuffixLow? " they don't own").orElse
        (fun _ => (cSl1d.dropSuffixLow? " you don't own").orElse
          (fun _ => cSl1d.dropSuffixLow? " that player doesn't own")) with
    | some pre => (pre, true)
    | none => (castBody, false)
  let wrapCombat (p : TriggerPattern) : TriggerPattern :=
    let p1 := match manaFromSource? with
      | some ms =>
        match p with
        | .castSpell c sp fz none pr nth t mc dt hx nfz ost rt no otf =>
          .castSpell c sp fz (some ms) pr nth t mc dt hx nfz ost rt no otf
        | other => other
      | none => p
    if duringCombat then .whenCond p1 (.duringPhase .combat) else p1
  let cSl := LowerSlice.of castBody
  let cLow := cSl.low
  if cLow.contains " spell, " || cLow.contains " spells, " then
    return none
  if cLow == "a spell using teamwork" then
    return some (wrapCombat (.whenCond (.castSpell who .anyObject (fromZone? := preFromZ?) (notFromZone? := preNotFromZ?) (manaSymbolColor? := manaSymColor?) (duringTurnOf? := duringTurn?) (hasXInManaCost := hasXCost) (onlySingleTarget := onlySingleTgt) (requireTargets := reqTgts) (notOwnedByCaster := notOwnedByCaster) (otherThanFirst := otherThanFirst))
      (.castPred (.teamworkPaid .triggerSubject))), .perOccurrence, .unlimited, #[.battlefield])
  if cLow == "a spell" then
    let addPreGy (p : ObjectPred) : ObjectPred := if preFromYourGy then .ownedBy .you else p
    return some (wrapCombat (.castSpell who (addPreGy .anyObject) (fromZone? := preFromZ?) (notFromZone? := preNotFromZ?) (manaSymbolColor? := manaSymColor?) (duringTurnOf? := duringTurn?) (hasXInManaCost := hasXCost) (onlySingleTarget := onlySingleTgt) (requireTargets := reqTgts) (notOwnedByCaster := notOwnedByCaster) (otherThanFirst := otherThanFirst)), .perOccurrence, .unlimited, #[.battlefield])
  if cLow == "a prepare spell" || cLow == "a prepared spell" then
    return some (wrapCombat (.castSpell who .anyObject (fromZone? := preFromZ?) (notFromZone? := preNotFromZ?) (mustBePrepared := true) (manaSymbolColor? := manaSymColor?) (duringTurnOf? := duringTurn?) (hasXInManaCost := hasXCost) (onlySingleTarget := onlySingleTgt) (requireTargets := reqTgts) (notOwnedByCaster := notOwnedByCaster) (otherThanFirst := otherThanFirst)), .perOccurrence, .unlimited, #[.battlefield])
  let (spellCore0, postFromZ?, postNotFromZ?, postFromYourGy) :=
    if preFromZ?.isSome || preNotFromZ?.isSome then (castBody, none, none, false)
    else peelFromZone castBody
  let fromZ? := preFromZ?.orElse fun _ => postFromZ?
  let notFromZ? := preNotFromZ?.orElse fun _ => postNotFromZ?
  let fromYourGy := preFromYourGy || postFromYourGy
  let addYourGy (p : ObjectPred) : ObjectPred :=
    if !fromYourGy then p
    else if p == .anyObject then .ownedBy .you
    else ObjectPred.andAll #[p, .ownedBy .you]
  if lower spellCore0 == "a modal spell" || lower spellCore0 == "modal spell" then
    return some (wrapCombat (.castSpell who (addYourGy (.isKind .modalSpell)) (fromZone? := fromZ?) (manaSymbolColor? := manaSymColor?) (duringTurnOf? := duringTurn?) (hasXInManaCost := hasXCost) (notFromZone? := notFromZ?) (onlySingleTarget := onlySingleTgt) (requireTargets := reqTgts) (notOwnedByCaster := notOwnedByCaster) (otherThanFirst := otherThanFirst)),
      .perOccurrence, .unlimited, #[.battlefield])
  if lower spellCore0 == "a spell" then
    return some (wrapCombat (.castSpell who (addYourGy .anyObject) (fromZone? := fromZ?) (manaSymbolColor? := manaSymColor?) (duringTurnOf? := duringTurn?) (hasXInManaCost := hasXCost) (notFromZone? := notFromZ?) (onlySingleTarget := onlySingleTgt) (requireTargets := reqTgts) (notOwnedByCaster := notOwnedByCaster) (otherThanFirst := otherThanFirst)),
      .perOccurrence, .unlimited, #[.battlefield])
  -- Talion, the Kindly Lord: `"a spell with mana value, power, or toughness equal to the chosen number"`
  if lower spellCore0 == "a spell with mana value, power, or toughness equal to the chosen number" then
    let talionPred : ObjectPred := .any #[
      .stat .manaValue .eq .chosenNumberOnSource false,
      .stat .power .eq .chosenNumberOnSource false,
      .stat .toughness .eq .chosenNumberOnSource false
    ]
    return some (wrapCombat (.castSpell who (addYourGy talionPred) (fromZone? := fromZ?) (manaSymbolColor? := manaSymColor?) (duringTurnOf? := duringTurn?) (hasXInManaCost := hasXCost) (notFromZone? := notFromZ?) (onlySingleTarget := onlySingleTgt) (requireTargets := reqTgts) (notOwnedByCaster := notOwnedByCaster) (otherThanFirst := otherThanFirst)),
      .perOccurrence, .unlimited, #[.battlefield])
  let spellCore := (dropSuffixCI? spellCore0 " spell").getD spellCore0
  if lower spellCore == "a noncreature" then
    return some (wrapCombat (.castSpell who (addYourGy (.not (.hasType .creature))) (fromZone? := fromZ?) (manaSymbolColor? := manaSymColor?) (duringTurnOf? := duringTurn?) (hasXInManaCost := hasXCost) (notFromZone? := notFromZ?) (onlySingleTarget := onlySingleTgt) (requireTargets := reqTgts) (notOwnedByCaster := notOwnedByCaster) (otherThanFirst := otherThanFirst)),
      .perOccurrence, .unlimited, #[.battlefield])
  if lower spellCore == "a permanent" || lower spellCore == "permanent" then
    return some (wrapCombat (.castSpell who (addYourGy (.isKind .permanentCard)) (fromZone? := fromZ?) (manaSymbolColor? := manaSymColor?) (duringTurnOf? := duringTurn?) (hasXInManaCost := hasXCost) (notFromZone? := notFromZ?) (onlySingleTarget := onlySingleTgt) (requireTargets := reqTgts) (notOwnedByCaster := notOwnedByCaster) (otherThanFirst := otherThanFirst)),
      .perOccurrence, .unlimited, #[.battlefield])
  if lower spellCore == "an artifact creature or equipment" || lower spellCore == "artifact creature or equipment" then
    let evPred : ObjectPred := .any #[.all #[.hasType .artifact, .hasType .creature], .hasSubtype (.literal .equipment)]
    return some (wrapCombat (.castSpell who (addYourGy evPred) (fromZone? := fromZ?) (manaSymbolColor? := manaSymColor?) (duringTurnOf? := duringTurn?) (hasXInManaCost := hasXCost) (notFromZone? := notFromZ?) (onlySingleTarget := onlySingleTgt) (requireTargets := reqTgts) (notOwnedByCaster := notOwnedByCaster) (otherThanFirst := otherThanFirst)),
      .perOccurrence, .unlimited, #[.battlefield])
  let (spellCore, reqPermCard) : String × Bool :=
    match dropSuffixCI? spellCore " permanent" with
    | some pre => (pre, true)
    | none => (spellCore, false)
  if let some np := parseNounPhrase spellCore then
    let sp0 := match np.filter.pred with
      | .isKind .spell => .anyObject
      | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
      | other => other
    let sp :=
      if reqPermCard then
        let flat := match sp0 with | .all ps => ps | p => #[p]
        ObjectPred.andAll (rankObjectPreds (flat.push (.isKind .permanentCard)))
      else sp0
    return some (wrapCombat (.castSpell who (addYourGy sp) (fromZone? := fromZ?) (manaSymbolColor? := manaSymColor?) (duringTurnOf? := duringTurn?) (hasXInManaCost := hasXCost) (notFromZone? := notFromZ?) (onlySingleTarget := onlySingleTgt) (requireTargets := reqTgts) (notOwnedByCaster := notOwnedByCaster) (otherThanFirst := otherThanFirst)),
      .perOccurrence, .unlimited, #[.battlefield])
  return none

@[noinline] private def parsePlayerLedCastTrigger?
    (recParse : String → String → Option AtomicTriggerResult)
    (pfx : String) (who : PlayerFilter) (castBody0 cardName : String) :
    Option AtomicTriggerResult := Id.run do
  if let some (cLhs, cRhs) := splitFirstCI? castBody0 " or a spell that targets " then
    let pfxVerb := pfx ++ "cast "
    match recParse (pfxVerb ++ cLhs) cardName,
          recParse (pfxVerb ++ "a spell that targets " ++ cRhs) cardName with
    | some (p1, g1, l1, z1), some (p2, _, _, _) =>
      return some (.or p1 p2, g1, l1, z1)
    | _, _ => pure ()
  if let some (cLhs, cRhs) := splitFirstCI? castBody0 " spell or " then
    let pfxVerb := pfx ++ "cast "
    match recParse (pfxVerb ++ cLhs ++ " spell") cardName,
          recParse (pfxVerb ++ cRhs) cardName with
    | some (.castSpell w1 p1 fz1 ms1 n1 nf1 tg1 hx1 dt1 ost1 msc1 mbp1 rt1 no1 otf1, g1, l1, z1),
      some (.castSpell w2 p2 fz2 ms2 n2 nf2 tg2 hx2 dt2 ost2 msc2 mbp2 rt2 no2 otf2, _, _, _) =>
      if w1 == w2 && fz1 == fz2 && ms1 == ms2 && n1 == n2 && nf1 == nf2 && tg1 == tg2 &&
          hx1 == hx2 && dt1 == dt2 && ost1 == ost2 && msc1 == msc2 && mbp1 == mbp2 && rt1 == rt2 && no1 == no2 && otf1 == otf2 then
        return some (.castSpell w1 (.any #[p1, p2]) fz1 ms1 n1 nf1 tg1 hx1 dt1 ost1 msc1 mbp1 rt1 no1 otf1, g1, l1, z1)
      else
        return some (.or (.castSpell w1 p1 fz1 ms1 n1 nf1 tg1 hx1 dt1 ost1 msc1 mbp1 rt1 no1 otf1)
                         (.castSpell w2 p2 fz2 ms2 n2 nf2 tg2 hx2 dt2 ost2 msc2 mbp2 rt2 no2 otf2), g1, l1, z1)
    | _, _ => pure ()
  let (castBody, manaSymColor?) : String × Option Color :=
    match splitFirstCI? castBody0 " with one or more " with
    | some (preSym, symTail) =>
      if (lower symTail).contains "mana symbol" then
        let col? := (splitWords symTail)[0]?.bind parseColorWord?
        (preSym, col?)
      else (castBody0, none)
    | none => (castBody0, none)
  let (castBody, hasXCost) : String × Bool :=
    match (dropSuffixCI? castBody " with {x} in its mana cost").orElse
        (fun _ => dropSuffixCI? castBody " with a mana cost that contains {x}") with
    | some pre => (pre, true)
    | none => (castBody, false)
  let cSl := LowerSlice.of castBody
  (parsePlayerLedCastTriggerTargetAndNth? who cSl manaSymColor? hasXCost cardName).orElse fun _ =>
    parsePlayerLedCastTriggerBody? who castBody cSl manaSymColor? hasXCost

@[noinline] private def parsePlayerLedExactTrigger? (who : PlayerFilter) (rLow : String) :
    Option AtomicTriggerResult :=
  match rLow with
  | "draw a card" | "draws a card" =>
    some (.drawCard who, .perOccurrence, .unlimited, #[.battlefield])
  | "draw a card during your turn" | "draws a card during your turn" =>
    some (.whenCond (.drawCard who) .isYourTurn, .perOccurrence, .unlimited, #[.battlefield])
  | "draw a card during an opponent's turn" | "draws a card during an opponent's turn" =>
    some (.whenCond (.drawCard who) (.playerPred .activePlayer (.isOpponentOf .you)), .perOccurrence, .unlimited, #[.battlefield])
  | "draw a card during their turn" | "draws a card during their turn" =>
    some (.whenCond (.drawCard who) (.playerPred (.triggerPlayer .actor) .isActivePlayer),
      .perOccurrence, .unlimited, #[.battlefield])
  | "draw a card except the first one they draw in each of their draw steps"
  | "draws a card except the first one they draw in each of their draw steps" =>
    some (.drawCard who (exceptFirstDrawStep := true), .perOccurrence, .unlimited, #[.battlefield])
  | "draw your first or second card each turn" | "draws their first or second card each turn" =>
    some (.or (.drawCard who false (some 1)) (.drawCard who false (some 2)), .perOccurrence, .unlimited, #[.battlefield])
  | "draw your second card each turn" | "draws their second card each turn" =>
    some (.drawCard who, .perOccurrence, .nthEachTurn 2, #[.battlefield])
  | "gain life" | "gains life" =>
    some (.gainLife who, .perOccurrence, .unlimited, #[.battlefield])
  | "gain life for the first time each turn" | "gains life for the first time each turn" =>
    some (.gainLife who, .perOccurrence, .nthEachTurn 1, #[.battlefield])
  | "gain life for the first time during each of your turns" | "gains life for the first time during each of your turns" =>
    some (.whenCond (.gainLife who) .isYourTurn, .perOccurrence, .nthEachTurn 1, #[.battlefield])
  | "gain life during your turn" | "gains life during your turn" =>
    some (.whenCond (.gainLife who) .isYourTurn, .perOccurrence, .unlimited, #[.battlefield])
  | "gain life during their turn" | "gains life during their turn" =>
    some (.whenCond (.gainLife who) (.playerPred (.triggerPlayer .actor) .isActivePlayer),
      .perOccurrence, .unlimited, #[.battlefield])
  | "gain or lose life" | "gains or loses life" =>
    some (.or (.gainLife who) (.loseLife who), .perOccurrence, .unlimited, #[.battlefield])
  | "gain or lose life during your turn" | "gains or loses life during your turn" =>
    some (.whenCond (.or (.gainLife who) (.loseLife who)) .isYourTurn, .perOccurrence, .unlimited, #[.battlefield])
  | "lose life" | "loses life" =>
    some (.loseLife who, .perOccurrence, .unlimited, #[.battlefield])
  | "lose life during your turn" | "loses life during your turn" =>
    some (.whenCond (.loseLife who) .isYourTurn, .perOccurrence, .unlimited, #[.battlefield])
  | "lose life for the first time each turn" | "loses life for the first time each turn" =>
    some (.loseLife who, .perOccurrence, .nthEachTurn 1, #[.battlefield])
  | "lose life for the first time during each of their turns" | "loses life for the first time during each of their turns" =>
    some (.loseLife who none none true true, .perOccurrence, .unlimited, #[.battlefield])
  | "lose life during their turn" | "loses life during their turn" =>
    some (.loseLife who none none true false, .perOccurrence, .unlimited, #[.battlefield])
  | "discard this card" | "discard this permanent" =>
    some (.discard who (.sameAs .this), .perOccurrence, .unlimited, #[.hand])
  | "cycle this card" | "cycle this permanent" =>
    some (.discard who (.sameAs .this) (mustBeCycle := true), .perOccurrence, .unlimited, #[.hand])
  | "cycle another card" | "cycles another card" =>
    some (.discard who (.otherThan .this) (mustBeCycle := true), .perOccurrence, .unlimited, #[.battlefield])
  | "cycle a card" | "cycles a card" =>
    some (.discard who .anyObject (mustBeCycle := true), .perOccurrence, .unlimited, #[.battlefield])
  | "cast or cycle this card" | "cast or cycle this permanent" | "cast or cycle this creature"
  | "casts or cycles this card" | "casts or cycles this permanent" | "casts or cycles this creature" =>
    some (.or (.castSpell who (.sameAs .this)) (.discard who (.sameAs .this) (mustBeCycle := true)),
      .perOccurrence, .unlimited, #[.stack, .hand])
  | "get one or more {e}" | "gets one or more {e}" =>
    some (.getPlayerCounters who .energy, .oncePerBatch, .unlimited, #[.battlefield])
  | "get one or more {e} during your turn" | "gets one or more {e} during your turn" =>
    some (.whenCond (.getPlayerCounters who .energy) .isYourTurn, .oncePerBatch, .unlimited, #[.battlefield])
  | "discard a card" | "discards a card" =>
    some (.discard who .anyObject, .perOccurrence, .unlimited, #[.battlefield])
  | "discard one or more cards" | "discards one or more cards" =>
    some (.discard who .anyObject, .oncePerBatch, .unlimited, #[.battlefield])
  | "discard one or more nonland cards for the first time each turn"
  | "discards one or more nonland cards for the first time each turn" =>
    some (.discard who (.not (.hasType .land)), .oncePerBatch, .nthEachTurn 1, #[.battlefield])
  | "mill a card" | "mills a card" =>
    some (.zoneChange .anyObject .library .graveyard (some .mill) (some who), .perOccurrence, .unlimited, #[.battlefield])
  | "mill one or more cards" | "mills one or more cards" =>
    some (.zoneChange .anyObject .library .graveyard (some .mill) (some who), .oncePerBatch, .unlimited, #[.battlefield])
  | "mill a nonland card" | "mills a nonland card" =>
    some (.zoneChange (.not (.hasType .land)) .library .graveyard (some .mill) (some who), .perOccurrence, .unlimited, #[.battlefield])
  | "mill one or more nonland cards" | "mills one or more nonland cards" =>
    some (.zoneChange (.not (.hasType .land)) .library .graveyard (some .mill) (some who), .oncePerBatch, .unlimited, #[.battlefield])
  | "roll a die" | "rolls a die" =>
    some (.rollDie who 1, .perOccurrence, .unlimited, #[.battlefield])
  | "discard one or more cards at random, select one or more targets at random, choose one or more modes at random, flip one or more coins, or roll one or more dice"
  | "discards one or more cards at random, selects one or more targets at random, chooses one or more modes at random, flips one or more coins, or rolls one or more dice" =>
    some (.playerAction who .randomAction, .perOccurrence, .unlimited, #[.battlefield])
  | "scry" | "scries" =>
    some (.playerAction who .scry, .perOccurrence, .unlimited, #[.battlefield])
  | "choose to put one or more cards on the bottom of your library while scrying"
  | "chooses to put one or more cards on the bottom of their library while scrying"
  | "put one or more cards on the bottom of your library while scrying"
  | "puts one or more cards on the bottom of their library while scrying" =>
    some (.playerAction who .scryToBottom, .perOccurrence, .unlimited, #[.battlefield])
  | "surveil for the first time each turn" | "surveils for the first time each turn" =>
    some (.playerAction who .surveil false true, .perOccurrence, .unlimited, #[.battlefield])
  | "surveil" | "surveils" =>
    some (.playerAction who .surveil, .perOccurrence, .unlimited, #[.battlefield])
  | "investigate for the first time each turn" | "investigates for the first time each turn" =>
    some (.playerAction who .investigate false true, .perOccurrence, .unlimited, #[.battlefield])
  | "investigate" | "investigates" =>
    some (.playerAction who .investigate, .perOccurrence, .unlimited, #[.battlefield])
  | "win a clash" | "wins a clash" =>
    some (.playerAction who .winClash, .perOccurrence, .unlimited, #[.battlefield])
  | "scry or surveil" | "scries or surveils" =>
    some (.or (.playerAction who .scry) (.playerAction who .surveil),
      .perOccurrence, .unlimited, #[.battlefield])
  | "proliferate" | "proliferates" =>
    some (.playerAction who .proliferate, .perOccurrence, .unlimited, #[.battlefield])
  | "time travel" | "time travels" =>
    some (.playerAction who .timeTravel, .perOccurrence, .unlimited, #[.battlefield])
  | "face a dilemma" | "faces a dilemma" =>
    some (.playerAction who .faceDilemma, .perOccurrence, .unlimited, #[.battlefield])
  | "lose the game" | "loses the game" =>
    some (.playerAction who .losesGame, .perOccurrence, .unlimited, #[.battlefield])
  | "search their library" | "searches their library" | "search your library" | "searches your library" =>
    some (.playerAction who .searchOwnLibrary, .perOccurrence, .unlimited, #[.battlefield])
  | "commit a crime" | "commits a crime" =>
    some (.playerAction who .commitCrime, .perOccurrence, .unlimited, #[.battlefield])
  | "commit a crime during your turn" | "commits a crime during your turn" =>
    some (.playerAction who .commitCrime true, .perOccurrence, .unlimited, #[.battlefield])
  | "become the monarch" | "becomes the monarch" =>
    some (.playerAction who .becomesMonarch, .perOccurrence, .unlimited, #[.battlefield])
  | "win a coin flip" | "wins a coin flip" =>
    some (.playerAction who .winCoinFlip, .perOccurrence, .unlimited, #[.battlefield])
  | "waterbend, earthbend, firebend, or airbend" | "waterbends, earthbends, firebends, or airbends" =>
    some (.bend who #[.waterbend, .earthbend, .firebend, .airbend], .perOccurrence, .unlimited, #[.battlefield])
  | "waterbend" | "waterbends" =>
    some (.bend who #[.waterbend], .perOccurrence, .unlimited, #[.battlefield])
  | "earthbend" | "earthbends" =>
    some (.bend who #[.earthbend], .perOccurrence, .unlimited, #[.battlefield])
  | "firebend" | "firebends" =>
    some (.bend who #[.firebend], .perOccurrence, .unlimited, #[.battlefield])
  | "airbend" | "airbends" =>
    some (.bend who #[.airbend], .perOccurrence, .unlimited, #[.battlefield])
  | "activate a loyalty ability" | "activates a loyalty ability" =>
    some (.activateAbility who .anyObject (.loyalty 0), .perOccurrence, .unlimited, #[.battlefield])
  | "activate a power-up ability" | "activates a power-up ability" =>
    some (.activateAbility who .anyObject .powerUp, .perOccurrence, .unlimited, #[.battlefield])
  | "activate an exhaust ability that isn't a mana ability"
  | "activates an exhaust ability that isn't a mana ability" =>
    some (.activateAbility who .anyObject .exhaustNonMana, .perOccurrence, .unlimited, #[.battlefield])
  | "activate an exhaust ability" | "activates an exhaust ability" =>
    some (.activateAbility who .anyObject .exhaust, .perOccurrence, .unlimited, #[.battlefield])
  | "activate an ability with {x} in its activation cost that isn't a mana ability"
  | "activates an ability with {x} in its activation cost that isn't a mana ability" =>
    some (.activateAbility who .anyObject .nonMana true, .perOccurrence, .unlimited, #[.battlefield])
  | "activate an ability with {x} in its activation cost"
  | "activates an ability with {x} in its activation cost" =>
    some (.activateAbility who .anyObject .any true, .perOccurrence, .unlimited, #[.battlefield])
  | "activate an ability of a permanent that isn't a mana ability"
  | "activates an ability of a permanent that isn't a mana ability" =>
    some (.activateAbility who .anyObject .nonMana false true, .perOccurrence, .unlimited, #[.battlefield])
  | "activate an ability that isn't a mana ability"
  | "activates an ability that isn't a mana ability" =>
    some (.activateAbility who .anyObject .nonMana false false, .perOccurrence, .unlimited, #[.battlefield])
  | "activate an ability that targets a creature or player"
  | "activates an ability that targets a creature or player"
  | "activate an ability that targets a creature or a player"
  | "activates an ability that targets a creature or a player"
  | "activate an ability that targets a player or creature"
  | "activates an ability that targets a player or creature"
  | "activate an ability that targets a player or a creature"
  | "activates an ability that targets a player or a creature" =>
    some (.activateAbility who .anyObject .any false false none
      (some (.playerOrObject .any { zones := .battlefield, pred := .hasType .creature })),
      .perOccurrence, .unlimited, #[.battlefield])
  | "activate an ability" | "activates an ability" =>
    some (.activateAbility who .anyObject .any false, .perOccurrence, .unlimited, #[.battlefield])
  | "tap a permanent for mana" | "taps a permanent for mana" =>
    some (.activateAbility who .anyObject .manaAbility, .perOccurrence, .unlimited, #[.battlefield])
  | "attack" | "attacks" =>
    some (.attacks (.all #[.hasType .creature, .controlledBy who]),
      .oncePerBatch, .unlimited, #[.battlefield])
  | "attacks you" =>
    if who == .any then
      some (.attacks (.hasType .creature) (.player .you), .oncePerBatch, .unlimited, #[.battlefield])
    else none
  | "attack for the first time each turn" | "attacks for the first time each turn" =>
    some (.attacks (.all #[.hasType .creature, .controlledBy who]) (firstTimeEachTurn := true),
      .oncePerBatch, .unlimited, #[.battlefield])
  | "play a land" | "plays a land" =>
    some (.playLand who, .perOccurrence, .unlimited, #[.battlefield])
  | "unlock this door" =>
    if who == .you then some (.unlockThisDoor, .perOccurrence, .unlimited, #[.battlefield]) else none
  | "fully unlock a room" | "fully unlocks a room" =>
    some (.fullyUnlockRoom who, .perOccurrence, .unlimited, #[.battlefield])
  | "manifest dread" | "manifests dread" =>
    some (.playerAction who .manifestDread, .perOccurrence, .unlimited, #[.battlefield])
  | "forage" | "forages" =>
    some (.playerAction who .forage, .perOccurrence, .unlimited, #[.battlefield])
  | "give a gift" | "gives a gift" =>
    some (.playerAction who .giveGift, .perOccurrence, .unlimited, #[.battlefield])
  | "collect evidence" | "collects evidence" =>
    some (.playerAction who .collectEvidence, .perOccurrence, .unlimited, #[.battlefield])
  | "discover" | "discovers" =>
    some (.playerAction who .discover, .perOccurrence, .unlimited, #[.battlefield])
  | "untap one or more permanents during your untap step" =>
    some (.becomesUntapped (.controlledBy who) true, .oncePerBatch, .unlimited, #[.battlefield])
  | "solve a case" | "solves a case" =>
    some (.becomesDesignation (.all #[.hasSubtype (.literal .«case»), .controlledBy who]) .solved, .perOccurrence, .unlimited, #[.battlefield])
  | _ => none

@[noinline] private def parsePlayerLedDrawDiscardCopyPlayTrigger? (who : PlayerFilter)
    (rSl : LowerSlice) : Option AtomicTriggerResult := Id.run do
  if let some drawStr := (rSl.dropPrefixLow? "draw ").orElse (fun _ => rSl.dropPrefixLow? "draws ") then
    if let some coreTurn := (dropSuffixCI? drawStr " in a turn").orElse (fun _ => dropSuffixCI? drawStr " each turn") then
      if let some afterPoss := (dropPrefixCI? coreTurn "your ").orElse (fun _ => dropPrefixCI? coreTurn "their ") then
        if let some ordStr := dropSuffixCI? afterPoss " card" then
          if let some ord := parseOrdinalWord? ordStr then
            return some (.drawCard who false (some ord), .perOccurrence, .unlimited, #[.battlefield])
  if let some discStr := (rSl.dropPrefixLow? "discard ").orElse
      (fun _ => (rSl.dropPrefixLow? "discards ").orElse
      (fun _ => (rSl.dropPrefixLow? "cycle or discard ").orElse
      (fun _ => rSl.dropPrefixLow? "cycles or discards "))) then
    let dClean := (dropSuffixCI? discStr " cards").orElse (fun _ => dropSuffixCI? discStr " card") |>.getD discStr
    let dLow := lower dClean
    if dLow == "another" || dLow == "another card" then
      return some (.discard who (.otherThan .this), .perOccurrence, .unlimited, #[.battlefield])
    let (dBody, isBatch) :=
      match dropPrefixCI? dClean "one or more " with
      | some r => (r, true)
      | none => (dClean, false)
    if let some np := parseNounPhrase (dBody ++ " card") then
      let pred := match np.filter.pred with
        | .isKind .card => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
        | other => other
      return some (.discard who pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  if let some copyBody := (rSl.dropPrefixLow? "copy ").orElse (fun _ => rSl.dropPrefixLow? "copies ") then
    let cCore := (dropSuffixCI? copyBody " spell").getD copyBody
    if lower cCore == "a" || lower copyBody == "a spell" then
      return some (.copySpell who .anyObject, .perOccurrence, .unlimited, #[.battlefield])
    if let some np := parseNounPhrase cCore then
      let sp := match np.filter.pred with
        | .isKind .spell => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
        | other => other
      return some (.copySpell who sp, .perOccurrence, .unlimited, #[.battlefield])
  if let some playLandRest := (rSl.dropPrefixLow? "play a land ").orElse
      (fun _ => rSl.dropPrefixLow? "plays a land ") then
    let plLow := lower (cleanClause playLandRest)
    if plLow == "from anywhere other than your hand" || plLow == "from anywhere other than their hand" then
      return some (.playLand who (.hasType .land) none (some .hand), .perOccurrence, .unlimited, #[.battlefield])
    if let some zStr := dropPrefixCI? playLandRest "from " then
      if let some z := parseZoneKind? zStr then
        return some (.playLand who (.hasType .land) (some z) none, .perOccurrence, .unlimited, #[.battlefield])
  if let some playStr := (rSl.dropPrefixLow? "play a card from ").orElse
      (fun _ => rSl.dropPrefixLow? "plays a card from ") then
    if let some z := parseZoneKind? playStr then
      let pat := TriggerPattern.or
        (.castSpell who .anyObject (fromZone? := some z))
        (.zoneChange (.hasType .land) (.ofZone z) (.ofZone .battlefield) (some .playLand) (some who))
      return some (pat, .perOccurrence, .unlimited, #[.battlefield])
  return none

@[noinline] private def parsePlayerLedBoardManaTrigger? (who : PlayerFilter)
    (rSl : LowerSlice) (cardName : String) : Option AtomicTriggerResult := Id.run do
  if let some nStr := (rSl.dropPrefixLow? "expend ").orElse (fun _ => rSl.dropPrefixLow? "expends ") then
    if let some n := parseNatWord? nStr then
      return some (.playerAction who (.expend n), .perOccurrence, .unlimited, #[.battlefield])
  if let some turnRest := (rSl.dropPrefixLow? "turn ").orElse (fun _ => rSl.dropPrefixLow? "turns ") then
    if let some subjStr := dropSuffixCI? turnRest " face up" then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.turnedFaceUp pred (some who), if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  if let some exStr0 := (rSl.dropPrefixLow? "exert ").orElse (fun _ => rSl.dropPrefixLow? "exerts ") then
    let (exStr, asItAttacksOnly) :=
      match dropSuffixCI? exStr0 " as it attacks" with
      | some pre => (pre, true)
      | none => (exStr0, false)
    if let some (pred, isBatch) := parseTriggerSubjectPred? exStr cardName then
      return some (.exerts pred who asItAttacksOnly, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  if let some sacStr0 := (rSl.dropPrefixLow? "sacrifice ").orElse (fun _ => rSl.dropPrefixLow? "sacrifices ") then
    let (sacStr, yourTurnOnly) :=
      match dropSuffixCI? sacStr0 " during your turn" with
      | some pre => (pre, true)
      | none => (sacStr0, false)
    if let some (pred, isBatch) := parseTriggerSubjectPred? sacStr cardName then
      let pat := if yourTurnOnly then TriggerPattern.whenCond (.sacrifice who pred) .isYourTurn else .sacrifice who pred
      return some (pat, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  if let some tokStr0 := (rSl.dropPrefixLow? "create or sacrifice ").orElse
      (fun _ => rSl.dropPrefixLow? "creates or sacrifices ") then
    let tLow := lower tokStr0
    if tLow == "a token" || tLow == "one or more tokens" then
      let grp := if tLow == "one or more tokens" then BatchGrouping.oncePerBatch else .perOccurrence
      return some (.or (.createTokens who .anyObject) (.sacrifice who (.isToken true)), grp, .unlimited, #[.battlefield])
  if let some tokStr := (rSl.dropPrefixLow? "create ").orElse (fun _ => rSl.dropPrefixLow? "creates ") then
    let tLow := lower tokStr
    if tLow == "a token" then
      return some (.createTokens who .anyObject, .perOccurrence, .unlimited, #[.battlefield])
    if tLow == "one or more tokens" then
      return some (.createTokens who .anyObject, .oncePerBatch, .unlimited, #[.battlefield])
    let tokCore := ((dropSuffixCI? tokStr " tokens").orElse fun _ => dropSuffixCI? tokStr " token") |>.getD tokStr
    if let some (pred, isBatch) := parseTriggerSubjectPred? tokCore cardName then
      return some (.createTokens who pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  if let some tapBody := (rSl.dropPrefixLow? "tap ").orElse (fun _ => rSl.dropPrefixLow? "taps ") then
    if let some permStr := dropSuffixCI? tapBody " for mana" then
      if let some (pred, _) := parseTriggerSubjectPred? permStr cardName then
        let fullPred :=
          if (lower permStr).contains "control" || who == .any || pred == .sameAs .attachedHost then pred
          else ObjectPred.andAll #[pred, .controlledBy who]
        return some (.activateAbility who fullPred (.tappedForMana none), .perOccurrence, .unlimited, #[.battlefield])
    if let some (permStr, symStr) := splitFirstCI? tapBody " for " then
      if let some mt := parseSingleManaType? symStr then
        let permLow := lower permStr
        if permLow == "a permanent" || permLow == "any permanent" then
          return some (.activateAbility who .anyObject (.tappedForMana (some mt)),
            .perOccurrence, .unlimited, #[.battlefield])
        if let some (pred, _) := parseTriggerSubjectPred? permStr cardName then
          let fullPred :=
            if permLow.contains "control" || who == .any || pred == .sameAs .attachedHost then pred
            else ObjectPred.andAll #[pred, .controlledBy who]
          return some (.activateAbility who fullPred (.tappedForMana (some mt)),
            .perOccurrence, .unlimited, #[.battlefield])
  if let some gcRest := (rSl.dropPrefixLow? "gains control of ").orElse (fun _ => rSl.dropPrefixLow? "gain control of ") then
    if let some subjStr := dropSuffixCI? gcRest " from you" then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.controlLost pred .you (some who), if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  if let some lcRest := (rSl.dropPrefixLow? "lose control of ").orElse (fun _ => rSl.dropPrefixLow? "loses control of ") then
    if let some (pred, isBatch) := parseTriggerSubjectPred? lcRest cardName then
      return some (.controlLost pred who none, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  if let some srcStr := (rSl.dropPrefixLow? "activate a mana ability of ").orElse
      (fun _ => rSl.dropPrefixLow? "activates a mana ability of ") then
    if let some (pred, _) := parseTriggerSubjectPred? srcStr cardName then
      return some (.activateAbility who pred .manaAbility, .perOccurrence, .unlimited, #[.battlefield])
  if let some srcStr := (rSl.dropPrefixLow? "activate a loyalty ability of ").orElse
      (fun _ => rSl.dropPrefixLow? "activates a loyalty ability of ") then
    if let some (pred, _) := parseTriggerSubjectPred? srcStr cardName then
      return some (.activateAbility who pred (.loyalty 0), .perOccurrence, .unlimited, #[.battlefield])
  if let some tgtRest0 := (rSl.dropPrefixLow? "activate an ability that targets ").orElse
      (fun _ => rSl.dropPrefixLow? "activates an ability that targets ") then
    let (tgtRest, onlySingle) : String × Bool :=
      match dropPrefixCI? tgtRest0 "only " with
      | some r => (r, true)
      | none => (tgtRest0, false)
    let tgtNorm := cleanClause (replaceCardNameOutsideQuotes tgtRest cardName "this permanent")
    let tLow := lower tgtNorm
    let recip? : Option RecipientFilter :=
      if isSelfObjectPhrase tLow then
        some (.object { zones := .battlefield, pred := .sameAs .this })
      else if let some pf := parsePlayerFilter? tgtNorm then
        some (.player pf)
      else if let some np := parseNounPhrase tgtNorm then
        some (.object np.filter)
      else none
    if let some recip := recip? then
      return some (.activateAbility who .anyObject .any false false none (some recip) onlySingle,
        .perOccurrence, .unlimited, #[.battlefield])
  if let some srcStr00 := (rSl.dropPrefixLow? "activate an ability of ").orElse
      (fun _ => rSl.dropPrefixLow? "activates an ability of ") then
    let (srcStr0, actKind) : String × ActivatedTriggerKind :=
      match dropSuffixCI? srcStr00 " that isn't a mana ability" with
      | some pre => (pre, .nonMana)
      | none => (srcStr00, .any)
    let (srcStr, fz?, inYourGy, permOnly) : String × Option ZoneKind × Bool × Bool :=
      match dropSuffixCI? srcStr0 " in your graveyard" with
      | some pre => (pre, some .graveyard, true, false)
      | none =>
        match dropSuffixCI? srcStr0 " in a graveyard" with
        | some pre => (pre, some .graveyard, false, false)
        | none =>
          match dropSuffixCI? srcStr0 " in exile" with
          | some pre => (pre, some .exile, false, false)
          | none =>
            match dropSuffixCI? srcStr0 " in your hand" with
            | some pre => (pre, some .hand, false, false)
            | none =>
              match dropSuffixCI? srcStr0 " on the battlefield" with
              | some pre => (pre, none, false, true)
              | none => (srcStr0, none, false, false)
    let pred? : Option ObjectPred :=
      if let some preOfThat := dropSuffixCI? srcStr " of that type" then
        (parseTriggerSubjectPred? preOfThat cardName).map fun (p, _) =>
          let flat := match p with | .all ps => ps | q => #[q]
          ObjectPred.andAll (rankObjectPreds (flat.push (.hasSubtype (.fromStep ⟨0⟩))))
      else match parseTriggerSubjectPred? srcStr cardName with
      | some (pred, _) => some pred
      | none =>
        let items := splitTopLevelList srcStr
        if items.size >= 2 then
          let parsed := items.filterMap fun it =>
            let cleanIt := ((dropPrefixCI? (cleanClause it) "an ").orElse fun _ => dropPrefixCI? (cleanClause it) "a ") |>.getD (cleanClause it)
            if let some ct := CardType.ofOracle? (lower cleanIt) then some (.hasType ct)
            else (parseNounPhrase ("a " ++ cleanIt)).map (·.filter.pred)
          if parsed.size == items.size then some (.any parsed) else none
        else none
    if let some pred := pred? then
      let fullPred := if inYourGy then ObjectPred.andAll #[pred, .ownedBy .you] else pred
      -- CR 109.2: a permanent-type description without "card", "source", "spell",
      -- "scheme", "emblem", or an explicit zone phrase refers to a permanent on
      -- the battlefield (e.g. Runic Armasaur, Elrond, Avalanche of Sector 7).
      let effPermOnly : Bool :=
        if fz?.isSome || permOnly then permOnly
        else
          let ws := (splitWords (lower (cleanClause srcStr))).map cleanClause
          !(ws.any fun w =>
            w == "card" || w == "cards" || w == "source" || w == "sources" ||
            w == "spell" || w == "spells" || w == "scheme" || w == "schemes" ||
            w == "emblem" || w == "emblems")
      return some (.activateAbility who fullPred actKind (permanentOnly := effPermOnly) (fromZone? := fz?), .perOccurrence, .unlimited, #[.battlefield])
  return none

@[noinline] private def parsePlayerLedAttackCounterTrigger? (who : PlayerFilter)
    (rSl : LowerSlice) (cardName : String) : Option AtomicTriggerResult := Id.run do
  if let some tapRest := (rSl.dropPrefixLow? "tap ").orElse (fun _ => rSl.dropPrefixLow? "taps ") then
    let (tapCore, isBatch) : String × Bool :=
      match dropPrefixCI? tapRest "one or more untapped " with
      | some rest => (rest, true)
      | none =>
        match (dropPrefixCI? tapRest "an untapped ").orElse (fun _ => dropPrefixCI? tapRest "a tapped ") with
        | some rest => (rest, false)
        | none => ("", false)
    if !tapCore.isEmpty then
      if let some np := parseNounPhrase tapCore then
        let grp := if isBatch then BatchGrouping.oncePerBatch else .perOccurrence
        return some (.becomesTapped np.filter.pred false false none (some who), grp, .unlimited, #[.battlefield])
  if let some atkRest0 := (rSl.dropPrefixLow? "attack with ").orElse (fun _ => rSl.dropPrefixLow? "attacks with ") then
    let (atkRest, firstTimeLimit) : String × TriggerLimit :=
      match dropSuffixCI? atkRest0 " for the first time each turn" with
      | some pre => (pre, .onceEachTurn)
      | none => (atkRest0, .unlimited)
    for selfAndAnother in #[
        "this permanent and another ",
        "this creature and another ",
        "this and another "
      ] do
      if let some otherStr := dropPrefixCI? atkRest selfAndAnother then
        if let some np := parseNounPhrase otherStr then
          let fullPred := match np.filter.pred with
            | .all ps => ObjectPred.andAll (rankObjectPreds (ps.push (.controlledBy who)))
            | p => ObjectPred.andAll (rankObjectPreds #[p, .controlledBy who])
          return some (.attacks fullPred .any false 2 none true, .oncePerBatch, firstTimeLimit, #[.battlefield])
    if let some exactRest := dropPrefixCI? atkRest "exactly " then
      let ws := splitWords exactRest
      if hws : ws.size >= 2 then
        if let some k := parseNatWord? ws[0] then
          let nounRest := String.intercalate " " (ws.extract 1 ws.size).toList
          if lower nounRest == "creature" || lower nounRest == "creatures" then
            return some (.attacks (.all #[.hasType .creature, .controlledBy who]) .any false 1 none false (some k),
              .oncePerBatch, firstTimeLimit, #[.battlefield])
    if let some (_, powPart) := splitFirstCI? atkRest " with total power " then
      if let some nStr := dropSuffixCI? powPart " or greater" then
        if let some n := parseNatWord? nStr then
          return some (.attacks (.all #[.hasType .creature, .controlledBy who]) .any false 1 (some (Int.ofNat n)),
            .oncePerBatch, firstTimeLimit, #[.battlefield])
    let (atkRest1, minN) : String × Nat :=
      match splitFirstCI? atkRest " or more " with
      | some (nStr, restS) =>
        match parseNatWord? nStr with
        | some n => (restS, n)
        | none => (atkRest, 1)
      | none => (atkRest, 1)
    if let some (pred, _) := parseTriggerSubjectPred? atkRest1 cardName then
      let fullPred :=
        if pred == .all #[.isCommander, .ownedBy .you] then pred
        else
          match pred with
          | .all ps => ObjectPred.andAll (rankObjectPreds (ps.push (.controlledBy who)))
          | p => ObjectPred.andAll (rankObjectPreds #[p, .controlledBy who])
      return some (.attacks fullPred .any false minN, .oncePerBatch, firstTimeLimit, #[.battlefield])
  if let some atkTgtRest := (rSl.dropPrefixLow? "attack ").orElse (fun _ => rSl.dropPrefixLow? "attacks ") then
    if let some (tgtStr, withRest) := splitFirstCI? atkTgtRest " with " then
      if let some tgtPf := parsePlayerFilter? tgtStr then
        let (restS, minN) : String × Nat :=
          match splitFirstCI? withRest " or more " with
          | some (nStr, rs) =>
            match parseNatWord? nStr with
            | some n => (rs, n)
            | none => (withRest, 1)
          | none => (withRest, 1)
        if let some (pred, _) := parseTriggerSubjectPred? restS cardName then
          let fullPred := match pred with
            | .all ps => ObjectPred.andAll (rankObjectPreds (ps.push (.controlledBy who)))
            | p => ObjectPred.andAll (rankObjectPreds #[p, .controlledBy who])
          return some (.attacks fullPred (.player tgtPf) false minN, .perPlayerInBatch, .unlimited, #[.battlefield])
    if let some tgtPf := parsePlayerFilter? atkTgtRest then
      return some (.attacks (.all #[.hasType .creature, .controlledBy who]) (.player tgtPf),
        .perPlayerInBatch, .unlimited, #[.battlefield])
    let atkTgtLow := lower (cleanClause atkTgtRest)
    if atkTgtLow == "one of your opponents" then
      return some (.attacks (.all #[.hasType .creature, .controlledBy who]) (.player .opponent),
        .perPlayerInBatch, .unlimited, #[.battlefield])
    if atkTgtLow == "enchanted opponent or a planeswalker they control" ||
        atkTgtLow == "enchanted player or a planeswalker they control" then
      return some (.attacks (.all #[.hasType .creature, .controlledBy who]) (.playerOrPlaneswalker (.ofExpr .enchantedPlayer)),
        .oncePerBatch, .unlimited, #[.battlefield])
    if atkTgtLow == "you or a planeswalker you control" ||
        atkTgtLow == "you and/or one or more planeswalkers you control" ||
        atkTgtLow == "you and/or a planeswalker you control" then
      return some (.attacks (.all #[.hasType .creature, .controlledBy who]) (.playerOrPlaneswalker .you),
        .oncePerBatch, .unlimited, #[.battlefield])
    if atkTgtLow == "an opponent or a planeswalker they control" then
      return some (.attacks (.all #[.hasType .creature, .controlledBy who]) (.playerOrPlaneswalker .opponent),
        .perPlayerInBatch, .unlimited, #[.battlefield])
  if rSl.low == "attack" || rSl.low == "attacks" then
    return some (.attacks (.all #[.hasType .creature, .controlledBy who]) .any,
      .oncePerBatch, .unlimited, #[.battlefield])
  if let some rollTail := (rSl.dropPrefixLow? "roll a ").orElse (fun _ => rSl.dropPrefixLow? "rolls a ") then
    if let some nStr := dropSuffixCI? rollTail " or higher" then
      if let some n := parseNatWord? nStr then
        return some (.rollDie who n, .perOccurrence, .unlimited, #[.battlefield])
  if let some putRest := (rSl.dropPrefixLow? "put ").orElse (fun _ => rSl.dropPrefixLow? "puts ") then
    if let some (ctrPart, subjPart) := splitFirstCI? putRest " on " then
      let ctrLow := lower ctrPart
      let isBatch := ctrLow.startsWith "one or more "
      let ctrWords := (splitWords ctrLow).toList
      let strippedWords :=
        match ctrWords with
        | "one" :: "or" :: "more" :: ws => ws
        | "a" :: ws | "an" :: ws => ws
        | ws => ws
      let kind? : Option CounterKind := (CounterKind.ofPrefix strippedWords).map (·.1)
      let subjLow := lower (cleanClause subjPart)
      if subjLow == "a permanent or player" || subjLow == "a permanent or a player" then
        return some (.putCounters (some who) kind? .anyObject true,
          if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
      if let some (pred, subjBatch) := parseTriggerSubjectPred? subjPart cardName then
        let grp := if subjBatch then BatchGrouping.oncePerBatch else if isBatch then .perSourceInBatch else .perOccurrence
        return some (.putCounters (some who) kind? pred false, grp, .unlimited, #[.battlefield])
  if let some remRest := (rSl.dropPrefixLow? "remove ").orElse (fun _ => rSl.dropPrefixLow? "removes ") then
    if let some (ctrPart, subjPart0) := splitFirstCI? remRest " from " then
      let (subjPart, whileExiled) : String × Bool :=
        match (dropSuffixCI? subjPart0 " while it's exiled").orElse (fun _ => dropSuffixCI? subjPart0 " while it is exiled") with
        | some pre => (pre, true)
        | none => (subjPart0, false)
      let ctrLow := lower ctrPart
      let isBatch := ctrLow.startsWith "one or more "
      let ctrWords := (splitWords ctrLow).toList
      let strippedWords :=
        match ctrWords with
        | "one" :: "or" :: "more" :: ws => ws
        | "a" :: ws | "an" :: ws => ws
        | ws => ws
      let kind? : Option CounterKind := (CounterKind.ofPrefix strippedWords).map (·.1)
      if let some (pred, subjBatch) := parseTriggerSubjectPred? subjPart cardName then
        let grp := if subjBatch then BatchGrouping.oncePerBatch else if isBatch then .perSourceInBatch else .perOccurrence
        let zs : Array ZoneKind := if whileExiled then #[.exile] else #[.battlefield]
        return some (.counterRemoved (some who) kind? pred, grp, .unlimited, zs)
  return none

@[noinline] private def parsePlayerLedVerbTrigger? (who : PlayerFilter)
    (rSl : LowerSlice) (cardName : String) : Option AtomicTriggerResult :=
  (parsePlayerLedDrawDiscardCopyPlayTrigger? who rSl).orElse fun _ =>
  (parsePlayerLedBoardManaTrigger? who rSl cardName).orElse fun _ =>
  parsePlayerLedAttackCounterTrigger? who rSl cardName

@[noinline] def parsePlayerLedTrigger?
    (recParse : String → String → Option AtomicTriggerResult)
    (sl : LowerSlice) (cardName : String) : Option AtomicTriggerResult := Id.run do
  if sl.low == "players finish voting" then
    return some (.playerAction .any .finishVoting, .perOccurrence, .unlimited, #[.battlefield])
  if let some rest := sl.dropPrefixLow? "one or more opponents " then
    let rSl := LowerSlice.of rest
    if rSl.low == "lose life" then
      return some (.loseLife .opponent, .oncePerBatch, .unlimited, #[.battlefield])
    if let some nRest := (rSl.dropPrefixLow? "each lose exactly ").orElse (fun _ => rSl.dropPrefixLow? "lose exactly ") then
      if let some nStr := dropSuffixCI? nRest " life" then
        if let some n := parseNatWord? nStr then
          return some (.loseLife .opponent (exactAmount? := some n), .oncePerBatch, .unlimited, #[.battlefield])
  let playerPrefixes : List (String × PlayerFilter) := [
    ("you ", .you),
    ("your team ", .yourTeam),
    ("an opponent ", .opponent),
    ("any opponent ", .opponent),
    ("another player ", .opponent),
    ("a player ", .any),
    ("any player ", .any),
    ("one or more players ", .any),
    ("the chosen player ", { relation := .anyPlayer, pred := .isChosenPlayer }),
    ("enchanted player ", .ofExpr .enchantedPlayer)
  ]
  for (pfx, who) in playerPrefixes do
    if let some rest := sl.dropPrefixLow? pfx then
      let rSl := LowerSlice.of rest
      if let some res := parsePlayerLedExactTrigger? who rSl.low then
        return some res
      if let some (lhsV, rhsV) := (rSl.splitFirstLow? " or casts " false).orElse
          (fun _ => rSl.splitFirstLow? " or cast " false) then
        match recParse (pfx ++ lhsV) cardName,
              recParse (pfx ++ "casts " ++ rhsV) cardName with
        | some (p1, g1, l1, z1), some (p2, g2, l2, z2) =>
          if g1 == g2 && l1 == l2 && z1 == z2 then
            return some (.or p1 p2, g1, l1, z1)
        | _, _ => pure ()
      if let some (lhsV, rhsV) := (rSl.splitFirstLow? " or activates " false).orElse
          (fun _ => rSl.splitFirstLow? " or activate " false) then
        match recParse (pfx ++ lhsV) cardName,
              recParse (pfx ++ "activates " ++ rhsV) cardName with
        | some (p1, g1, l1, z1), some (p2, g2, l2, z2) =>
          if g1 == g2 && l1 == l2 && z1 == z2 then
            return some (.or p1 p2, g1, l1, z1)
        | _, _ => pure ()
      -- Multi-verb player-led disjunction (`"an opponent attacks you with two or more creatures, draws their second card each turn, or casts their second spell each turn"`)
      if let some (headClauses, lastVerb) := rSl.splitLastLow? ", or " false then
        let firstParts := (headClauses.splitOn ", ").map cleanClause |>.filter (!·.isEmpty)
        let allVerbs := firstParts ++ [cleanClause lastVerb]
        if allVerbs.length >= 2 then
          let parsed : List (Option AtomicTriggerResult) :=
            allVerbs.map (fun v => recParse (pfx ++ v) cardName)
          let normItem : AtomicTriggerResult → AtomicTriggerResult
            | (.drawCard w ex none, g, .nthEachTurn n, zs) => (.drawCard w ex (some n), g, .unlimited, zs)
            | other => other
          let okItems : List AtomicTriggerResult := parsed.filterMap (·.map normItem)
          if okItems.length == allVerbs.length then
            match okItems with
            | first :: rest =>
              let (p0, g0, l0, z0) := first
              let compatible := rest.all fun (_, gi, li, zi) =>
                li == l0 && zi == z0 && (gi == g0 || (gi == .perOccurrence && g0 == .perPlayerInBatch) || (g0 == .perOccurrence && gi == .perPlayerInBatch))
              if compatible then
                let combinedPat := rest.foldl (fun acc (pi, _, _, _) => TriggerPattern.or acc pi) p0
                let combinedGrp := if g0 == .perOccurrence || rest.any (·.2.1 == .perOccurrence) then BatchGrouping.perOccurrence else g0
                return some (combinedPat, combinedGrp, l0, z0)
            | [] => pure ()
      if let some ccBody := (rSl.dropPrefixLow? "cast or cycle ").orElse
          (fun _ => rSl.dropPrefixLow? "casts or cycles ") then
        let ccNorm := cleanClause (replaceCardNameOutsideQuotes ccBody cardName "this permanent")
        if isSelfObjectPhrase ccNorm then
          return some (.or (.castSpell who (.sameAs .this)) (.discard who (.sameAs .this) (mustBeCycle := true)),
            .perOccurrence, .unlimited, #[.stack, .hand])
      if let some ccBody := (rSl.dropPrefixLow? "cast or copy ").orElse
          (fun _ => rSl.dropPrefixLow? "casts or copies ") then
        match parsePlayerLedCastTrigger? recParse pfx who ccBody cardName,
              parsePlayerLedVerbTrigger? who (LowerSlice.of ("copy " ++ ccBody)) cardName with
        | some (p1, g1, l1, z1), some (p2, _, _, _) =>
          return some (.or p1 p2, g1, l1, z1)
        | _, _ => pure ()
      if let some castBody0 := (rSl.dropPrefixLow? "cast ").orElse (fun _ => rSl.dropPrefixLow? "casts ") then
        if let some res := parsePlayerLedCastTrigger? recParse pfx who castBody0 cardName then
          return some res
      if let some res := parsePlayerLedExactTrigger? who rSl.low then
        return some res
      if let some res := parsePlayerLedVerbTrigger? who rSl cardName then
        return some res
  -- Filtered player-led triggers (`"an opponent who controls <np> draws a card / gains life ..."`)
  let filteredPrefixes : List (String × PlayerRelation) := [
    ("an opponent who controls ", .opponent),
    ("any opponent who controls ", .opponent),
    ("a player who controls ", .anyPlayer),
    ("any player who controls ", .anyPlayer)
  ]
  for (fpfx, rel) in filteredPrefixes do
    if let some rest := sl.dropPrefixLow? fpfx then
      let rSl := LowerSlice.of rest
      for verbSep in #[" draws ", " draw ", " gains ", " gain ", " loses ", " lose ", " casts ", " cast "] do
        if let some (ctrlPart, afterVerb) := rSl.splitFirstLow? verbSep false then
          if let some np := parseNounPhrase ctrlPart then
            let who : PlayerFilter := { relation := rel, pred := .controls np.filter (.const 1) }
            let verbClause := (verbSep.trimAscii.copy ++ " " ++ afterVerb).trimAscii.copy
            let vSl := LowerSlice.of verbClause
            if let some res := parsePlayerLedExactTrigger? who vSl.low then
              return some res
            if let some res := parsePlayerLedVerbTrigger? who vSl cardName then
              return some res
  return none

@[noinline] def parsePassiveCounterAndDamageTrigger?
    (s : String) (sl : LowerSlice) (cardName : String) : Option AtomicTriggerResult := Id.run do
  -- Passive counter placement (`"one or more <kind> counters are put on <subj>"`)
  if let some (ctrPart, subjRest0) := (sl.splitFirstLow? " are put on " false).orElse
      (fun _ => sl.splitFirstLow? " is put on " false) then
    let (subjPart, patLim) : String × TriggerLimit :=
      match dropSuffixCI? subjRest0 " for the first time each turn" with
      | some pre => (pre, .onceEachTurn)
      | none => (subjRest0, .unlimited)
    let ctrLow := lower ctrPart
    let isBatch := ctrLow.startsWith "one or more "
    let ctrWords := (splitWords ctrLow).toList
    let strippedWords :=
      match ctrWords with
      | "one" :: "or" :: "more" :: ws => ws
      | "a" :: ws | "an" :: ws => ws
      | ws => ws
    let kind? : Option CounterKind := (CounterKind.ofPrefix strippedWords).map (·.1)
    if ctrLow.contains "counter" then
      if let some (pred, subjBatch) := parseTriggerSubjectPred? subjPart cardName then
        let grp := if subjBatch then BatchGrouping.oncePerBatch else if isBatch then .perSourceInBatch else .perOccurrence
        return some (.putCounters none kind? pred, grp, patLim, #[.battlefield])

  -- Passive counter removal (`"one or more <kind> counters are removed from <subj>"`, `"a <kind> counter is removed from <subj> [while it's exiled]"`)
  if let some (ctrPart, subjRest0) := (sl.splitFirstLow? " are removed from " false).orElse
      (fun _ => sl.splitFirstLow? " is removed from " false) then
    let (subjPart, whileExiled) : String × Bool :=
      match (dropSuffixCI? subjRest0 " while it's exiled").orElse (fun _ => dropSuffixCI? subjRest0 " while it is exiled") with
      | some pre => (pre, true)
      | none => (subjRest0, false)
    let ctrLow := lower ctrPart
    let isBatch := ctrLow.startsWith "one or more "
    let ctrWords := (splitWords ctrLow).toList
    let strippedWords :=
      match ctrWords with
      | "one" :: "or" :: "more" :: ws => ws
      | "a" :: ws | "an" :: ws => ws
      | ws => ws
    let kind? : Option CounterKind := (CounterKind.ofPrefix strippedWords).map (·.1)
    if ctrLow.contains "counter" && !ctrLow.startsWith "the last " then
      if let some (pred, subjBatch) := parseTriggerSubjectPred? subjPart cardName then
        let grp := if subjBatch || isBatch then BatchGrouping.oncePerBatch else .perOccurrence
        let zs : Array ZoneKind := if whileExiled then #[.exile] else #[.battlefield]
        return some (.counterRemoved none kind? pred, grp, .unlimited, zs)

  -- Spell-caused life gain (`Firesong and Sunspeaker`: `"a white instant or sorcery spell causes you to gain life"`)
  if let some (srcSpellRaw, toWhoRaw) := sl.splitFirstLow? " causes " false then
    if let some whoRaw := dropSuffixCI? toWhoRaw " to gain life" then
      if (lower srcSpellRaw).endsWith " spell" || (lower srcSpellRaw).endsWith " spells" then
        let who? : Option PlayerFilter :=
          if lower (cleanClause whoRaw) == "you" then some .you
          else parsePlayerFilter? whoRaw
        if let (some who, some np) := (who?, parseNounPhrase srcSpellRaw) then
          let spPred := match np.filter.pred with
            | .isKind .spell => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
            | other => other
          return some (.gainLife who (some spPred), .perOccurrence, .unlimited, #[.battlefield])

  -- Passive tap-for-mana (`Extraplanar Lens`: `"a land with the same name as the exiled card is tapped for mana"`)
  for tapSfx in #[" is tapped for mana", " are tapped for mana"] do
    if let some permStr := sl.dropSuffixLow? tapSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? permStr cardName then
        return some (.activateAbility .any pred (.tappedForMana none),
          if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- Player/permanent dealt damage
  let (sNoFirst, dmgLim) : String × TriggerLimit :=
    match sl.dropSuffixLow? " for the first time each turn" with
    | some pre => (pre, .onceEachTurn)
    | none => (s, .unlimited)
  let sNoFirstSl := LowerSlice.of sNoFirst
  let (sNoTurn, duringYourTurn) : String × Bool :=
    match sNoFirstSl.dropSuffixLow? " during your turn" with
    | some pre => (pre, true)
    | none => (sNoFirst, false)
  let sNoTurnSl := LowerSlice.of sNoTurn
  for (dmgPfx, combatOnly, noncombatOnly) in [
      ("combat damage is dealt to ", true, false),
      ("noncombat damage is dealt to ", false, true),
      ("damage is dealt to ", false, false)
    ] do
    if let some whoStr := sNoTurnSl.dropPrefixLow? dmgPfx then
      if lower (cleanClause whoStr) == "one of the chosen players" then
        return some (.damageDealt .anyObject (.player { relation := .anyPlayer, pred := .isChosenPlayer }) combatOnly noncombatOnly duringYourTurn,
          .perOccurrence, dmgLim, #[.battlefield])
      if let some pf := parsePlayerFilter? whoStr then
        return some (.damageDealt .anyObject (.player pf) combatOnly noncombatOnly duringYourTurn,
          .perOccurrence, dmgLim, #[.battlefield])
      if let some (pred, isBatch) := parseTriggerSubjectPred? whoStr cardName then
        let grp := if isBatch || pred == .sameAs .this then BatchGrouping.oncePerBatch else .perOccurrence
        return some (.damageDealt .anyObject (.object { zones := .battlefield, pred }) combatOnly noncombatOnly duringYourTurn,
          grp, dmgLim, #[.battlefield])
  -- Damage prevention trigger (`Selfless Squire`: `"damage that would be dealt to <rec> is prevented"`)
  if let some restPrev := sNoTurnSl.dropPrefixLow? "damage that would be dealt to " then
    if let some recStr := dropSuffixCI? restPrev " is prevented" then
      if let some pf := parsePlayerFilter? recStr then
        return some (.damagePrevented (.player pf), .perOccurrence, dmgLim, #[.battlefield])
      if let some (pred, _) := parseTriggerSubjectPred? recStr cardName then
        return some (.damagePrevented (.object { zones := .battlefield, pred }), .perOccurrence, dmgLim, #[.battlefield])
  for (dmgSfx, noncombatOnly) in [
      (" is dealt excess noncombat damage", true),
      (" are dealt excess noncombat damage", true),
      (" is dealt excess damage", false),
      (" are dealt excess damage", false)
    ] do
    if let some whoStr := sNoTurnSl.dropSuffixLow? dmgSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? whoStr cardName then
        let grp := if isBatch || pred == .sameAs .this then BatchGrouping.oncePerBatch else .perOccurrence
        return some (.excessDamageDealt .anyObject (.object { zones := .battlefield, pred }) noncombatOnly,
          grp, dmgLim, #[.battlefield])
  for (dmgSfx, combatOnly, noncombatOnly) in [
      (" is dealt combat damage", true, false),
      (" are dealt combat damage", true, false),
      ("'re dealt combat damage", true, false),
      (" is dealt noncombat damage", false, true),
      (" are dealt noncombat damage", false, true),
      ("'re dealt noncombat damage", false, true),
      (" is dealt damage", false, false),
      (" are dealt damage", false, false),
      ("'re dealt damage", false, false)
    ] do
    if let some whoStr := sNoTurnSl.dropSuffixLow? dmgSfx then
      let wLow := lower whoStr
      if wLow == "one or more opponents" || wLow == "one or more of your opponents" || wLow == "your opponents" then
        return some (.damageDealt .anyObject (.player .opponent) combatOnly noncombatOnly duringYourTurn,
          .oncePerBatch, dmgLim, #[.battlefield])
      if let some pf := parsePlayerFilter? whoStr then
        return some (.damageDealt .anyObject (.player pf) combatOnly noncombatOnly duringYourTurn,
          .perOccurrence, dmgLim, #[.battlefield])
      if let some (pred, isBatch) := parseTriggerSubjectPred? whoStr cardName then
        let grp :=
          if isBatch || pred == .sameAs .this then BatchGrouping.oncePerBatch
          else if !combatOnly && !noncombatOnly then .perSourceInBatch
          else .perOccurrence
        return some (.damageDealt .anyObject (.object { zones := .battlefield, pred }) combatOnly noncombatOnly duringYourTurn,
          grp, dmgLim, #[.battlefield])

  -- Innocent Bystander: `"<subj> is/are dealt <N> or more [combat/noncombat] damage"`
  for mid in #[" is dealt ", " are dealt "] do
    if let some (subjStr, rest) := sNoTurnSl.splitFirstLow? mid false then
      let (amtPart?, combatOnly, noncombatOnly) :=
        match dropSuffixCI? rest " or more combat damage" with
        | some a => (some a, true, false)
        | none =>
          match dropSuffixCI? rest " or more noncombat damage" with
          | some a => (some a, false, true)
          | none =>
            match dropSuffixCI? rest " or more damage" with
            | some a => (some a, false, false)
            | none => (none, false, false)
      if let some nStr := amtPart? then
        if let some n := parseNatWord? nStr then
          if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
            let grp := if isBatch || pred == .sameAs .this then BatchGrouping.oncePerBatch else .perOccurrence
            return some (.damageDealt .anyObject (.object { zones := .battlefield, pred }) combatOnly noncombatOnly duringYourTurn none (some n),
              grp, dmgLim, #[.battlefield])

  -- Imodane, the Pyrohammer: `"<src> that targets only a single <tgt> deals [combat|noncombat] damage to that <tgt>"`
  if let some (srcHead, afterTgt) := sNoTurnSl.splitFirstLow? " that targets only a single " false then
    for (mid, combatOnly, noncombatOnly) in [
        (" deals combat damage to that ", true, false),
        (" deals noncombat damage to that ", false, true),
        (" deals damage to that ", false, false)
      ] do
      if let some (tgtStr1, tgtStr2) := splitFirstCI? afterTgt mid then
        if lower (cleanClause tgtStr1) == lower (cleanClause tgtStr2) then
          match parseTriggerSubjectPred? srcHead cardName, parseNounPhrase tgtStr1 with
          | some (srcPred, _), some tgtNp =>
            return some (.damageDealt srcPred (.object { zones := .battlefield, pred := tgtNp.filter.pred })
              combatOnly noncombatOnly duringYourTurn none none false (some tgtNp.filter.pred),
              .perOccurrence, dmgLim, #[.battlefield])
          | _, _ => pure ()

  -- Taii Wakeen: `"<subj> deals noncombat damage to a creature equal to that creature's toughness"`
  for (sfx, combatOnly, noncombatOnly) in [
      (" deals noncombat damage to a creature equal to that creature's toughness", false, true),
      (" deal noncombat damage to a creature equal to that creature's toughness", false, true),
      (" deals damage to a creature equal to that creature's toughness", false, false),
      (" deal damage to a creature equal to that creature's toughness", false, false)
    ] do
    if let some subjStr := sNoTurnSl.dropSuffixLow? sfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        let grp := if isBatch then BatchGrouping.oncePerBatch else .perOccurrence
        return some (.damageDealt pred (.object { zones := .battlefield, pred := .hasType .creature })
          combatOnly noncombatOnly duringYourTurn none none true, grp, dmgLim, #[.battlefield])

  -- Subject deals damage
  for (sfx, recip, combatOnly, noncombatOnly, forceOnceBatch) in [
      (" deals combat damage to its owner", RecipientFilter.ownerOfSource, true, false, false),
      (" deal combat damage to its owner", RecipientFilter.ownerOfSource, true, false, false),
      (" deals damage to its owner", RecipientFilter.ownerOfSource, false, false, false),
      (" deal damage to its owner", RecipientFilter.ownerOfSource, false, false, false),
      (" deals combat damage to a player or planeswalker",
        RecipientFilter.playerOrObject .any { zones := .battlefield, pred := .hasType .planeswalker }, true, false, false),
      (" deal combat damage to a player or planeswalker",
        RecipientFilter.playerOrObject .any { zones := .battlefield, pred := .hasType .planeswalker }, true, false, false),
      (" deals combat damage to a player or battle",
        RecipientFilter.playerOrObject .any { zones := .battlefield, pred := .hasType .battle }, true, false, false),
      (" deal combat damage to a player or battle",
        RecipientFilter.playerOrObject .any { zones := .battlefield, pred := .hasType .battle }, true, false, false),
      (" deals damage to you or a permanent you control",
        RecipientFilter.playerOrObject .you { zones := .battlefield, pred := .controlledBy .you }, false, false, false),
      (" deal damage to you or a permanent you control",
        RecipientFilter.playerOrObject .you { zones := .battlefield, pred := .controlledBy .you }, false, false, false),
      (" deals damage to an opponent or battle",
        RecipientFilter.playerOrObject .opponent { zones := .battlefield, pred := .hasType .battle }, false, false, false),
      (" deal damage to an opponent or battle",
        RecipientFilter.playerOrObject .opponent { zones := .battlefield, pred := .hasType .battle }, false, false, false),
      (" deals damage to this permanent",
        RecipientFilter.object { zones := .battlefield, pred := .sameAs .this }, false, false, false),
      (" deals damage to this creature",
        RecipientFilter.object { zones := .battlefield, pred := .sameAs .this }, false, false, false),
      (" deals damage to this",
        RecipientFilter.object { zones := .battlefield, pred := .sameAs .this }, false, false, false),
      (" deals noncombat damage to one or more of your opponents", RecipientFilter.player .opponent, false, true, true),
      (" deal noncombat damage to one or more of your opponents", RecipientFilter.player .opponent, false, true, true),
      (" deals noncombat damage to your opponents", RecipientFilter.player .opponent, false, true, true),
      (" deal noncombat damage to your opponents", RecipientFilter.player .opponent, false, true, true),
      (" deals noncombat damage to an opponent", RecipientFilter.player .opponent, false, true, false),
      (" deal noncombat damage to an opponent", RecipientFilter.player .opponent, false, true, false),
      (" deals noncombat damage to a player", RecipientFilter.player .any, false, true, false),
      (" deal noncombat damage to a player", RecipientFilter.player .any, false, true, false),
      (" deals noncombat damage to you", RecipientFilter.player .you, false, true, false),
      (" deal noncombat damage to you", RecipientFilter.player .you, false, true, false),
      (" deals combat damage to one or more of your opponents", RecipientFilter.player .opponent, true, false, true),
      (" deal combat damage to one or more of your opponents", RecipientFilter.player .opponent, true, false, true),
      (" deals combat damage to one of your opponents", RecipientFilter.player .opponent, true, false, false),
      (" deal combat damage to one of your opponents", RecipientFilter.player .opponent, true, false, false),
      (" deals combat damage to your opponents", RecipientFilter.player .opponent, true, false, true),
      (" deal combat damage to your opponents", RecipientFilter.player .opponent, true, false, true),
      (" deals damage to your opponents", RecipientFilter.player .opponent, false, false, true),
      (" deal damage to your opponents", RecipientFilter.player .opponent, false, false, true),
      (" deals combat damage to an opponent", RecipientFilter.player .opponent, true, false, false),
      (" deal combat damage to an opponent", RecipientFilter.player .opponent, true, false, false),
      (" deals combat damage to you", RecipientFilter.player .you, true, false, false),
      (" deal combat damage to you", RecipientFilter.player .you, true, false, false),
      (" deals combat damage to a player", RecipientFilter.player .any, true, false, false),
      (" deal combat damage to a player", RecipientFilter.player .any, true, false, false),
      (" deals combat damage to one or more players", RecipientFilter.player .any, true, false, true),
      (" deal combat damage to one or more players", RecipientFilter.player .any, true, false, true),
      (" deals damage to one or more players", RecipientFilter.player .any, false, false, true),
      (" deal damage to one or more players", RecipientFilter.player .any, false, false, true),
      (" deals damage to an opponent", RecipientFilter.player .opponent, false, false, false),
      (" deal damage to an opponent", RecipientFilter.player .opponent, false, false, false),
      (" deals damage to you", RecipientFilter.player .you, false, false, false),
      (" deal damage to you", RecipientFilter.player .you, false, false, false),
      (" deals damage to a player", RecipientFilter.player .any, false, false, false),
      (" deal damage to a player", RecipientFilter.player .any, false, false, false),
      (" deals damage to a creature or opponent",
        RecipientFilter.playerOrObject .opponent { zones := .battlefield, pred := .hasType .creature }, false, false, false),
      (" deal damage to a creature or opponent",
        RecipientFilter.playerOrObject .opponent { zones := .battlefield, pred := .hasType .creature }, false, false, false),
      (" deals damage to an opponent or a creature",
        RecipientFilter.playerOrObject .opponent { zones := .battlefield, pred := .hasType .creature }, false, false, false),
      (" deal damage to an opponent or a creature",
        RecipientFilter.playerOrObject .opponent { zones := .battlefield, pred := .hasType .creature }, false, false, false),
      (" deals damage to an opponent or creature",
        RecipientFilter.playerOrObject .opponent { zones := .battlefield, pred := .hasType .creature }, false, false, false),
      (" deals damage to a creature",
        RecipientFilter.object { zones := .battlefield, pred := .hasType .creature }, false, false, false),
      (" deal damage to a creature",
        RecipientFilter.object { zones := .battlefield, pred := .hasType .creature }, false, false, false)
    ] do
    if let some subjStr := sNoTurnSl.dropSuffixLow? sfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        if forceOnceBatch && !isBatch && dmgLim == .onceEachTurn && recip == .player .any then
          return some (.damageDealt pred recip combatOnly noncombatOnly duringYourTurn none none false none true,
            .perSourceInBatch, .unlimited, #[.battlefield])
        let grp :=
          if forceOnceBatch then BatchGrouping.oncePerBatch
          else if isBatch then (if recip == .player .you then BatchGrouping.oncePerBatch else .perPlayerInBatch)
          else .perOccurrence
        return some (.damageDealt pred recip combatOnly noncombatOnly duringYourTurn, grp, dmgLim, #[.battlefield])

  -- Sahir: `"<subj> deals exactly <N> damage to <pf>"`
  for (mid, combatOnly) in [
      (" deals exactly ", false), (" deal exactly ", false)
    ] do
    if let some (subjStr, rest) := sl.splitFirstLow? mid false then
      let (amtPart?, recipStr?) :=
        match splitFirstCI? rest " combat damage to " with
        | some (a, r) => (some (a, true), some r)
        | none =>
          match splitFirstCI? rest " damage to " with
          | some (a, r) => (some (a, combatOnly), some r)
          | none => (none, none)
      if let (some (nStr, isCombat), some recipStr) := (amtPart?, recipStr?) then
        if let some n := parseNatWord? nStr then
          if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
            if let some pf := parsePlayerFilter? recipStr then
              let grp := if isBatch then BatchGrouping.oncePerBatch else .perOccurrence
              return some (.damageDealt pred (.player pf) isCombat false duringYourTurn (some n),
                grp, .unlimited, #[.battlefield])

  -- Sahir: `"a spell or ability <ctrl> causes <who> to lose [exactly <N>] life"`
  if let some rest := sl.dropPrefixLow? "a spell or ability " then
    if let some (ctrlStr, afterCauses) := splitFirstCI? rest " causes " then
      let ctrl? : Option PlayerFilter :=
        match lower (cleanClause ctrlStr) with
        | "you control" => some .you
        | "an opponent controls" => some .opponent
        | "a player controls" => some .any
        | _ => none
      if let some ctrl := ctrl? then
        if let some (whoStr, loseStr) := splitFirstCI? afterCauses " to lose " then
          if let some who := parsePlayerFilter? whoStr then
            let lLow := lower (cleanClause loseStr)
            if lLow == "life" then
              return some (.loseLife who none (some ctrl), .perOccurrence, .unlimited, #[.battlefield])
            else if let some restEx := dropPrefixCI? lLow "exactly " then
              if let some nStr := dropSuffixCI? restEx " life" then
                if let some n := parseNatWord? nStr then
                  return some (.loseLife who (some n) (some ctrl), .perOccurrence, .unlimited, #[.battlefield])

  -- Spinneret and Spiderling: `"<subj> deals <N> or more [combat] damage"`
  for mid in #[" deals ", " deal "] do
    if let some (subjStr, rest) := sNoTurnSl.splitFirstLow? mid false then
      let (amtPart?, combatOnly) :=
        match dropSuffixCI? rest " or more combat damage" with
        | some a => (some a, true)
        | none =>
          match dropSuffixCI? rest " or more damage" with
          | some a => (some a, false)
          | none => (none, false)
      if let some nStr := amtPart? then
        if let some n := parseNatWord? nStr then
          if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
            let grp := if isBatch then BatchGrouping.oncePerBatch else .perOccurrence
            return some (.damageDealt pred .any combatOnly false duringYourTurn none (some n),
              grp, .unlimited, #[.battlefield])

  -- Miss Highwater & Spider-Slayer: generalized `"<subj> deals [combat] damage to <filtered player or object>"`
  for (mid, combatOnly) in [
      (" deals combat damage to ", true), (" deal combat damage to ", true),
      (" deals damage to ", false), (" deal damage to ", false)
    ] do
    if let some (subjStr, recipStr) := sNoTurnSl.splitFirstLow? mid false then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        let recipLow := lower (cleanClause recipStr)
        if recipLow == "enchanted planeswalker" || recipLow == "enchanted creature" ||
            recipLow == "enchanted permanent" || recipLow == "equipped creature" then
          let grp := if isBatch then BatchGrouping.oncePerBatch else .perOccurrence
          return some (.damageDealt pred (.object { zones := .battlefield, pred := .sameAs .attachedHost }) combatOnly false duringYourTurn, grp, .unlimited, #[.battlefield])
        else if let some pf := parsePlayerFilter? recipStr then
          let grp := if isBatch then (if pf == .you then BatchGrouping.oncePerBatch else .perPlayerInBatch) else .perOccurrence
          return some (.damageDealt pred (.player pf) combatOnly false duringYourTurn, grp, .unlimited, #[.battlefield])
        else if let some np := parseNounPhrase recipStr then
          let grp := if isBatch then BatchGrouping.oncePerBatch else .perOccurrence
          return some (.damageDealt pred (.object np.filter) combatOnly false duringYourTurn, grp, .unlimited, #[.battlefield])

  -- Matoc: `"<subj> deals damage"` (combined with `"if at least one permanent or player was dealt exactly N of that damage"`)
  for (sfx, combatOnly) in [
      (" deals combat damage", true), (" deal combat damage", true),
      (" deals damage", false), (" deal damage", false)
    ] do
    if let some subjStr := sNoTurnSl.dropSuffixLow? sfx then
      if let some (pred, _) := parseTriggerSubjectPred? subjStr cardName then
        return some (.damageDealt pred .any combatOnly false duringYourTurn none, .perSourceInBatch, .unlimited, #[.battlefield])
  return none

end Mtg.Engine.Parser
