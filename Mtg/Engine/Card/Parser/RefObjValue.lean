import Mtg.Engine.Card.Parser.RefObjCore
import Mtg.Engine.Card.Parser.ExprCondition

/-!
# Stage-4b-ii-c Duration Peeling, Discourse Conditions, Values & Divided Targets (`RefObjValue`)

Duration peeling (`parseDurOrDefault`, `peelTrailingDuration`), discourse-aware
conditions (`parseInstrCondition?`), discourse values (`parseValueWithCtx`), and
divided-target caps (`parseDividedMaxTargets?`), compiling in parallel with
`RefObjDest` above `RefObjCore`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### Duration Peeling, Discourse Conditions, Values & Divided Targets -/

/-- Parse a duration phrase with common one-shot shortcuts (`"this turn"`, `"until this leaves ..."`). -/
def parseDurOrDefault (raw : String) : Option DurationExpr :=
  let l := lower (cleanClause raw)
  if l == "until end of turn" || l == "this turn" then some .untilEndOfTurn
  else if l == "until your next turn" || l == "until the beginning of your next turn" then
    some (.untilNextTurnOf .you)
  else if l == "until the end of your next turn" then some (.untilEndOfNextTurnOf .you)
  else if l == "until end of combat" then some .untilEndOfCombat
  else if l == "for the rest of the game" then some .indefinite
  else if l == "for as long as you control this permanent" ||
      l == "for as long as you control this creature" ||
      l == "for as long as you control this vehicle" ||
      l == "for as long as you control this artifact" ||
      l == "for as long as you control this" then
    some (.whileControlledBy .this .you)
  else if l == "until this leaves the battlefield" ||
      l == "until this permanent leaves the battlefield" ||
      l == "until this creature leaves the battlefield" ||
      l == "until this vehicle leaves the battlefield" ||
      l == "until this aura leaves the battlefield" ||
      l == "until this artifact leaves the battlefield" ||
      l == "until this equipment leaves the battlefield" ||
      l == "until this fortification leaves the battlefield" ||
      l == "until this enchantment leaves the battlefield" ||
      l == "for as long as this permanent remains on the battlefield" then
    some (.whileInZone .this .battlefield)
  else if l == "for as long as this permanent remains exiled" ||
      l == "for as long as it remains exiled" then
    some (.whileInZone .this .exile)
  else parseDuration raw

private def trailingDurationSuffixes : Array (String × DurationExpr) := #[
  (" for as long as this permanent remains tapped", .whileTapped .this),
  (" for as long as this creature remains tapped", .whileTapped .this),
  (" for as long as this artifact remains tapped", .whileTapped .this),
  (" for as long as it remains tapped", .whileTapped .this),
  (" for as long as this remains tapped", .whileTapped .this),
  (" for as long as this permanent remains on the battlefield", .whileInZone .this .battlefield),
  (" for as long as this creature remains on the battlefield", .whileInZone .this .battlefield),
  (" for as long as this saga remains on the battlefield", .whileInZone .this .battlefield),
  (" for as long as this enchantment remains on the battlefield", .whileInZone .this .battlefield),
  (" for as long as this artifact remains on the battlefield", .whileInZone .this .battlefield),
  (" for as long as this remains on the battlefield", .whileInZone .this .battlefield),
  (" for as long as this permanent remains exiled", .whileInZone .this .exile),
  (" for as long as this card remains exiled", .whileInZone .this .exile),
  (" until this card is cast from exile", .whileInZone .this .exile),
  (" until this permanent is cast from exile", .whileInZone .this .exile),
  (" for the rest of the game", .indefinite),
  (" until the beginning of your next turn", .untilNextTurnOf .you),
  (" until your next upkeep step", .untilYourNextStep .upkeep),
  (" until your next upkeep", .untilYourNextStep .upkeep),
  (" until the beginning of the next end step", .untilStepOrPhase (.step .end)),
  (" until the next end step", .untilStepOrPhase (.step .end)),
  (" until the end step", .untilStepOrPhase (.step .end)),
  (" until the end of your next turn", .untilEndOfNextTurnOf .you),
  (" until your next turn", .untilNextTurnOf .you),
  (" until end of combat", .untilEndOfCombat),
  (" until end of turn", .untilEndOfTurn),
  (" until this permanent leaves the battlefield", .whileInZone .this .battlefield),
  (" until this creature leaves the battlefield", .whileInZone .this .battlefield),
  (" until this vehicle leaves the battlefield", .whileInZone .this .battlefield),
  (" until this aura leaves the battlefield", .whileInZone .this .battlefield),
  (" until this artifact leaves the battlefield", .whileInZone .this .battlefield),
  (" until this equipment leaves the battlefield", .whileInZone .this .battlefield),
  (" until this fortification leaves the battlefield", .whileInZone .this .battlefield),
  (" until this enchantment leaves the battlefield", .whileInZone .this .battlefield),
  (" until this leaves the battlefield", .whileInZone .this .battlefield),
  (" during that combat", .duringNextCombat),
  (" that combat", .duringNextCombat),
  (" this combat", .untilEndOfCombat),
  (" this turn", .untilEndOfTurn)
]

private def trailingControlDurationSuffixes : Array String := #[
  " for as long as you control this permanent",
  " for as long as you control this creature",
  " for as long as you control this vehicle",
  " for as long as you control this artifact",
  " for as long as you control this enchantment",
  " for as long as you control this saga",
  " for as long as you control this"
]

/-- Peel a trailing duration (`"until end of turn"`, `"until your next turn"`,
`"this turn"`, `"until this ... leaves the battlefield"`, `"for the rest of the game"`,
`"for as long as this permanent remains on the battlefield"`) from a clause via a
single `LowerSlice` pass (zero repeated lowercasing). -/
def peelTrailingDuration (raw : String) (ctx? : Option DiscourseCtx := none) : String × Option DurationExpr := Id.run do
  let sl := LowerSlice.ofClean raw
  for (sfx, dur) in trailingDurationSuffixes do
    if let some b := sl.dropSuffixLow? sfx then
      return (b, some dur)
  -- `" for as long as you control this permanent/creature"` (keep `can't become untapped` as `.whileInZone .this .battlefield`)
  for sfx in trailingControlDurationSuffixes do
    if let some b := sl.dropSuffixLow? sfx then
      let dur : DurationExpr :=
        if (lower b).contains "can't become untapped" then .whileInZone .this .battlefield
        else .whileControlledBy .this .you
      return (b, some dur)
  -- `" for as long as <who>'re/are/is the monarch"` (`Garland, Royal Kidnapper`)
  if let some (before, after) := sl.splitLastLow? " for as long as " then
    let aSl := LowerSlice.of after
    if aSl.low == "you're the monarch" || aSl.low == "you are the monarch" then
      return (before, some (.whilePlayerIsMonarch .you))
    if let some whoStr := (aSl.dropSuffixLow? "'re the monarch").orElse
        (fun _ => (aSl.dropSuffixLow? " are the monarch").orElse
          (fun _ => aSl.dropSuffixLow? " is the monarch")) then
      let ctx := ctx?.getD {}
      let wLow := lower (cleanClause whoStr)
      if wLow == "they" || wLow == "that player" || wLow == "that opponent" then
        let who := ctx.lastPlayer?.getD (if ctx.isTrigger then ctx.triggerPlayerRole?.getD (.triggerPlayer .actor) else .you)
        return (before, some (.whilePlayerIsMonarch who))
      if let some (who, _) := parsePlayerWithCtx ctx whoStr then
        return (before, some (.whilePlayerIsMonarch who))
  -- `" for as long as <att> remains/is attached to <host>"` (`Assimilation Aegis`, `Eriette, the Beguiler`)
  if let some (before, after) := sl.splitLastLow? " for as long as " then
    if let some (attStr, hostStr) := (splitFirstUnquotedCI? after " remains attached to ").orElse
        (fun _ => splitFirstUnquotedCI? after " is attached to ") then
      let ctx := ctx?.getD {}
      let att? : Option ObjectExpr :=
        if isSelfObjectPhrase attStr then some .this
        else
          let al := lower (cleanClause attStr)
          if al == "that aura" || al == "that equipment" || al == "that attachment" then some .triggerAttachment
          else (parseObjWithCtx ctx attStr).map Prod.fst
      let host? : Option ObjectExpr :=
        let hl := lower (cleanClause hostStr)
        if hl == "it" || hl == "that creature" || hl == "that permanent" || hl == "that object" then some .triggerSubject
        else (parseObjWithCtx ctx hostStr).map Prod.fst
      if let (some att, some host) := (att?, host?) then
        return (before, some (.whileAttached att host))
  -- `" for as long as <obj> remains tapped"` (`Braided Net`)
  if let some (before, after) := sl.splitLastLow? " for as long as " then
    if let some objStr := dropSuffixCI? after " remains tapped" then
      let ctx := ctx?.getD {}
      let obj :=
        if lower (cleanClause objStr) == "it" then
          ctx.lastSubject?.getD (.target (ctx.lastTargetSlot?.getD 0))
        else (parseObjWithCtx ctx objStr).map Prod.fst |>.getD (.target (ctx.lastTargetSlot?.getD 0))
      return (before, some (.whileTapped obj))
  -- `" for as long as <obj> has a <kind> counter on it"` (`Minas Morgul, Dark Fortress`, `Promise of Loyalty`)
  if let some (before, after) := sl.splitLastLow? " for as long as " then
    if let some (objStr, ctrPart) := splitFirstUnquotedCI? after " has " then
      let cCore := (dropSuffixCI? ctrPart " on it").getD ctrPart
      if let some (k, _) := parseCounterSpec? cCore then
        let ctx := ctx?.getD {}
        let obj := (parseObjWithCtx ctx objStr).map Prod.fst |>.getD (.target (ctx.lastTargetSlot?.getD 0))
        return (before, some (.whileHasCounter obj k))
  -- `" until the end of <player>'s next turn"`
  if let some (before, after) := (sl.splitLastLow? " until the end of ").orElse (fun _ => sl.splitLastLow? " until end of ") then
    if let some whoRaw := dropSuffixCI? after " next turn" then
      let ctx := ctx?.getD {}
      if let some (p, _) := parsePossessivePlayerWithCtx ctx whoRaw then
        return (before, some (.untilEndOfNextTurnOf p))
  -- `" until <player>'s next turn"` (`Construct a Cosmic Cube`, `Teferi's Reproach`)
  if let some (before, after) := sl.splitLastLow? " until " then
    if let some whoRaw := dropSuffixCI? after " next turn" then
      let ctx := ctx?.getD {}
      if let some (p, _) := parsePossessivePlayerWithCtx ctx whoRaw then
        return (before, some (.untilNextTurnOf p))
  return (sl.orig, none)

/-- Discourse-aware `Condition` parser delegating to unified `ExprGrammar.parseConditionWith`. -/
def parseInstrCondition? (raw : String) (cardName : String := "") (ctx? : Option DiscourseCtx := none) :
    Option Condition :=
  let ctx := ctx?.getD { cardName }
  parseConditionWith {
    mode := .instr
    cardName
    lastActionVar? := ctx.lastActionVar?
    lastSubject? := ctx.lastSubject?
    lastPlayer? := ctx.lastPlayer?
    triggerPlayerRole? := ctx.triggerPlayerRole?
    isTrigger := ctx.isTrigger
    isSelfTrigger := ctx.isSelfTrigger
    parseObj? := fun s => (parseObjWithCtx ctx s).map Prod.fst
    parsePlayer? := fun s => (parsePlayerWithCtx ctx s).map Prod.fst
    parsePossessivePlayer? := fun s => (parsePossessivePlayerWithCtx ctx s).map Prod.fst
    resolveStepMetric? := fun s => ctx.resolveStepMetric? s
  } raw

def stepWayCountSuffixes : Array String := #[
  " destroyed this way", " exiled this way", " revealed this way",
  " discarded this way", " milled this way", " sacrificed this way",
  " returned this way", " tapped this way",
  " that phased out this way", " phased out this way"
]

/-- Parse a `"<noun> <verb> this way"` count expression (e.g. `"card exiled this way"`,
`"creature card exiled this way"`, `"nonland card discarded this way"`, `"permanent exiled this way"`).
- Unfiltered card nouns (`"card"`, `"cards"`) use `StepMetric.movedCardsCount` (CR 713.8e: 2 for a melded permanent, 0 for a token).
- Modified card nouns (`"creature card"`, `"nonland card"`, `"card with ..."`) count
  `.filter (.stepObjects v) pred` preserving `.isKind .card` so CR 713.8e counts matching
  physical cards (2 for Ragnarok's two creature cards, 0 for tokens).
- Unfiltered permanent/object nouns (`"permanent"`, `"creature"`, `"object"`, `"token"`, `"land"`)
  use `StepMetric.movedCount` (CR 713.8e: 1 for a melded permanent).
- Filtered permanent/object nouns (`"nonartifact creature"`, etc.) count `.filter (.stepObjects v) pred`. -/
def parseStepWayCountValue? (ctx : DiscourseCtx) (eachStr : String)
    (filterNonCards : Bool := false) : Option ValueExpr := Id.run do
  let eSl := LowerSlice.of eachStr
  for sfx in stepWayCountSuffixes do
    if let some predPart := eSl.dropSuffixLow? sfx then
      match ctx.lastActionVar? with
      | none => return some .eventAmount
      | some v =>
        let isCard := isCardZoneCountPhrase predPart
        let pLow := lower predPart
        let isUnfilteredPerm :=
          pLow == "permanent" || pLow == "permanents" ||
          pLow == "object" || pLow == "objects" ||
          pLow == "creature" || pLow == "creatures" ||
          pLow == "token" || pLow == "tokens" ||
          pLow == "land" || pLow == "lands"
        if let some np := parseNounPhrase predPart then
          let cleanedPred :=
            match np.filter.pred with
            | .isKind .card => .anyObject
            | .all ps =>
              let kept := ps.filter (· != .isKind .card)
              match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
            | other => other
          if isCard then
            if cleanedPred == .anyObject then
              return some (.stepMetric .movedCardsCount v)
            else
              return some (.aggregate .count .one (.filter (.stepObjects v) np.filter.pred))
          else if !filterNonCards || isUnfilteredPerm || cleanedPred == .anyObject then
            return some (.stepMetric .movedCount v)
          else
            return some (.aggregate .count .one (.filter (.stepObjects v) cleanedPred))
        else
          let m := if isCard then StepMetric.movedCardsCount else .movedCount
          return some (.stepMetric m v)
  return none

@[noinline] private def parseValueStatRef? (ctx : DiscourseCtx) (sl : LowerSlice) : Option ValueExpr := Id.run do
  let l := sl.low
  let statObjFor (isThatRef : Bool) : ObjectExpr :=
    if isThatRef && ctx.isTrigger && !ctx.isSelfTrigger && !ctx.attachedHostCtx &&
        (ctx.lastSubject?.isNone || ctx.lastSubject? == some .this) then
      .triggerSubject
    else
      ctx.lastSubject?.getD (if ctx.isTrigger && !ctx.isSelfTrigger then .triggerSubject else .this)
  if l == "those objects's power" then
    return some (.objectStat .power (.stepObjects (ctx.lastActionVar?.getD ⟨0⟩)))
  if l == "its power" || l == "that creature's power" || l == "that permanent's power" ||
      l == "that object's power" || l == "that card's power" || l == "target's power" then
    let obj :=
      if l == "target's power" then .target (ctx.lastTargetSlot?.getD 0)
      else if l == "that object's power" && ctx.isTrigger && !ctx.isSelfTrigger && !ctx.attachedHostCtx then
        .triggerSubject
      else if l == "that creature's power" then
        (ctx.resolveObjectAnaphor? "that creature").getD (statObjFor true)
      else statObjFor (l != "its power")
    return some (.objectStat .power obj)
  if l == "target's loyalty" || l == "its loyalty" then
    let obj :=
      if l == "target's loyalty" then .target (ctx.lastTargetSlot?.getD 0)
      else ctx.lastSubject?.getD (if ctx.isTrigger && !ctx.isSelfTrigger then .triggerSubject else .this)
    return some (.objectStat .loyalty obj)
  if l == "this toughness" || l == "this permanent's toughness" || l == "this creature's toughness" ||
      l == "this card's toughness" then
    return some (.objectStat .toughness .this)
  if l == "this power" || l == "this permanent's power" || l == "this creature's power" ||
      l == "this card's power" || l == "the power of the card you exiled" then
    return some (.objectStat .power .this)
  if l == "the sacrificed creature's power" then
    let obj := match ctx.lastActionVar? with
      | some v => if ctx.lastActionWasSacrifice then .stepObjects v else .costPaidObjects
      | none => .costPaidObjects
    return some (.objectStat .power obj)
  if l == "the sacrificed creature's toughness" || l == "sacrificed creature's toughness" then
    let obj := match ctx.lastActionVar? with
      | some v => if ctx.lastActionWasSacrifice then .stepObjects v else .costPaidObjects
      | none => .costPaidObjects
    return some (.objectStat .toughness obj)
  if l == "those exiled cards's power" ||
      l == "the power of the chosen creature or card" ||
      l == "the power of that card or creature" ||
      l == "the chosen creature or card's power" then
    return some (.objectStat .power .costPaidObjects)
  if l == "the mana value of the sacrificed permanent" || l == "the sacrificed permanent's mana value" ||
      l == "sacrificed permanent's mana value" then
    let obj := match ctx.lastActionVar? with | some v => .stepObjects v | none => .costPaidObjects
    return some (.objectStat .manaValue obj)
  if l == "the sacrificed creature's mana value" || l == "sacrificed creature's mana value" ||
      l == "the mana value of the sacrificed artifact" ||
      l == "the sacrificed artifact's mana value" || l == "sacrificed artifact's mana value" ||
      l == "the mana value of the sacrificed enchantment" ||
      l == "the sacrificed enchantment's mana value" || l == "sacrificed enchantment's mana value" ||
      l == "the exiled creature's mana value" || l == "exiled creature's mana value" ||
      l == "the exiled card's mana value" ||
      l == "those exiled cards's mana value" ||
      l == "the mana value of the returned creature" || l == "the returned creature's mana value" then
    return some (.objectStat .manaValue .costPaidObjects)
  if l == "that equipment's mana value" && ctx.lastSubject?.isNone && !ctx.isTrigger then
    return some (.objectStat .manaValue .costPaidObjects)
  if l == "the amount of mana they paid" then
    return some .eventAmount
  if l == "the number of creatures in that band" || l == "for each creature in that band" ||
      l == "the number of the other creatures in that band" then
    return some (.aggregate .count .one .triggerBand)
  if l == "that excess damage" then
    if ctx.isTrigger && ctx.lastActionVar?.isNone then
      return some (.excessDamageDealtThisTurn .triggerSubject)
    else
      return some (.stepMetric .excessDamage (ctx.lastActionVar?.getD ⟨0⟩))
  if l == "the result" then
    return some (.stepMetric .dieResult (ctx.lastActionVar?.getD ⟨0⟩))
  if l == "twice its power" || l == "twice that creature's power" then
    let obj := statObjFor (l != "twice its power")
    return some (.binary .mul (.const 2) (.objectStat .power obj))
  if l == "its toughness" || l == "that creature's toughness" || l == "that permanent's toughness" then
    let obj :=
      if l == "that creature's toughness" then
        (ctx.resolveObjectAnaphor? "that creature").getD (statObjFor true)
      else if l == "that permanent's toughness" then
        (ctx.resolveObjectAnaphor? "that permanent").getD (statObjFor true)
      else statObjFor false
    return some (.objectStat .toughness obj)
  if l == "that nonland card's mana value" then
    let obj : ObjectExpr :=
      match ctx.lastActionVar?, ctx.lastRevealUntilPred? with
      | some v, some pred => .filter (.stepObjects v) pred
      | some v, none => .filter (.stepObjects v) (.not (.hasType .land))
      | none, _ => statObjFor true
    return some (.objectStat .manaValue obj)
  if l == "that card's mana value" || l == "the mana value of that card" || l == "the discarded card's mana value" ||
      l == "the mana value of the permanent exiled this way" || l == "the mana value of the card exiled this way" ||
      l == "the mana value of the creature exiled this way" then
    let obj :=
      match ctx.lastActionVar? with
      | some v =>
        match ctx.lastRevealUntilPred? with
        | some pred => .filter (.stepObjects v) pred
        | none => .stepObjects v
      | none => statObjFor true
    return some (.objectStat .manaValue obj)
  if l == "its mana value" || l == "that creature's mana value" || l == "that permanent's mana value" ||
      l == "that spell's mana value" || l == "the mana value of that spell" ||
      l == "the mana value of that creature" || l == "the mana value of that permanent" ||
      l == "that object's mana value" ||
      l == "that artifact's mana value" || l == "that enchantment's mana value" ||
      l == "that land's mana value" || l == "that planeswalker's mana value" ||
      l == "target's mana value" then
    let obj :=
      if l == "target's mana value" then .target (ctx.lastTargetSlot?.getD 0)
      else statObjFor (l != "its mana value")
    return some (.objectStat .manaValue obj)
  if l == "the mana value of the exiled card" then
    let obj := if ctx.lastSubject? == some .costPaidObjects then ObjectExpr.costPaidObjects else .linkedExile .this
    return some (.objectStat .manaValue obj)
  if l == "cards exiled with this permanent's mana value" ||
      l == "a card exiled with this permanent's mana value" then
    return some (.objectStat .manaValue (.linkedExile .this))
  if let some objRaw := sl.dropSuffixLow? "'s mana value" then
    if let some (obj, _) := parseObjWithCtx ctx objRaw then
      return some (.objectStat .manaValue obj)
  if let some (objRaw, statStr) := sl.splitLastLow? "'s " false then
    if let some sk := parseStatKind? statStr then
      if let some (obj, _) := parseObjWithCtx ctx objRaw then
        return some (.objectStat sk obj)
  return none

@[noinline] private def parseValueDirectMetric? (ctx : DiscourseCtx) (sl : LowerSlice) : Option ValueExpr := Id.run do
  let s := sl.orig
  let l := sl.low
  if let some whoRaw := sl.dropSuffixLow? " life total" then
    if let some (who, _) := parsePossessivePlayerWithCtx ctx whoRaw then
      return some (.playerMetric .life who)
  if l == "that much" && ctx.lastActionWasLife then
    if let some v := ctx.lastActionVar? then
      return some (.stepMetric .lifeChanged v)
  if (l == "that much" || l == "that many") && ctx.lastActionWasCounters then
    if let some v := ctx.lastActionVar? then
      return some (.stepMetric .countersChanged v)
  if let some rest := sl.dropPrefixLow? "the greatest mana value among " then
    if let some (obj, _) := parseObjWithCtx ctx rest then
      return some (.aggregate .max (.stat .manaValue) obj)
  if let some rest := sl.dropPrefixLow? "the number of colors among " then
    if let some (obj, _) := parseObjWithCtx ctx rest then
      return some (.colorCountAmong obj)
  if let some rest := sl.dropPrefixLow? "the number of card types among " then
    if let some (obj, _) := parseObjWithCtx ctx rest then
      return some (.cardTypeCount obj)
  if let some sm := ctx.resolveStepMetric? s then
    return some sm
  if l == "x" then return some .chosenX
  if l == "that many" || l == "that much" || l == "that amount" || l == "that amount of" ||
      l == "the damage dealt" || l == "the amount of damage dealt" ||
      l == "the amount of damage it dealt to that player" ||
      l == "the amount of damage this creature dealt to that player" ||
      l == "the amount of damage this permanent dealt to that player" then
    if l == "the damage dealt" || l == "the amount of damage dealt" ||
        l.startsWith "the amount of damage " then
      return some .eventAmount
    return some (match ctx.lastActionVar? with | some v => .stepMetric .movedCount v | none => .eventAmount)
  if let some rest := (sl.dropPrefixLow? "the number of times ").orElse
      (fun _ => (sl.dropPrefixLow? "an additional card for each time ").orElse
        (fun _ => sl.dropPrefixLow? "for each time ")) then
    if let some whoPre := (dropSuffixCI? rest " cast their commander from the command zone this game").orElse
        (fun _ => (dropSuffixCI? rest "'ve cast a commander from the command zone this game").orElse
          (fun _ => (dropSuffixCI? rest " cast a commander from the command zone this game").orElse
            (fun _ => dropSuffixCI? rest "'ve cast your commander from the command zone this game"))) then
      if let some (who, _) := parsePlayerWithCtx ctx whoPre then
        return some (.playerMetric .commanderCastCount who)
  if l == "that card's power" then
    match ctx.lastActionVar? with
    | some v => return some (.stepMetric .sumPower v)
    | none => pure ()
  if let some v := parseValueStatRef? ctx sl then
    return some v
  if l == "the amount of mana spent to cast this creature" ||
      l == "the amount of mana spent to cast this permanent" ||
      l == "the amount of mana spent to cast this spell" ||
      l == "the amount of mana spent to cast it" then
    return some (.manaSpent .this)
  if l == "the amount of mana spent to cast that spell" ||
      l == "the amount of mana spent to cast that object" then
    return some (.manaSpent .triggerSubject)
  if l == "the total power of those exiled cards" ||
      l == "the total power of the cards exiled this way" ||
      l == "the total power of cards exiled this way" then
    let obj := match ctx.lastActionVar? with | some v => .stepObjects v | none => .costPaidObjects
    return some (.aggregate .sum (.stat .power) obj)
  if l == "the total power of those objects" || l == "the total power of those creatures" then
    if let some v := ctx.lastActionVar? then
      return some (.aggregate .sum (.stat .power) (.stepObjects v))
  if l == "the total toughness of those objects" || l == "the total toughness of those creatures" then
    if let some v := ctx.lastActionVar? then
      return some (.aggregate .sum (.stat .toughness) (.stepObjects v))
  if let some rest := (sl.dropPrefixLow? "the amount of life ").orElse
      (fun _ => sl.dropPrefixLow? "the life ") then
    if let some whoStr := (dropSuffixCI? rest " have lost this turn").orElse
        (fun _ => dropSuffixCI? rest " lost this turn") then
      if let some (who, _) := parsePlayerWithCtx ctx whoStr then
        return some (.playerMetric .lifeLostThisTurn who)
    if let some whoStr := (dropSuffixCI? rest " have gained this turn").orElse
        (fun _ => dropSuffixCI? rest " gained this turn") then
      if let some (who, _) := parsePlayerWithCtx ctx whoStr then
        return some (.playerMetric .lifeGainedThisTurn who)
  if l == "the total mana value of those objects" || l == "the total mana value of those cards" ||
      l == "the total mana value of those exiled cards" ||
      l == "the total mana value of the cards exiled this way" || l == "the total mana value of cards exiled this way" ||
      l == "the total mana value of the cards milled this way" || l == "the total mana value of cards milled this way" ||
      l == "the total mana value of permanents destroyed this way" || l == "the total mana value of the permanents destroyed this way" ||
      l == "their total mana value" then
    let obj := match ctx.lastActionVar? with | some v => .stepObjects v | none => .triggerSubject
    return some (.aggregate .sum (.stat .manaValue) obj)
  if l == "the total mana value of other spells you've cast this turn" then
    return some (.playerMetric .otherSpellsManaValueThisTurn .you)
  if l == "the number of cards that changed zones this way" || l == "the number of cards drawn this way" ||
      l == "for each card drawn this way" || l == "card drawn this way" then
    return some (match ctx.lastActionVar? with | some v => .stepMetric .movedCardsCount v | none => .eventAmount)
  -- `Grothama, All-Devouring`: `"the amount of damage dealt to <obj> this turn by sources <who> controlled"`
  if let some dmgRest := sl.dropPrefixLow? "the amount of damage dealt to " then
    if let some (objStr, byRest0) := splitFirstUnquotedCI? dmgRest " this turn by sources " then
      if let some whoStr := (dropSuffixCI? byRest0 " controlled").orElse (fun _ => dropSuffixCI? byRest0 " control") then
        match parseObjWithCtx ctx objStr, parsePlayerWithCtx ctx whoStr with
        | some (obj, _), some (who, _) =>
          return some (.damageDealtToByPlayerThisTurn obj who)
        | _, _ => pure ()
    -- `Tangled Colony`: `"the amount of damage dealt to <obj> this turn"`
    if let some objStr := dropSuffixCI? dmgRest " this turn" then
      if let some (obj, _) := parseObjWithCtx ctx objStr then
        return some (.damageDealtToThisTurn obj)
  if l == "the number of cards moved this way" || l == "the number of creatures exiled this way" ||
      l == "the number of creatures destroyed this way" || l == "the number of permanents destroyed this way" then
    return some (match ctx.lastActionVar? with | some v => .stepMetric .movedCount v | none => .eventAmount)
  if l == "the excess damage dealt this way" || l == "that excess damage" then
    return some (.stepMetric .excessDamage (ctx.lastActionVar?.getD ⟨0⟩))
  if l == "the number of cards you've discarded this turn" then
    return some (.playerMetric .cardsDiscardedThisTurn .you)
  if l == "the number of those cards that are still exiled" then
    return some (.aggregate .count .one (.inZones .exile (.sameAs (.stepVar (ctx.lastActionVar?.getD ⟨0⟩)))))
  if l == "twice the number of those cards that are still exiled" then
    return some (.binary .mul (.const 2) (.aggregate .count .one (.inZones .exile (.sameAs (.stepVar (ctx.lastActionVar?.getD ⟨0⟩))))))
  if let some rest := (sl.dropPrefixLow? "the number of times ").orElse
      (fun _ => sl.dropPrefixLow? "for each time ") then
    if let some whoStr := (dropSuffixCI? rest " descended this turn").orElse
        (fun _ => (dropSuffixCI? rest " have descended this turn").orElse
          (fun _ => (dropSuffixCI? rest " has descended this turn").orElse
            (fun _ => dropSuffixCI? rest "'ve descended this turn"))) then
      if let some (who, ctx') := parsePlayerWithCtx ctx whoStr then
        if ctx'.slots.size == ctx.slots.size then
          return some (.playerMetric .timesDescendedThisTurn who)
  if let some rest := (sl.dropPrefixLow? "the number of creatures in ").orElse
      (fun _ => sl.dropPrefixLow? "for each creature in ") then
    if let some whoPre := dropSuffixCI? rest " party" then
      if let some (who, ctx') := parsePossessivePlayerWithCtx ctx whoPre then
        if ctx'.slots.size == ctx.slots.size then
          return some (.playerMetric .partySize who)
  if let some rest := (sl.dropPrefixLow? "the number of cards that were put into ").orElse
      (fun _ => sl.dropPrefixLow? "the number of cards put into ") then
    if let some whoStr := (dropSuffixCI? rest " graveyard from target player's library this turn").orElse
        (fun _ => (dropSuffixCI? rest " graveyard from that player's library this turn").orElse
          (fun _ => dropSuffixCI? rest " graveyard from their library this turn")) then
      if let some (who, _) := parsePossessivePlayerWithCtx ctx whoStr then
        return some (.playerMetric .cardsMilledThisTurn who)
  return none

@[noinline] private def parseValueTheNumberOf? (ctx : DiscourseCtx) (s rest : String) : Option ValueExpr := Id.run do
  let rSl := LowerSlice.of rest
  if let some whoStr := rSl.dropPrefixLow? "players matching " then
    if let some (who, _) := parsePlayerWithCtx ctx whoStr then
      return some (.playerMetric .one who)
  -- Filtered `"the number of <pred> destroyed/exiled/revealed/discarded/milled/sacrificed this way"`
  if ctx.lastActionVar?.isSome then
    if let some v := parseStepWayCountValue? ctx rest (filterNonCards := true) then
      return some v
  if rSl.low == "creatures you control of the chosen type" then
    let subRef : SubtypeRef := match ctx.lastActionVar? with | some v => .fromStep v | none => .chosenOnSource
    return some (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .hasSubtype subRef])))
  if let some onPart := (rSl.dropPrefixLow? "counters on ").orElse (fun _ => rSl.dropPrefixLow? "counter on ") then
    if let some (obj, _) := parseObjWithCtx ctx onPart then
      return some (.counterCount none obj)
  if let some (ctrPart, onPart) := (rSl.splitFirstLow? " counters on ").orElse (fun _ => rSl.splitFirstLow? " counter on ") then
    if let some (kind, _) := CounterKind.ofPrefix ((splitWordsRaw ctrPart).toList.map lower) then
      if let some (obj, _) := parseObjWithCtx ctx onPart then
        return some (.counterCount (some kind) obj)
  if let some attPart := rSl.dropSuffixLow? " attached to this permanent" then
    if let some np := parseNounPhrase attPart then
      return some (.aggregate .count .one (.inZones .battlefield (.all #[np.filter.pred, .attachedTo .this])))
  if let some atkPart := (rSl.dropSuffixLow? " attacking them").orElse
      (fun _ => (rSl.dropSuffixLow? " attacking that player").orElse
        (fun _ => rSl.dropSuffixLow? " attacking that opponent")) then
    if let some lp := ctx.lastPlayer? then
      if let some np := parseNounPhrase atkPart then
        return some (.aggregate .count .one (.inZones .battlefield (.all #[np.filter.pred, .combatRole (.attackingPlayer lp)])))
  if let some handRest := rSl.dropPrefixLow? "cards in " then
    if let some whoRaw := dropSuffixCI? handRest " hand" then
      if let some (who, c1) := parsePossessivePlayerWithCtx ctx whoRaw then
        if c1.slots.size == ctx.slots.size then
          return some (.playerMetric .handSize who)
    if let some whoRaw := dropSuffixCI? handRest " graveyard" then
      if let some (who, c1) := parsePossessivePlayerWithCtx ctx whoRaw then
        if c1.slots.size == ctx.slots.size then
          return some (.playerMetric .graveyardSize who)
    if let some whoRaw := dropSuffixCI? handRest " library" then
      if let some (who, c1) := parsePossessivePlayerWithCtx ctx whoRaw then
        if c1.slots.size == ctx.slots.size then
          return some (.playerMetric .librarySize who)
  if rSl.startsWithLow "cards in " || rSl.low == "opponents you have" || rSl.low == "opponents" then
    if let some v := parseValueExpr s then
      return some v
  if let some (obj, _) := parseObjWithCtx ctx rest then
    return some (.aggregate .count .one obj)
  return none

/-- Parse a `ValueExpr` with `DiscourseCtx` support (including `"that many"`,
`"that much"`, `"excess damage dealt this way"`, `"its power"`, `"twice its power"`,
`"target's loyalty"`, `"the number of ..."`, `"one plus ..."`, etc.). -/
partial def parseValueWithCtx (ctx : DiscourseCtx) (raw : String) : Option ValueExpr := Id.run do
  let sl := LowerSlice.ofClean raw
  let s := sl.orig
  if let some (a, b) := sl.splitFirstLow? " plus " then
    match parseValueWithCtx ctx a, parseValueWithCtx ctx b with
    | some va, some vb => return some (.binary .add va vb)
    | _, _ => pure ()
  if sl.low == "the difference" then
    if let some (a, b) := ctx.lastCmpDiff? then
      return some (.binary .sub a b)
  if let some diffRest := sl.dropPrefixLow? "the difference between " then
    let dl := lower diffRest
    if dl == "the chosen creatures' powers" || dl == "those creatures' powers" ||
        dl == "their powers" then
      let v := ctx.lastActionVar?.getD ⟨0⟩
      return some (.stepMetric .powerDiff v)
    if let some (a, b0) := splitFirstUnquotedCI? diffRest " and " then
      let b :=
        if lower (cleanClause b0) == "toughness" then
          match dropSuffixCI? a " power" with
          | some poss => poss ++ " toughness"
          | none => b0
        else b0
      match parseValueWithCtx ctx a, parseValueWithCtx ctx b with
      | some va, some vb => return some (.binary .absDiff va vb)
      | _, _ => pure ()
  if let some twiceRest := sl.dropPrefixLow? "twice " then
    if let some v := parseValueWithCtx ctx twiceRest then
      return some (.binary .mul (.const 2) v)
  if let some halfRest := sl.dropPrefixLow? "half " then
    if let some inner := (dropSuffixCI? halfRest ", rounded up").orElse (fun _ => dropSuffixCI? halfRest " rounded up") then
      if let some v := parseValueWithCtx ctx inner then
        return some (.binary .divCeil v (.const 2))
    if let some inner := (dropSuffixCI? halfRest ", rounded down").orElse (fun _ => dropSuffixCI? halfRest " rounded down") then
      if let some v := parseValueWithCtx ctx inner then
        return some (.binary .divFloor v (.const 2))
  if let some v := parseValueDirectMetric? ctx sl then
    return some v
  if let some rest := sl.dropPrefixLow? "the total number of " then
    if let some predStr := dropSuffixCI? rest " you own in exile and in your graveyard" then
      if let some np := parseNounPhrase predStr then
        return some (.binary .add
          (.aggregate .count .one (.inZones .exile (ObjectPred.andAll #[np.filter.pred, .ownedBy .you])))
          (.aggregate .count .one (.inZones .yourGraveyard np.filter.pred)))
  if let some rest := sl.dropPrefixLow? "the number of " then
    if let some v := parseValueTheNumberOf? ctx s rest then
      return some v
  if let some eachRest := sl.dropPrefixLow? "for each " then
    if let some v := parseStepWayCountValue? ctx eachRest then
      return some v
    if let some v := parseValueTheNumberOf? ctx s eachRest then
      return some v
  if let some v := parseStepWayCountValue? ctx s then
    return some v
  if let some n := parseNatWord? s then
    return some (.const (Int.ofNat n))
  if ctx.isTrigger && ctx.lastActionVar?.isNone then
    if let some gRest := sl.dropPrefixLow? "the greatest " then
      if let some (statStr, objStr) := splitFirstCI? gRest " among " then
        let oLow := lower (cleanClause objStr)
        if oLow == "those creatures" || oLow == "those objects" || oLow == "those permanents" then
          if let some sk := parseStatKind? statStr then
            return some (.aggregate .max (.stat sk) .triggerSubject)
  if let some v := parseValueExpr s then
    return some v
  return none

/-- Divided-damage target-cap parser (CR 601.2d). -/
def parseDividedMaxTargets? (raw : String) : Option (Nat × TargetDomain) :=
  let cleaned := cleanClause raw
  let l := lower cleaned
  let slotDom? : Option TargetDomain :=
    (parseTargetSlot cleaned).map TargetSlot.domain
    |>.orElse fun _ =>
      (dropPrefixCI? cleaned "one, two, or three ").bind fun rest =>
        (parseTargetSlot ("up to three " ++ rest)).map TargetSlot.domain
  let dom : TargetDomain :=
    match slotDom? with
    | some d => d
    | none =>
      if l.contains "creature" && l.contains "planeswalker" then
        .object .battlefield (.any #[.hasType .creature, .hasType .planeswalker])
      else if l.contains "creature" then
        .object .battlefield (.hasType .creature)
      else .anyTarget
  if l.contains "any number of" then
    some (0, dom)
  else if l.contains "one, two, or three" || l.contains "up to three" || l.contains "up to 3" then
    some (3, dom)
  else if l.contains "one or two" || l.contains "up to two" || l.contains "up to 2" then
    some (2, dom)
  else if l.contains "one target" || l.contains "up to one" || l.contains "up to 1" then
    some (1, dom)
  else if let some r := dropPrefixCI? l "up to " then
    let w := (splitWordsRaw r).getD 0 ""
    (parseNatWord? w).map fun n => (n, dom)
  else none

end Mtg.Engine.Parser
