import Mtg.Engine.Card.Parser.ExprNounValue

/-!
# Stage-4 Duration & Turn-History Grammar (`ExprDurationHistory`)

Compositional Oracle parsers for `EventHistoryPred` (`parseTurnHistory?`) and
`DurationExpr` (`parseDuration`, CR 611.2a–b), decoupled from the noun/value
and condition grammars.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

@[noinline] private def parseTurnHistoryZoneChange? (bSl : LowerSlice)
    (isLastTurn : Bool) : Option EventHistoryPred := Id.run do
  let wrap (who : PlayerFilter) (pat : EventPattern) : EventHistoryPred :=
    if isLastTurn then .eventOccurredLastTurn who pat else .eventOccurredThisTurn who pat
  if let some (npStr, underStr) := bSl.splitFirstLow? " died under " false then
    let whoStr := (dropSuffixCI? underStr "'s control").getD
      ((dropSuffixCI? underStr " control").getD underStr)
    if let some pf := parsePlayerFilter? whoStr then
      if let some (cntStr, restNp) := splitFirstCI? npStr " or more " then
        match parseNatWord? cntStr, parseNounPhrase restNp with
        | some n, some np =>
          return some (wrap .any (.permanentDied (ObjectPred.andAll #[np.filter.pred, .controlledBy pf]) n))
        | _, _ => pure ()
      if let some np := parseNounPhrase npStr then
        return some (wrap .any (.permanentDied (ObjectPred.andAll #[np.filter.pred, .controlledBy pf]) 1))
  if let some npStr := bSl.dropSuffixLow? " died" then
    if let some (cntStr, restNp) := splitFirstCI? npStr " or more " then
      match parseNatWord? cntStr, parseNounPhrase restNp with
      | some n, some np => return some (wrap .any (.permanentDied np.filter.pred n))
      | _, _ => pure ()
    return (parseNounPhrase npStr).map fun np => wrap .any (.permanentDied np.filter.pred 1)
  if let some npStr := (bSl.dropSuffixLow? " were put into exile").orElse
      (fun _ => (bSl.dropSuffixLow? " was put into exile").orElse
        (fun _ => (bSl.dropSuffixLow? " were exiled").orElse
          (fun _ => bSl.dropSuffixLow? " was exiled"))) then
    let cleanNp := (dropPrefixCI? npStr "one or more ").getD npStr
    let cLow := lower cleanNp
    if cLow == "card" || cLow == "cards" then
      return some (wrap .any (.cardExiled (.isKind .card)))
    if let some np := parseNounPhrase cleanNp then
      return some (wrap .any (.cardExiled np.filter.pred))
  if let some (npStr, gyStr) := bSl.splitFirstLow? " left " false then
    let gyLow := lower gyStr
    if gyLow != "the battlefield" then
      let who? : Option PlayerFilter :=
        if gyLow == "your graveyard" then some .you
        else if gyLow == "a graveyard" || gyLow == "any graveyard" then some .any
        else if gyLow == "an opponent's graveyard" then some .opponent
        else if let some pre := dropSuffixCI? gyStr "'s graveyard" then parsePlayerFilter? pre
        else none
      if let some pf := who? then
        let (cleanNp, minCnt) : String × Nat :=
          match splitFirstCI? npStr " or more " with
          | some (cntStr, restNp) =>
            match parseNatWord? cntStr with
            | some n => (restNp, n)
            | none => ((dropPrefixCI? npStr "one or more ").getD npStr, 1)
          | none => ((dropPrefixCI? npStr "one or more ").getD npStr, 1)
        let cLow := lower cleanNp
        if cLow == "a card" || cLow == "card" || cLow == "cards" then
          return some (wrap pf (.cardLeftGraveyard (.isKind .card) minCnt))
        if let some np := parseNounPhrase cleanNp then
          return some (wrap pf (.cardLeftGraveyard np.filter.pred minCnt))
  if let some (npStr, underStr) := bSl.splitFirstLow? " left the battlefield under " false then
    let whoStr := (dropSuffixCI? underStr "'s control").getD
      ((dropSuffixCI? underStr " control").getD underStr)
    match parseNounPhrase npStr, parsePlayerFilter? whoStr with
    | some np, some pf =>
      return some (wrap .any (.permanentLeftBattlefield (ObjectPred.andAll #[np.filter.pred, .controlledBy pf])))
    | _, _ => pure ()
  if let some npStr := bSl.dropSuffixLow? " left the battlefield" then
    return (parseNounPhrase npStr).map fun np => wrap .any (.permanentLeftBattlefield np.filter.pred)
  let parseEnteredCounted (npStr : String) : Option (ObjectPred × Nat) :=
    match splitFirstCI? npStr " or more " with
    | some (cntStr, restNp) =>
      match parseNatWord? cntStr, parseNounPhrase restNp with
      | some n, some np => some (np.filter.pred, n)
      | _, _ => none
    | none =>
      (parseNounPhrase npStr).map fun np => (np.filter.pred, 1)
  if let some (npStr, underStr) := bSl.splitFirstLow? " enter the battlefield under " false then
    let whoStr := (dropSuffixCI? underStr "'s control").getD
      ((dropSuffixCI? underStr " control").getD underStr)
    let npCore := (dropPrefixCI? npStr "you had ").getD npStr
    match parseEnteredCounted npCore, parsePlayerFilter? whoStr with
    | some (pred, n), some pf => return some (wrap pf (.permanentEntered pred n))
    | _, _ => pure ()
  if let some (npStr, underStr) := bSl.splitFirstLow? " enter under " false then
    let whoStr := (dropSuffixCI? underStr "'s control").getD
      ((dropSuffixCI? underStr " control").getD underStr)
    let npCore := (dropPrefixCI? npStr "you had ").getD npStr
    match parseEnteredCounted npCore, parsePlayerFilter? whoStr with
    | some (pred, n), some pf => return some (wrap pf (.permanentEntered pred n))
    | _, _ => pure ()
  if let some (npStr, underStr) := (bSl.splitFirstLow? " entered the battlefield face down under " false).orElse
      (fun _ => bSl.splitFirstLow? " entered face down under " false) then
    let whoStr := (dropSuffixCI? underStr "'s control").getD
      ((dropSuffixCI? underStr " control").getD underStr)
    match parseEnteredCounted npStr, parsePlayerFilter? whoStr with
    | some (pred, n), some pf =>
      return some (wrap pf (.permanentEntered (ObjectPred.andAll (rankObjectPreds #[pred, .isFaceDown true])) n))
    | _, _ => pure ()
  if let some npStr := (bSl.dropSuffixLow? " entered the battlefield face down").orElse
      (fun _ => bSl.dropSuffixLow? " entered face down") then
    return (parseEnteredCounted npStr).map fun (pred, n) =>
      wrap .any (.permanentEntered (ObjectPred.andAll (rankObjectPreds #[pred, .isFaceDown true])) n)
  if let some (npStr, underStr) := bSl.splitFirstLow? " entered under " false then
    let whoStr := (dropSuffixCI? underStr "'s control").getD
      ((dropSuffixCI? underStr " control").getD underStr)
    match parseEnteredCounted npStr, parsePlayerFilter? whoStr with
    | some (pred, n), some pf => return some (wrap pf (.permanentEntered pred n))
    | _, _ => pure ()
  if let some (npStr, underStr) := bSl.splitFirstLow? " entered the battlefield under " false then
    let whoStr := (dropSuffixCI? underStr "'s control").getD
      ((dropSuffixCI? underStr " control").getD underStr)
    match parseEnteredCounted npStr, parsePlayerFilter? whoStr with
    | some (pred, n), some pf => return some (wrap pf (.permanentEntered pred n))
    | _, _ => pure ()
  if let some npStr := bSl.dropSuffixLow? " entered the battlefield" then
    return (parseEnteredCounted npStr).map fun (pred, n) => wrap .any (.permanentEntered pred n)
  if let some npStr := bSl.dropSuffixLow? " entered" then
    return (parseEnteredCounted npStr).map fun (pred, n) => wrap .any (.permanentEntered pred n)
  return none

@[noinline] private def parseTurnHistoryPlayerAction? (bSl : LowerSlice)
    (isLastTurn : Bool) : Option EventHistoryPred := Id.run do
  let wrap (who : PlayerFilter) (pat : EventPattern) : EventHistoryPred :=
    if isLastTurn then .eventOccurredLastTurn who pat else .eventOccurredThisTurn who pat
  if let some (whoStr, turnRest) := bSl.splitFirstLow? " turned " false then
    if let some subjStr := dropSuffixCI? turnRest " face up" then
      match parsePlayerFilter? whoStr, parseNounPhrase subjStr with
      | some pf, some np =>
        let pred := if np.filter.pred == .anyObject then .anyObject else np.filter.pred
        return some (wrap pf (.turnedFaceUp pred))
      | _, _ => pure ()
  if let some subjStr := bSl.dropSuffixLow? " was turned face up" then
    if let some np := parseNounPhrase subjStr then
      let pred := if np.filter.pred == .anyObject then .anyObject else np.filter.pred
      return some (wrap .any (.turnedFaceUp pred))
  if let some (whoStr, npStr) := bSl.splitFirstLow? " attacked with " false then
    if let some pf := parsePlayerFilter? whoStr then
      if let some (cntStr, restNp) := splitFirstCI? npStr " or more " then
        match parseNatWord? cntStr, parseNounPhrase restNp with
        | some n, some np => return some (wrap pf (.attackedWith np.filter.pred n))
        | _, _ => pure ()
      if let some np := parseNounPhrase npStr then
        return some (wrap pf (.attackedWith np.filter.pred 1))
  if let some whoStr := bSl.dropSuffixLow? " attacked" then
    if let some pf := parsePlayerFilter? whoStr then
      return some (wrap pf (.attackedWith .anyObject 1))

  if bSl.low == "a spell was warped" || bSl.low == "a spell was cast for its warp cost" then
    return some (wrap .any (.castSpell .anyObject none (warpedOnly := true)))

  if let some (whoStr, npStr0) := bSl.splitFirstLow? " cast " false then
    let (npStr, notFromZ?, fromZ?) : String × Option ZoneKind × Option ZoneKind :=
      match (dropSuffixCI? npStr0 " from anywhere other than your hand").orElse
          (fun _ => dropSuffixCI? npStr0 " from anywhere other than their hand") with
      | some pre => (pre, some .hand, none)
      | none =>
        match (dropSuffixCI? npStr0 " from your hand").orElse
            (fun _ => dropSuffixCI? npStr0 " from their hand") with
        | some pre => (pre, none, some .hand)
        | none => (npStr0, none, none)
    match parsePlayerFilter? whoStr, parseNounPhrase npStr with
    | some pf, some np =>
      let sp := match np.filter.pred with
        | .isKind .spell => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
        | other => other
      return some (wrap pf (.castSpell sp notFromZ? false fromZ?))
    | _, _ => pure ()

  if let some whoStr := (bSl.dropSuffixLow? " committed a crime").orElse
      (fun _ => (bSl.dropSuffixLow? " commit a crime").orElse (fun _ => bSl.dropSuffixLow? " commits a crime")) then
    if let some pf := parsePlayerFilter? whoStr then
      return some (wrap pf .committedCrime)

  if let some whoStr := (bSl.dropSuffixLow? " searched their library").orElse
      (fun _ => (bSl.dropSuffixLow? " searched his or her library").orElse
        (fun _ => bSl.dropSuffixLow? " searched your library")) then
    if let some pf := parsePlayerFilter? whoStr then
      return some (wrap pf .searchedLibrary)

  if let some (whoStr, npStr0) := bSl.splitFirstLow? " played " false then
    let (npStr, notFromZ?) : String × Option ZoneKind :=
      match (dropSuffixCI? npStr0 " from anywhere other than your hand").orElse
          (fun _ => dropSuffixCI? npStr0 " from anywhere other than their hand") with
      | some pre => (pre, some .hand)
      | none => (npStr0, none)
    match parsePlayerFilter? whoStr, parseNounPhrase npStr with
    | some pf, some np =>
      return some (wrap pf (.playedLand np.filter.pred notFromZ?))
    | _, _ => pure ()

  if let some (whoStr, rest) := bSl.splitFirstLow? " drew " false then
    if let some pf := parsePlayerFilter? whoStr then
      let rl := lower rest
      if rl == "a card" then return some (wrap pf (.drewCard 1))
      if let some cntStr := dropSuffixCI? rest " or more cards" then
        if let some n := parseNatWord? cntStr then return some (wrap pf (.drewCard n))

  if let some (whoStr, npStr) := bSl.splitFirstLow? " discarded " false then
    if let some pf := parsePlayerFilter? whoStr then
      if lower npStr == "a card" then return some (wrap pf (.discardedCard .anyObject))
      if let some np := parseNounPhrase npStr then
        return some (wrap pf (.discardedCard np.filter.pred))

  if let some (whoStr, npStr) := bSl.splitFirstLow? " sacrificed " false then
    if let some pf := parsePlayerFilter? whoStr then
      if lower npStr == "a permanent" then return some (wrap pf (.sacrificedPermanent .anyObject))
      if let some np := parseNounPhrase npStr then
        return some (wrap pf (.sacrificedPermanent np.filter.pred))

  if let some (whoStr, rest) := bSl.splitFirstLow? " milled " false then
    if let some pf := parsePlayerFilter? whoStr then
      let rl := lower rest
      if rl == "a card" then return some (wrap pf (.milledCard 1))
      if let some cntStr := dropSuffixCI? rest " or more cards" then
        if let some n := parseNatWord? cntStr then return some (wrap pf (.milledCard n))

  if let some (whoStr, rest) := bSl.splitFirstLow? " gained " false then
    if let some pf := parsePlayerFilter? whoStr then
      if lower rest == "life" then return some (wrap pf (.gainedLife 1))
      if let some cntStr := dropSuffixCI? rest " or more life" then
        if let some n := parseNatWord? cntStr then return some (wrap pf (.gainedLife n))

  if let some (whoStr, rest) := bSl.splitFirstLow? " lost " false then
    if let some pf := parsePlayerFilter? whoStr then
      if lower rest == "life" then return some (wrap pf (.lostLife 1))
      if let some cntStr := dropSuffixCI? rest " or more life" then
        if let some n := parseNatWord? cntStr then return some (wrap pf (.lostLife n))

  return none

@[noinline] private def parseTurnHistoryDamageMisc? (bSl : LowerSlice)
    (isLastTurn : Bool) : Option EventHistoryPred := Id.run do
  let wrap (who : PlayerFilter) (pat : EventPattern) : EventHistoryPred :=
    if isLastTurn then .eventOccurredLastTurn who pat else .eventOccurredThisTurn who pat
  for mid in #[" were dealt ", " was dealt ", " has been dealt ", " have been dealt "] do
    if let some (whoStr, rest0) := bSl.splitFirstLow? mid false then
      if let some pf := parsePlayerFilter? whoStr then
        let (rest1, srcPred?) : String × Option ObjectPred :=
          match splitLastCI? rest0 " by " with
          | some (lhs, srcStr) =>
            match parseNounPhrase srcStr with
            | some np => (lhs, some np.filter.pred)
            | none => (rest0, none)
          | none => (rest0, none)
        let (rest2, combatOnly, noncombatOnly) : Option String × Bool × Bool :=
          if let some pre := dropSuffixCI? rest1 " combat damage" then (some pre, true, false)
          else if lower rest1 == "combat damage" then (some "", true, false)
          else if let some pre := dropSuffixCI? rest1 " noncombat damage" then (some pre, false, true)
          else if lower rest1 == "noncombat damage" then (some "", false, true)
          else if let some pre := dropSuffixCI? rest1 " damage" then (some pre, false, false)
          else if lower rest1 == "damage" then (some "", false, false)
          else (none, false, false)
        if let some amtPart := rest2 then
          if amtPart.trimAscii.isEmpty then
            return some (wrap pf (.dealtDamage combatOnly noncombatOnly 1 srcPred?))
          else if let some nStr := dropSuffixCI? amtPart " or more" then
            if let some n := parseNatWord? nStr then
              return some (wrap pf (.dealtDamage combatOnly noncombatOnly n srcPred?))

  if let some whoStr := (bSl.dropSuffixLow? " activated a loyalty ability of a planeswalker").orElse
      (fun _ => bSl.dropSuffixLow? " activated a loyalty ability") then
    if let some pf := parsePlayerFilter? whoStr then
      return some (wrap pf .activatedLoyalty)
  if let some whoStr := bSl.dropSuffixLow? " proliferated" then
    if let some pf := parsePlayerFilter? whoStr then
      return some (wrap pf .proliferated)
  for (sfx, k) in [(" waterbent", BendingKind.waterbend), (" earthbent", .earthbend), (" firebent", .firebend), (" airbent", .airbend)] do
    if let some whoStr := bSl.dropSuffixLow? sfx then
      if let some pf := parsePlayerFilter? whoStr then
        return some (wrap pf (.bent k))
  if let some whoStr := bSl.dropSuffixLow? " faced a dilemma" then
    if let some pf := parsePlayerFilter? whoStr then
      return some (wrap pf (.facedDilemma 1))
  if let some (whoStr, rest) := bSl.splitFirstLow? " faced " false then
    if let some pf := parsePlayerFilter? whoStr then
      if let some nStr := dropSuffixCI? rest " or more dilemmas" then
        if let some n := parseNatWord? nStr then
          return some (wrap pf (.facedDilemma n))
  if let some whoStr := (bSl.dropSuffixLow? " has descended").orElse
      (fun _ => (bSl.dropSuffixLow? " have descended").orElse
        (fun _ => (bSl.dropSuffixLow? "'ve descended").orElse
          (fun _ => bSl.dropSuffixLow? " descended"))) then
    if let some pf := parsePlayerFilter? whoStr then
      return some (wrap pf (.descended 1))
  if let some (whoStr, rest) := (bSl.splitFirstLow? " has descended " false).orElse
      (fun _ => (bSl.splitFirstLow? " have descended " false).orElse
        (fun _ => (bSl.splitFirstLow? "'ve descended " false).orElse
          (fun _ => bSl.splitFirstLow? " descended " false))) then
    if let some pf := parsePlayerFilter? whoStr then
      if let some nStr := dropSuffixCI? rest " or more times" then
        if let some n := parseNatWord? nStr then
          if n > 0 then
            return some (wrap pf (.descended n))
  if let some (npStr, handRest) := (bSl.splitFirstLow? " was returned to " false).orElse
      (fun _ => bSl.splitFirstLow? " were returned to " false) then
    if let some whoPre := (dropSuffixCI? handRest " hand from the battlefield").orElse
        (fun _ => dropSuffixCI? handRest " hand") then
      let whoStr := (dropSuffixCI? whoPre "'s").getD whoPre
      match parseNounPhrase npStr, parsePlayerFilter? whoStr with
      | some np, some pf => return some (wrap pf (.permanentReturnedToHand np.filter.pred))
      | _, _ => pure ()
  if let some (whoStr, subStr) := bSl.splitFirstLow? " beheld " false then
    if let some pf := parsePlayerFilter? whoStr then
      let subStr := (dropPrefixCI? subStr "an ").getD ((dropPrefixCI? subStr "a ").getD subStr)
      if let some sub := CardSubtype.ofOracle? subStr then
        return some (wrap pf (.beheld sub))

  return none

/-- Parse a turn-history condition clause ending in `"this turn"` or `"last turn"`. -/
def parseTurnHistory? (raw : String) : Option EventHistoryPred := Id.run do
  let sl := LowerSlice.ofClean raw
  let low := sl.low
  if low == "a player attacked you during their last turn" then
    return some .playerAttackedYouLastTurn
  if low == "you've scried this turn" || low == "you scried this turn" then
    return some (.scriedThisTurn .you)
  if low == "you've surveilled this turn" || low == "you surveilled this turn" then
    return some (.surveilledThisTurn .you)
  if let some pre := sl.dropSuffixLow? " scried this turn" then
    if let some pf := parsePlayerFilter? pre then return some (.scriedThisTurn pf)
  if let some pre := sl.dropSuffixLow? " surveilled this turn" then
    if let some pf := parsePlayerFilter? pre then return some (.surveilledThisTurn pf)
  if let some rest := sl.dropPrefixLow? "this ability has been activated " then
    if let some nStr := dropSuffixCI? rest " or more times this turn" then
      if let some n := parseNatWord? nStr then
        return some (.thisAbilityActivatedAtLeastThisTurn n)

  let (body0, isLastTurn) ←
    match sl.dropSuffixLow? " last turn" with
    | some b => (b, true)
    | none =>
      match sl.dropSuffixLow? " this turn" with
      | some b => (b, false)
      | none => return none
  let body :=
    let b1 :=
      match dropPrefixCI? body0 "you've " with
      | some r => "you " ++ r
      | none =>
        match dropPrefixCI? body0 "you have " with
        | some r => "you " ++ r
        | none => body0
    b1.replace " drawn " " drew "
  let bSl := LowerSlice.of body
  if let some r := parseTurnHistoryZoneChange? bSl isLastTurn then return some r
  if let some r := parseTurnHistoryPlayerAction? bSl isLastTurn then return some r
  return parseTurnHistoryDamageMisc? bSl isLastTurn

/-- Stage-4 compositional Oracle duration parser (`DurationExpr`, CR 611.2a–b). -/
def parseDuration (raw : String) : Option DurationExpr := Id.run do
  let sl := LowerSlice.ofClean raw
  let low := sl.low
  if low == "until end of turn" then return some .untilEndOfTurn
  if low == "until end of combat" then return some .untilEndOfCombat
  if low == "during that combat" || low == "that combat" then return some .duringNextCombat
  if low == "during its controller's next untap step" ||
      low == "during their controllers' next untap steps" ||
      low == "during their controller's next untap step" then
    return some .untilControllersNextUntap
  if low == "for the rest of the game" then return some .indefinite
  if low == "until your next turn" then return some (.untilNextTurnOf .you)
  if low == "until the end of your next turn" || low == "until end of your next turn" then
    return some (.untilEndOfNextTurnOf .you)
  if low == "until end of combat on your next turn" || low == "until the end of combat on your next turn" then
    return some (.untilEndOfStepOnNextTurnOf .you .endOfCombat)
  if let some rest := (sl.dropPrefixLow? "until end of ").orElse (fun _ => sl.dropPrefixLow? "until the end of ") then
    if let some (stepStr, turnStr) := splitFirstCI? rest " on " then
      if let some st := (if lower stepStr == "combat" then some Step.endOfCombat else parseStep? stepStr) then
        if lower turnStr == "your next turn" then
          return some (.untilEndOfStepOnNextTurnOf .you st)
        if let some whoStr := dropSuffixCI? turnStr "'s next turn" then
          if let some who := parsePlayerExpr? whoStr then
            return some (.untilEndOfStepOnNextTurnOf who st)
  if let some stepStr := sl.dropPrefixLow? "until your next " then
    if let some st := parseStep? stepStr then
      return some (.untilYourNextStep st)
  if let some objStr := sl.dropPrefixLow? "until you exile another card with " then
    if let some obj := parseObjectExpr? objStr then
      return some (.untilAnotherExiledWith obj)

  if let some rest := (sl.dropPrefixLow? "until the end of ").orElse (fun _ => sl.dropPrefixLow? "until end of ") then
    if let some whoStr := dropSuffixCI? rest "'s next turn" then
      return (parsePlayerExpr? whoStr).map DurationExpr.untilEndOfNextTurnOf
    if let some sp := parseStepOrPhase? rest then
      return some (.untilEndOfStepOrPhase sp)

  if let some rest := sl.dropPrefixLow? "during " then
    if let some whoStr := dropSuffixCI? rest "'s next turn" then
      return (parsePlayerExpr? whoStr).map DurationExpr.duringNextTurnOf

  if let some rest := sl.dropPrefixLow? "until " then
    if let some nextStep := dropPrefixCI? rest "the next " then
      if let some sp := parseStepOrPhase? nextStep then
        return some (.untilStepOrPhase sp)
    if let some whoStr := dropSuffixCI? rest "'s next turn" then
      return (parsePlayerExpr? whoStr).map DurationExpr.untilNextTurnOf
    if let some (whoStr, stepStr) := splitFirstCI? rest "'s next " then
      match parsePlayerExpr? whoStr, parseStep? stepStr with
      | some p, some st => return some (.untilNextStepOf p st)
      | _, _ => pure ()
    if let some objStr := dropSuffixCI? rest " leaves the battlefield" then
      return (parseObjectExpr? objStr).map DurationExpr.untilLeavesBattlefield
    if let some sp := parseStepOrPhase? rest then
      return some (.untilStepOrPhase sp)

  let asLong? := (sl.dropPrefixLow? "for as long as ").orElse fun _ =>
    (sl.dropPrefixLow? "as long as ").orElse fun _ => sl.dropPrefixLow? "while "
  if let some rest := asLong? then
    let rSl := LowerSlice.of rest
    if rSl.low == "you're the monarch" || rSl.low == "you are the monarch" then
      return some (.whilePlayerIsMonarch .you)
    if let some whoStr := (rSl.dropSuffixLow? "'re the monarch").orElse
        (fun _ => (rSl.dropSuffixLow? " are the monarch").orElse
          (fun _ => rSl.dropSuffixLow? " is the monarch")) then
      let wLow := lower (cleanClause whoStr)
      if wLow == "they" || wLow == "that player" || wLow == "that opponent" then
        return some (.whilePlayerIsMonarch (.triggerPlayer .actor))
      if let some who := parsePlayerExpr? whoStr then
        return some (.whilePlayerIsMonarch who)
    if let some objStr := rSl.dropSuffixLow? " remains on the battlefield" then
      return (parseObjectExpr? objStr).map (DurationExpr.whileInZone · .battlefield)
    if let some objStr := rSl.dropSuffixLow? " remains tapped" then
      return (parseObjectExpr? objStr).map DurationExpr.whileTapped
    if let some objStr := rSl.dropSuffixLow? " remains face up" then
      return (parseObjectExpr? objStr).map DurationExpr.whileFaceUp
    if let some objStr := rSl.dropSuffixLow? " remains exiled" then
      return (parseObjectExpr? objStr).map (DurationExpr.whileInZone · .exile)
    if let some (attStr, hostStr) := (rSl.splitFirstLow? " remains attached to " false).orElse
        (fun _ => rSl.splitFirstLow? " is attached to " false) then
      let att? : Option ObjectExpr :=
        if isSelfObjectPhrase attStr then some .this
        else if let some a := parseSimpleObjectExpr? attStr then some a
        else
          let al := lower (cleanClause attStr)
          if al == "that aura" || al == "that equipment" || al == "that attachment" then some .triggerAttachment
          else parseObjectExpr? attStr
      let host? : Option ObjectExpr :=
        let hl := lower (cleanClause hostStr)
        if hl == "it" || hl == "that creature" || hl == "that permanent" || hl == "that object" then some .triggerSubject
        else parseObjectExpr? hostStr
      match att?, host? with
      | some att, some host => return some (.whileAttached att host)
      | _, _ => pure ()
    if let some (objStr, zStr) := rSl.splitLastLow? " remains in " false then
      match parseObjectExpr? objStr, parseZoneKind? zStr with
      | some obj, some z => return some (.whileInZone obj z)
      | _, _ => pure ()
    if let some (whoStr, objStr) := (rSl.splitFirstLow? " control " false).orElse
        (fun _ => rSl.splitFirstLow? " controls " false) then
      match parsePlayerExpr? whoStr, parseObjectExpr? objStr with
      | some who, some obj => return some (.whileControlledBy obj who)
      | _, _ => pure ()
    if let some (subjStr, cntStr) := (rSl.splitFirstLow? " has " false).orElse
        (fun _ => rSl.splitFirstLow? " have " false) then
      let hasOnIt := (lower cntStr).endsWith " on it"
      let cntCore := (dropSuffixCI? cntStr " on it").getD cntStr
      if let some (_, k, _) := CounterKind.matchPhrase ((splitWords cntCore).toList.map lower) then
        if !hasOnIt then
          if let some who := parsePlayerExpr? subjStr then
            return some (.whilePlayerHasCounter who k)
        if let some obj := parseObjectExpr? subjStr then
          return some (.whileHasCounter obj k)

  return none

end Mtg.Engine.Parser
