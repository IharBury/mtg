import Mtg.Engine.Card.Parser.ExprValueHelpers

/-!
# Stage-4 Noun-Phrase, Object-Expression & Value-Expression Grammar (`ExprNounValue`)

Compositional Oracle parsers for `ParsedNounPhrase`, `ObjectExpr`, `ValueExpr`,
comparison bounds, and counter/P/T/stat primitives.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### Factored `@[noinline]` Helpers for `parseThatClause?` & `peelNounTrailingClauses` -/

@[noinline] private def parseThatClauseExactAndHistory? (sl : LowerSlice) : Option ObjectPred :=
  let low := sl.low
  if low == "'s not historic" || low == "is not historic" || low == "isn't historic" ||
      low == "are not historic" || low == "aren't historic" then
    some (.not ObjectPred.historic)
  else if low == "was cast" || low == "were cast" then some .wasCast
  else if low == "is this permanent" || low == "is this creature" || low == "is this" then
    some (.sameAs .this)
  else if low == "is that object" || low == "is that creature" || low == "is that permanent" then
    some (.sameAs .triggerSubject)
  else if low == "is one of those objects" then
    some (.sameAs (.stepVar ⟨0⟩))
  else if low == "isn't permanent you control" || low == "isn't a permanent you control" ||
      low == "aren't permanents you control" then
    some (.not (.controlledBy .you))
  else if low == "you've put a counter on this turn" ||
      low == "you've put one or more counters on this turn" ||
      low == "you put a counter on this turn" ||
      low == "you put one or more counters on this turn" then
    some (.history (.receivedCounterThisTurn none (some .you)))
  else if low == "you've put one or more +1/+1 counters on this turn" ||
      low == "you've put a +1/+1 counter on this turn" then
    some (.history (.receivedCounterThisTurn (some .plusOnePlusOne) (some .you)))
  else if low == "was put there from the battlefield this turn" ||
      low == "were put there from the battlefield this turn" then
    some (.history .putIntoGraveyardFromBattlefieldThisTurn)
  else if low == "was put there from anywhere this turn" ||
      low == "were put there from anywhere this turn" ||
      low == "was put there this turn" ||
      low == "were put there this turn" then
    some (.history .putIntoGraveyardFromAnywhereThisTurn)
  else if low == "was discarded or put there from a library this turn" ||
      low == "were discarded or put there from a library this turn" then
    some (.any #[.history .discardedThisTurn, .history .putIntoGraveyardFromLibraryThisTurn])
  else if low == "was put there from their library this turn" ||
      low == "were put there from their library this turn" ||
      low == "was put there from a library this turn" ||
      low == "was put into a graveyard from their library this turn" then
    some (.history .putIntoGraveyardFromLibraryThisTurn)
  else if low == "was put there from anywhere other than the battlefield this turn" ||
      low == "were put there from anywhere other than the battlefield this turn" then
    some (.history .putIntoGraveyardFromOtherThanBattlefieldThisTurn)
  else if low == "wasn't cast from your hand" || low == "weren't cast from your hand" then
    some (.not (.castFrom .hand))
  else if let some zStr := (sl.dropPrefixLow? "wasn't cast from ").orElse (fun _ => sl.dropPrefixLow? "weren't cast from ") then
    (parseZoneKind? zStr).map fun z => .not (.castFrom z)
  else if let some zStr := (sl.dropPrefixLow? "was cast from ").orElse (fun _ => sl.dropPrefixLow? "were cast from ") then
    (parseZoneKind? zStr).map ObjectPred.castFrom
  else if low == "isn't attacking" || low == "aren't attacking" ||
      low == "is not attacking" || low == "are not attacking" then
    some (.not (.combatRole .attacking))
  else if low == "isn't attacking or blocking" || low == "aren't attacking or blocking" ||
      low == "is not attacking or blocking" || low == "are not attacking or blocking" then
    some (.not (.any #[.combatRole .attacking, .combatRole .blocking]))
  else if low == "was discarded this turn" || low == "were discarded this turn" then
    some (.history .discardedThisTurn)
  else if low == "was played from your hand" || low == "were played from your hand" then
    some (.history .playedFromHand)
  else if low == "'s familiar" || low == "is familiar" || low == "are familiar" then
    some (.isKind .familiar)
  else if low == "don't have a name" || low == "doesn't have a name" ||
      low == "do not have a name" || low == "does not have a name" then
    some (.isKind .nameless)
  else if low == "has any abilities other than keywords" || low == "have any abilities other than keywords" ||
      low == "has an ability that isn't a keyword ability" || low == "have an ability that isn't a keyword ability" then
    some (.isKind .hasNonKeywordAbility)
  else if low == "has an activated ability with {t} in its cost" || low == "have an activated ability with {t} in its cost" ||
      low == "has an activated ability with {t} in its activation cost" || low == "have an activated ability with {t} in its activation cost" then
    some (.isKind .hasTapActivatedAbility)
  else if low == "entered this turn" || low == "entered the battlefield this turn" then
    some (.history .enteredThisTurn)
  else if low == "attacked this turn" then
    some (.history .attackedThisTurn)
  else if low == "crewed it this turn" || low == "crewed this vehicle this turn" ||
      low == "crewed this permanent this turn" then
    some (.history (.crewedThisTurn .this))
  else if low == "saddled it this turn" || low == "saddled this creature this turn" ||
      low == "saddled this mount this turn" || low == "saddled this permanent this turn" then
    some (.history (.saddledThisTurn .this))
  else if low == "'s attacking alone" || low == "is attacking alone" then
    some (.combatRole .attackingAlone)
  else if low == "'s blocking alone" || low == "is blocking alone" then
    some (.combatRole .blockingAlone)
  else if low == "didn't attack or enter this turn" || low == "didn't attack or enter the battlefield this turn" then
    some (.all #[.not (.history .attackedThisTurn), .not (.history .enteredThisTurn)])
  else if low == "didn't attack this turn" then
    some (.not (.history .attackedThisTurn))
  else if low == "didn't enter this turn" || low == "didn't enter the battlefield this turn" then
    some (.not (.history .enteredThisTurn))
  else if low == "'s attacking one of your opponents" || low == "is attacking one of your opponents" ||
      low == "are attacking one of your opponents" then
    some (.combatRole (.attackingPlayer .opponents))
  else if low == "'s attacking that player" || low == "is attacking that player" ||
      low == "are attacking that player" ||
      low == "'s attacking defending player" || low == "is attacking defending player" ||
      low == "are attacking defending player" then
    some (.combatRole (.attackingPlayer (.triggerPlayer .defendingPlayer)))
  else if low == "'s enchanted by an aura you control" || low == "is enchanted by an aura you control" ||
      low == "are enchanted by an aura you control" ||
      low == "are enchanted by auras you control" || low == "is enchanted by auras you control" ||
      low == "'s enchanted by auras you control" then
    some (.hasAttachment { zones := .battlefield, pred := .all #[.hasSubtype (.literal .aura), .controlledBy .you] })
  else if low == "aren't enchanted" || low == "isn't enchanted" ||
      low == "are not enchanted" || low == "is not enchanted" then
    some (.not (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .aura) }))
  else if low == "was attached to it" || low == "were attached to it" then
    some (.attachedTo .triggerSubject true)
  else if low == "was dealt damage this turn" || low == "were dealt damage this turn" then
    some (.history .wasDealtDamageThisTurn)
  else if low == "was dealt excess damage this turn" || low == "were dealt excess damage this turn" then
    some (.history .wasDealtExcessDamageThisTurn)
  else if low == "was activated this turn" || low == "were activated this turn" then
    some (.history .activatedThisTurn)
  else if low == "wasn't activated this turn" || low == "weren't activated this turn" ||
      low == "was not activated this turn" || low == "were not activated this turn" then
    some (.not (.history .activatedThisTurn))
  else if low == "was milled this turn" || low == "were milled this turn" then
    some (.history .milledThisTurn)
  else if low == "'s attacking you or a planeswalker you control" ||
      low == "is attacking you or a planeswalker you control" ||
      low == "are attacking you or a planeswalker you control" then
    some (.combatRole (.attackingPlayerOrPlaneswalker .you))
  else if low == "was turned face up this turn" || low == "were turned face up this turn" then
    some (.history .turnedFaceUpThisTurn)
  else if low == "enlisted a creature this combat" then
    some (.history .enlistedThisCombat)
  else if low == "'s enchanted or equipped" || low == "is enchanted or equipped" ||
      low == "are enchanted or equipped" || low == "was enchanted or equipped" ||
      low == "were enchanted or equipped" || low == "'s equipped or enchanted" ||
      low == "is equipped or enchanted" || low == "was equipped or enchanted" then
    some (.any #[.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .aura) },
                 .hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }])
  else if low == "has a nonbasic land type" || low == "have a nonbasic land type" ||
      low == "had a nonbasic land type" then
    some .hasNonbasicLandType
  else if low == "has an adventure" || low == "have an adventure" || low == "had an adventure" then
    some .hasAdventure
  else if let some ctrPred := ((sl.dropPrefixLow? "has ").orElse (fun _ => sl.dropPrefixLow? "have ")).bind fun r =>
      ((dropSuffixCI? r " on it").orElse (fun _ => dropSuffixCI? r " on them")).bind fun c =>
        let ws := (splitWords (lower c)).toList
        match CounterKind.matchPhrase ws with
        | some (n, k, consumed) => if consumed == ws.length then some (.counterCount (some k) .ge (.const (Int.ofNat n))) else none
        | none => none then
    some ctrPred
  else if let some kw := ((sl.dropPrefixLow? "has ").orElse (fun _ => sl.dropPrefixLow? "have ")).bind KeywordTag.ofOracle? then
    some (.hasKeyword kw)
  else if low == "are instant cards, sorcery cards, and/or have an adventure" ||
      low == "is an instant card, a sorcery card, or has an adventure" ||
      low == "are instants, sorceries, or have an adventure" then
    some (.any #[.hasType .instant, .hasType .sorcery, .hasAdventure])
  else if low == "that spell could target" then
    some (.couldBeTargetedByTriggerSpell false)
  else if low == "was dealt damage by this creature this turn" ||
      low == "was dealt damage by this permanent this turn" ||
      low == "dealt damage by this creature this turn" ||
      low == "dealt damage by this permanent this turn" then
    some (.history .wasDealtDamageByThisThisTurn)
  else if low == "dealt damage this turn" then
    some (.history (.dealtDamageThisTurn false none true))
  else if low == "dealt damage" then
    some (.history (.dealtDamageThisTurn false none false))
  else if low == "dealt combat damage this turn" then
    some (.history (.dealtDamageThisTurn true none true))
  else if low == "dealt combat damage" then
    some (.history (.dealtDamageThisTurn true none false))
  else none

@[noinline] private def parseThatClauseCopyColorAndRel?
    (parseObj : String → Option ObjectExpr) (parseNP : String → Option ParsedNounPhrase)
    (sl : LowerSlice) : Option ObjectPred :=
  let low := sl.low
  if let some recStr := sl.dropPrefixLow? "dealt combat damage to " then
    if let some recCore := dropSuffixCI? recStr " this turn" then
      match parsePlayerFilter? recCore with
      | some pf => some (.history (.dealtDamageThisTurn true (some (.player pf))))
      | none =>
        (parseNP recCore).map fun np => .history (.dealtDamageThisTurn true (some (.object np.filter)))
    else none
  else if let some recStr := sl.dropPrefixLow? "dealt damage to " then
    if let some recCore := dropSuffixCI? recStr " this turn" then
      match parsePlayerFilter? recCore with
      | some pf => some (.history (.dealtDamageThisTurn false (some (.player pf))))
      | none =>
        (parseNP recCore).map fun np => .history (.dealtDamageThisTurn false (some (.object np.filter)))
    else none
  else if let some rhs := (sl.dropPrefixLow? "blocked or was blocked by ").orElse
      (fun _ => sl.dropPrefixLow? "blocked or were blocked by ") then
    if let some predCore := dropSuffixCI? rhs " this turn" then
      (parseNP predCore).map fun np => .history (.blockedOrBlockedByMatchingThisTurn np.filter.pred)
    else none
  else if let some rhs := (sl.dropPrefixLow? "was dealt damage this turn by ").orElse
      (fun _ => (sl.dropPrefixLow? "were dealt damage this turn by ").orElse
      (fun _ => sl.dropPrefixLow? "dealt damage this turn by ")) then
    (parseNP rhs).map fun np => .history (.wasDealtDamageByMatchingThisTurn np.filter.pred)
  else if let some rhs := (sl.dropPrefixLow? "was dealt damage by ").orElse
      (fun _ => sl.dropPrefixLow? "were dealt damage by ") then
    if let some predCore := dropSuffixCI? rhs " this turn" then
      (parseNP predCore).map fun np => .history (.wasDealtDamageByMatchingThisTurn np.filter.pred)
    else none
  else if low == "'s a copy" || low == "is a copy" || low == "are copies" then some (.isCopy true)
  else if low == "'s one or more colors" || low == "is one or more colors" || low == "are one or more colors" then
    some (.colorCount .ge 1)
  else if low == "'s exactly two colors" || low == "is exactly two colors" || low == "are exactly two colors" then
    some (.colorCount .eq 2)
  else if low == "isn't exactly two colors" || low == "is not exactly two colors" || low == "aren't exactly two colors" then
    some (.not (.colorCount .eq 2))
  else if low == "is one of those objects" || low == "are one of those objects" then some (.sameAs (.stepVar ⟨0⟩))
  else if low == "isn't a copy" || low == "is not a copy" || low == "aren't copies" || low == "isnt a copy" then some (.isCopy false)
  else if low == "'s a ring-bearer" || low == "is a ring-bearer" then
    some (.hasDesignation .ringBearer)
  else if low == "'s phased out" || low == "is phased out" || low == "are phased out" then
    some (.phasedOut true)
  else if let some hostStr := (sl.dropPrefixLow? "was attached to ").orElse
      (fun _ => sl.dropPrefixLow? "were attached to ") then
    (parseObj hostStr).map (fun o => ObjectPred.attachedTo o true)
  else if let some crewerStr0 := (sl.dropPrefixLow? "was crewed by ").orElse
      (fun _ => sl.dropPrefixLow? "crewed by ") then
    if let some crewerStr := dropSuffixCI? crewerStr0 " this turn" then
      (parseObj crewerStr).map (fun o => .history (.wasCrewedByThisTurn o))
    else none
  else if let some hostStr := (sl.dropPrefixLow? "'s attached to ").orElse
      (fun _ => (sl.dropPrefixLow? "is attached to ").orElse (fun _ => sl.dropPrefixLow? "are attached to ")) then
    match parsePlayerFilter? hostStr with
    | some pf => some (.attachedToPlayer pf)
    | none => (parseObj hostStr).map ObjectPred.attachedTo
  else if let some objStr := (sl.dropPrefixLow? "doesn't have the same name as ").orElse
      (fun _ => sl.dropPrefixLow? "don't have the same name as ") then
    (parseObj objStr).map fun o => .not (.shares .name o)
  else if let some objStr := (sl.dropPrefixLow? "has the same name as ").orElse
      (fun _ => sl.dropPrefixLow? "have the same name as ") then
    (parseObj objStr).map (.shares .name)
  else if let some objStr := (sl.dropPrefixLow? "shares a color with ").orElse (fun _ => sl.dropPrefixLow? "share a color with ") then
    let ol := lower (cleanClause objStr)
    if ol == "that object" || ol == "that spell" then some (.shares .color .triggerSubject)
    else (parseObj objStr).map (.shares .color)
  else if let some objStr := (sl.dropPrefixLow? "shares a card type with ").orElse (fun _ => sl.dropPrefixLow? "share a card type with ") then
    let ol := lower (cleanClause objStr)
    if ol == "that object" || ol == "that spell" then some (.shares .cardType .triggerSubject)
    else (parseObj objStr).map (.shares .cardType)
  else if let some objStr := (sl.dropPrefixLow? "shares a permanent type with ").orElse (fun _ => sl.dropPrefixLow? "share a permanent type with ") then
    let ol := lower (cleanClause objStr)
    if ol == "that object" || ol == "that spell" || ol == "that permanent" then some (.shares .permanentType .triggerSubject)
    else (parseObj objStr).map (.shares .permanentType)
  else if let some objStr := (sl.dropPrefixLow? "doesn't share a creature type with ").orElse
      (fun _ => sl.dropPrefixLow? "don't share a creature type with ") then
    let ol := lower (cleanClause objStr)
    if ol == "that object" || ol == "that spell" then some (.not (.shares .creatureType .triggerSubject))
    else if ol == "it" then some (.not (.shares .creatureType .candidate))
    else (parseObj objStr).map fun o => .not (.shares .creatureType o)
  else if let some objStr := (sl.dropPrefixLow? "shares at least one creature type with ").orElse
      (fun _ => (sl.dropPrefixLow? "share at least one creature type with ").orElse
      (fun _ => (sl.dropPrefixLow? "shares a creature type with ").orElse
        (fun _ => sl.dropPrefixLow? "share a creature type with "))) then
    let ol := lower (cleanClause objStr)
    if ol == "that object" || ol == "that spell" then some (.shares .creatureType .triggerSubject)
    else if ol == "it" then some (.shares .creatureType .candidate)
    else if ol == "each creature tapped this way" || ol == "each permanent tapped this way" ||
        ol == "each of those objects" then
      some (.shares .creatureType .costPaidObjects true)
    else (parseObj objStr).map (.shares .creatureType)
  else if let some objStr := (sl.dropPrefixLow? "shares a subtype with ").orElse (fun _ => sl.dropPrefixLow? "share a subtype with ") then
    let ol := lower (cleanClause objStr)
    if ol == "that object" || ol == "that spell" then some (.shares .subtype .triggerSubject)
    else (parseObj objStr).map (.shares .subtype)
  else if let some tgtStr := (sl.dropPrefixLow? "targets ").orElse (fun _ => sl.dropPrefixLow? "target ") then
    let splitEither? : Option ObjectPred :=
      match splitFirstCI? tgtStr " or " with
      | some (lhsT, rhsT) =>
        match parsePlayerExpr? lhsT, parseObj rhsT with
        | some p, some o => some (.targets (.either o p))
        | _, _ =>
          match parseObj lhsT, parsePlayerExpr? rhsT with
          | some o, some p => some (.targets (.either o p))
          | _, _ => none
      | none => none
    match splitEither? with
    | some p => some p
    | none =>
      match parsePlayerExpr? tgtStr with
      | some p => some (.targets (.player p))
      | none => (parseObj tgtStr).map fun o => .targets (.object o)
  else if low == "aren't of a type chosen this way" || low == "isn't of a type chosen this way" ||
      low == "are not of a type chosen this way" || low == "is not of a type chosen this way" then
    some (.not (.hasSubtype (.anyFromStep ⟨0⟩)))
  else if low == "aren't of the chosen type" || low == "isn't of the chosen type" ||
      low == "are not of the chosen type" || low == "is not of the chosen type" then
    some (.not (.hasSubtype .chosenOnSource))
  else if let some innerStr := (sl.dropPrefixLow? "isn't ").orElse
      (fun _ => (sl.dropPrefixLow? "is not ").orElse
        (fun _ => (sl.dropPrefixLow? "isnt ").orElse
          (fun _ => (sl.dropPrefixLow? "aren't ").orElse
            (fun _ => sl.dropPrefixLow? "are not ")))) then
    match Supertype.ofOracle? innerStr with
    | some sup => some (.not (.hasSupertype sup))
    | none =>
      match CardSubtype.ofOracle? innerStr with
      | some sub => some (.not (.hasSubtype (.literal sub)))
      | none => (parseNP innerStr).map fun np => .not np.filter.pred
  else if low == "'s paired with another creature" || low == "is paired with another creature" ||
      low == "are paired with another creature" then
    some .isPaired
  else if let some pRef := (sl.dropPrefixLow? "'s paired with ").orElse
      (fun _ => (sl.dropPrefixLow? "is paired with ").orElse fun _ => sl.dropPrefixLow? "are paired with ") then
    if isSelfObjectPhrase pRef then some (.pairedWith .this) else none
  else if let some blkStr := (sl.dropPrefixLow? "'s blocking ").orElse
      (fun _ => (sl.dropPrefixLow? "is blocking ").orElse
      (fun _ => (sl.dropPrefixLow? "are blocking ").orElse
      (fun _ => sl.dropPrefixLow? "blocking "))) then
    (parseObj blkStr).map fun o => .combatRole (.blockingObject o)
  else if let some npStr := (sl.dropPrefixLow? "'s ").orElse (fun _ => (sl.dropPrefixLow? "is ").orElse (fun _ => sl.dropPrefixLow? "are ")) then
    let parts := npStr.splitOn " or " |>.map cleanClause |>.filter (!·.isEmpty)
    let cols := parts.filterMap parseColorWord?
    if !cols.isEmpty && cols.length == parts.length then
      some (ObjectPred.orAny (cols.toArray.map fun c => .hasColor (.literal c)))
    else
      let subParts := parts.map fun p =>
        ((dropPrefixCI? p "an ").orElse fun _ => dropPrefixCI? p "a ") |>.getD p
      let subs := subParts.filterMap CardSubtype.ofOracle?
      if !subs.isEmpty && subs.length == parts.length then
        some (ObjectPred.orAny (subs.toArray.map fun s => .hasSubtype (.literal s)))
      else if parts.length >= 2 && !npStr.contains ',' then
        let disjPreds := parts.filterMap fun p =>
          let pSl := LowerSlice.ofClean p
          if let some afterThatHas := (pSl.dropPrefixLow? "that has ").orElse (fun _ => pSl.dropPrefixLow? "that have ") then
            (parseNP ("permanent with " ++ afterThatHas)).map (·.filter.pred)
          else if let some afterHas := (pSl.dropPrefixLow? "has ").orElse (fun _ => pSl.dropPrefixLow? "have ") then
            (parseNP ("permanent with " ++ afterHas)).map (·.filter.pred)
          else if let some nm := (pSl.dropPrefixLow? "are named ").orElse (fun _ => pSl.dropPrefixLow? "is named ") then
            some (.named (.literal (cleanClause nm)))
          else (parseNP p).map (·.filter.pred)
        if disjPreds.length == parts.length then
          some (ObjectPred.orAny disjPreds.toArray)
        else
          (parseNP npStr).map (·.filter.pred)
      else
        (parseNP npStr).map (·.filter.pred)
  else none

private def fixedNounPredSuffixes : Array (String × ObjectPred) := #[
  (" other than enchanted creature", .otherThan .attachedHost),
  (" other than the chosen permanent", .otherThan .chosenObject),
  (" other than the chosen creature", .otherThan (.target 0)),
  (" other than this permanent", .otherThan .this),
  (" other than this creature", .otherThan .this),
  (" other than this artifact", .otherThan .this),
  (" other than this enchantment", .otherThan .this),
  (" other than this land", .otherThan .this),
  (" other than this planeswalker", .otherThan .this),
  (" other than this vehicle", .otherThan .this),
  (" other than this", .otherThan .this),
  (" owned by another player", .not (.ownedBy .you)),
  (" with the same name", .shares .name .this),
  (" with the chosen name", .named .chosenOnSource),
  (" with that name", .named .chosenOnSource),
  (" with a name chosen for this permanent", .named .anyChosenOnSource),
  (" with a name chosen for this enchantment", .named .anyChosenOnSource),
  (" with a name chosen for this saga", .named .anyChosenOnSource),
  (" with a name chosen for this creature", .named .anyChosenOnSource),
  (" with a name chosen for this", .named .anyChosenOnSource),
  (" blocking alone", .combatRole .blockingAlone),
  (" of the chosen type", .hasSubtype .chosenOnSource),
  (" of the chosen color", .hasColor .chosenOnSource),
  (" of that color", .hasColor .chosenOnSource),
  (" in your commander's color identity", .hasColor .commanderIdentity),
  (" in your commanders color identity", .hasColor .commanderIdentity),
  (" drawn this turn", .history .drawnThisTurn),
  (" dealt damage by this creature this turn", .history .wasDealtDamageByThisThisTurn),
  (" dealt damage by this permanent this turn", .history .wasDealtDamageByThisThisTurn),
  (" that was dealt damage by this creature this turn", .history .wasDealtDamageByThisThisTurn),
  (" that was dealt damage by this permanent this turn", .history .wasDealtDamageByThisThisTurn),
  (" dealt damage this way", .sameAs (.stepVar ⟨0⟩)),
  (" attacking alone", .combatRole .attackingAlone),
  (" whose creature type is on your buddy list", .hasSubtypeOnBuddyList),
  (" adjacent to this permanent", .adjacentTo .this),
  (" adjacent to this creature", .adjacentTo .this),
  (" hosted at this permanent", .hostedAt .this),
  (" hosted at this realm", .hostedAt .this),
  (" hosted at this enchantment", .hostedAt .this),
  (" enchanted player controls", .controlledBy (.ofExpr .enchantedPlayer)),
  (" enchanted opponent controls", .controlledBy (.ofExpr .enchantedPlayer)),
  (" another opponent controls that spell could target", .couldBeTargetedByTriggerSpell true),
  (" that spell could target", .couldBeTargetedByTriggerSpell false),
  (" you've surveilled this turn", .history .surveilledIntoGraveyardThisTurn)
]

@[noinline] private def peelNounTrailingStepA?
    (parseThat : String → Option ObjectPred) (parseObj : String → Option ObjectExpr)
    (parseNP : String → Option ParsedNounPhrase)
    (sl : LowerSlice) (zones : ZoneSetSpec) (explicitZone : Bool)
    (ctrlPreds extraPreds : Array ObjectPred) :
    Option (String × ZoneSetSpec × Bool × Array ObjectPred × Array ObjectPred) := Id.run do
  let hasZoneTailStr (rhs : String) : Bool :=
    if explicitZone then false
    else
      let rLow := lower rhs
      !(rLow.contains "cast from " || rLow.contains "played from " || rLow.contains "entered from ") &&
        nounZoneSuffixes.any fun (sfx, _) => rLow.endsWith sfx
  if let some (lhs, rhs) := sl.splitLastLow? " that's " false then
    if !hasZoneTailStr rhs then
      if let some p := parseThat s!"'s {rhs}" then
        return some (lhs, zones, explicitZone, ctrlPreds, #[p] ++ extraPreds)
  if let some (lhs, rhs) := sl.splitLastLow? " thats " false then
    if !hasZoneTailStr rhs then
      if let some p := parseThat s!"'s {rhs}" then
        return some (lhs, zones, explicitZone, ctrlPreds, #[p] ++ extraPreds)
  if let some (lhs, rhs) := sl.splitLastLow? " that shares " false then
    if !hasZoneTailStr rhs then
      if let some p := parseThat ("shares " ++ rhs) then
        return some (lhs, zones, explicitZone, ctrlPreds, #[p] ++ extraPreds)
  if let some (lhs, rhs) := sl.splitLastLow? " that " false then
    if !hasZoneTailStr rhs then
      if let some p := parseThat rhs then
        return some (lhs, zones, explicitZone, ctrlPreds, #[p] ++ extraPreds)
  if let some (lhs, rhs) := sl.splitFirstLow? " that " false then
    if !hasZoneTailStr rhs then
      if let some p := parseThat rhs then
        return some (lhs, zones, explicitZone, ctrlPreds, #[p] ++ extraPreds)
  if let some (lhs, rhs) := sl.splitLastLow? " attached to " false then
    if !(lower rhs == "it" && (lower lhs).contains " with ") && !(lower rhs).contains " other than " then
      if let some pf := parsePlayerFilter? rhs then
        return some (lhs, zones, explicitZone, ctrlPreds, #[.attachedToPlayer pf] ++ extraPreds)
      else if let some host := parseObj rhs then
        return some (lhs, zones, explicitZone, ctrlPreds, #[.attachedTo host] ++ extraPreds)
  if let some (lhs, rhs0) := sl.splitLastLow? " crewed by " false then
    if let some crewerStr := dropSuffixCI? rhs0 " this turn" then
      let cLow := lower (cleanClause crewerStr)
      if cLow.startsWith "a " || cLow.startsWith "an " then
        if let some np := parseNP crewerStr then
          return some (lhs, zones, explicitZone, ctrlPreds, #[.history (.wasCrewedByMatchingThisTurn np.filter.pred)] ++ extraPreds)
      if let some crewer := parseObj crewerStr then
        return some (lhs, zones, explicitZone, ctrlPreds, #[.history (.wasCrewedByThisTurn crewer)] ++ extraPreds)
      if let some np := parseNP crewerStr then
        return some (lhs, zones, explicitZone, ctrlPreds, #[.history (.wasCrewedByMatchingThisTurn np.filter.pred)] ++ extraPreds)
  for pfx in #[" whose controller was dealt combat damage by this creature this turn",
               " whose controller was dealt combat damage by this permanent this turn",
               " whose controller was dealt combat damage by this this turn",
               " controlled by a player who was dealt combat damage by this permanent this turn",
               " controlled by a player who was dealt combat damage by this creature this turn",
               " controlled by a player that was dealt combat damage by this permanent this turn",
               " controlled by a player that was dealt combat damage by this creature this turn",
               " a player who was dealt combat damage by this permanent this turn controls",
               " a player who was dealt combat damage by this creature this turn controls",
               " a player that was dealt combat damage by this permanent this turn controls",
               " a player that was dealt combat damage by this creature this turn controls"] do
    if let some pre := sl.dropSuffixLow? pfx then
      return some (pre, zones, explicitZone, ctrlPreds,
        #[.controlledBy { relation := .anyPlayer, pred := .wasDealtDamageThisTurn true (some (.sameAs .this)) }] ++ extraPreds)
  let dealtCtrlSplit? : Option (String × String) :=
    match (sl.splitLastLow? " controlled by a player who was dealt " false).orElse
        (fun _ => sl.splitLastLow? " controlled by a player that was dealt " false) with
    | some (lhs, rhs) => (dropSuffixCI? rhs " this turn").map (lhs, ·)
    | none =>
      match (sl.splitLastLow? " a player who was dealt " false).orElse
          (fun _ => sl.splitLastLow? " a player that was dealt " false) with
      | some (lhs, rhs) => (dropSuffixCI? rhs " this turn controls").map (lhs, ·)
      | none => none
  if let some (lhs, afterDmgBy) := dealtCtrlSplit? then
    let abLow := lower afterDmgBy
    if abLow.startsWith "combat damage" || abLow.startsWith "damage" then
      let (combatOnly, restDmg) : Bool × String :=
        match dropPrefixCI? afterDmgBy "combat damage" with
        | some r => (true, r.trimAscii.copy)
        | none => (false, ((dropPrefixCI? afterDmgBy "damage").getD "").trimAscii.copy)
      if restDmg.isEmpty then
        return some (lhs, zones, explicitZone, ctrlPreds,
          #[.controlledBy { relation := .anyPlayer, pred := .wasDealtDamageThisTurn combatOnly none 1 }] ++ extraPreds)
      else if let some byRest := dropPrefixCI? restDmg "by " then
        let (minD, srcStr) : Nat × String :=
          match splitFirstCI? byRest " or more " with
          | some (nStr, sPart) =>
            match parseNatWord? nStr with
            | some n => (n, sPart)
            | none => (1, byRest)
          | none => (1, byRest)
        let srcPred? : Option ObjectPred :=
          if isSelfObjectPhrase srcStr then some (.sameAs .this)
          else if lower srcStr == "sources" || lower srcStr == "source" then none
          else (parseNP srcStr).map (·.filter.pred)
        if srcPred?.isSome || lower srcStr == "sources" || lower srcStr == "source" then
          return some (lhs, zones, explicitZone, ctrlPreds,
            #[.controlledBy { relation := .anyPlayer, pred := .wasDealtDamageThisTurn combatOnly srcPred? minD }] ++ extraPreds)
  if let some (lhs, anchor) := (sl.splitLastLow? " controlled by players who last chose " false).orElse
      (fun _ => sl.splitLastLow? " controlled by a player who last chose " false) then
    return some (lhs, zones, explicitZone, ctrlPreds ++ #[.controlledBy { relation := .anyPlayer, pred := .lastChoseAnchor (cleanClause anchor) }], extraPreds)
  if let some (lhs, rhs) := (sl.splitLastLow? " a player who last chose " false).orElse
      (fun _ => sl.splitLastLow? " players who last chose " false) then
    if let some anchor := (dropSuffixCI? rhs " controls").orElse (fun _ => dropSuffixCI? rhs " control") then
      return some (lhs, zones, explicitZone, ctrlPreds ++ #[.controlledBy { relation := .anyPlayer, pred := .lastChoseAnchor (cleanClause anchor) }], extraPreds)
  for pfx in #[" other than this permanent and the chosen creature",
               " other than this creature and the chosen creature",
               " other than this and the chosen creature",
               " other than that creature or this permanent",
               " other than that creature or this"] do
    if let some pre := sl.dropSuffixLow? pfx then
      return some (pre, zones, explicitZone, ctrlPreds, #[.otherThan .this, .otherThan .chosenObject] ++ extraPreds)
  if let some (lhs, rhs) := sl.splitLastLow? " [bracket " false then
    if rhs.endsWith "]" then
      let inner := (rhs.dropEnd 1).copy
      if let some (idxStr, predStr) := splitFirstCI? inner " - " then
        if let some bIdx := idxStr.trimAscii.copy.toNat? then
          if let some np := parseNP predStr then
            return some (lhs, zones, explicitZone, ctrlPreds, #[.unlessBracketRemoved bIdx np.filter.pred] ++ extraPreds)
  if let some (lhs, rhs) := sl.splitLastLow? " not named " false then
    let rhsLow := lower rhs
    let hasCtrlTail := ctrlPreds.isEmpty && nounCtrlSuffixes.any fun (sfx, _) => rhsLow.endsWith sfx
    let hasZoneTail := !explicitZone && nounZoneSuffixes.any fun (sfx, _) => rhsLow.endsWith sfx
    let hasSameNameTail := rhsLow.contains " and all other " || rhsLow.contains " with the same name"
    if !rhs.isEmpty && !hasCtrlTail && !hasZoneTail && !hasSameNameTail then
      return some (lhs, zones, explicitZone, ctrlPreds, #[.not (.named (.literal rhs))] ++ extraPreds)
  if let some (lhs, rhs) := sl.splitLastLow? " named " false then
    let rhsLow := lower rhs
    let hasCtrlTail := ctrlPreds.isEmpty && nounCtrlSuffixes.any fun (sfx, _) => rhsLow.endsWith sfx
    let hasZoneTail := !explicitZone && nounZoneSuffixes.any fun (sfx, _) => rhsLow.endsWith sfx
    let hasSameNameTail := rhsLow.contains " and all other " || rhsLow.contains " with the same name"
    if !rhs.isEmpty && !hasCtrlTail && !hasZoneTail && !hasSameNameTail then
      return some (lhs, zones, explicitZone, ctrlPreds, #[.named (.literal rhs)] ++ extraPreds)
  if let some (lhs, rhs) := sl.splitLastLow? " dealt damage this turn by " false then
    if let some np := parseNP rhs then
      return some (lhs, zones, explicitZone, ctrlPreds, #[.history (.wasDealtDamageByMatchingThisTurn np.filter.pred)] ++ extraPreds)
  for (sfx, p) in fixedNounPredSuffixes do
    if let some pre := sl.dropSuffixLow? sfx then
      return some (pre, zones, explicitZone, ctrlPreds, #[p] ++ extraPreds)
  if let some (lhs0, rhs) := sl.splitFirstLow? " with the same name as " false then
    let lhs := (dropSuffixCI? lhs0 " each").getD lhs0
    if let some o := parseSimpleObjectExpr? rhs then
      return some (lhs, zones, explicitZone, ctrlPreds, #[.shares .name o] ++ extraPreds)
  if let some pre0 := (sl.dropSuffixLow? " exiled with this permanent").orElse fun _ =>
      (sl.dropSuffixLow? " exiled with this creature").orElse fun _ =>
      (sl.dropSuffixLow? " exiled with this artifact").orElse fun _ =>
      (sl.dropSuffixLow? " exiled with this").orElse fun _ =>
      sl.dropSuffixLow? " exiled with it" then
    let pre := (dropSuffixCI? pre0 " in exile").getD (pre0.replace " in exile " " ")
    return some (pre, ZoneSetSpec.exile, true, ctrlPreds, #[.isKind .exiledWithSource] ++ extraPreds)
  if let some pre := (sl.dropSuffixLow? " attacking you or a planeswalker you control").orElse
      (fun _ => sl.dropSuffixLow? " attacking you and/or planeswalkers you control") then
    return some (pre, zones, explicitZone, ctrlPreds, #[.combatRole (.attackingPlayerOrPlaneswalker .you)] ++ extraPreds)
  if let some pre := (sl.dropSuffixLow? " attacking your opponents and/or planeswalkers they control").orElse
      (fun _ => (sl.dropSuffixLow? " attacking each opponent or a planeswalker they control").orElse
        (fun _ => (sl.dropSuffixLow? " attacking an opponent or a planeswalker they control").orElse
          (fun _ => sl.dropSuffixLow? " attacking your opponents or planeswalkers they control"))) then
    return some (pre, zones, explicitZone, ctrlPreds, #[.combatRole (.attackingPlayerOrPlaneswalker .opponents)] ++ extraPreds)
  if let some (lhs, rhs) := sl.splitLastLow? " attacking " false then
    let ll := lower lhs
    let rl := lower rhs
    if !ll.endsWith " or" && !ll.endsWith "target" && ll != "a" && ll != "an" &&
        ll != "each" && ll != "all" && ll != "any" && ll != "other" && ll != "another" &&
        rl != "creature" && rl != "creatures" then
      if rl == "one of your opponents" then
        return some (lhs, zones, explicitZone, ctrlPreds, #[.combatRole (.attackingPlayer .opponents)] ++ extraPreds)
      if rl == "that player" || rl == "defending player" then
        return some (lhs, zones, explicitZone, ctrlPreds, #[.combatRole (.attackingPlayer (.triggerPlayer .defendingPlayer))] ++ extraPreds)
      if let some who := parsePlayerExpr? rhs then
        return some (lhs, zones, explicitZone, ctrlPreds, #[.combatRole (.attackingPlayer who)] ++ extraPreds)
  if let some (lhs, rhs) := sl.splitLastLow? " blocking " false then
    let ll := lower lhs
    let rl := lower rhs
    if !ll.endsWith " or" && !ll.endsWith "target" && ll != "a" && ll != "an" &&
        ll != "each" && ll != "all" && ll != "any" && ll != "other" && ll != "another" &&
        rl != "creature" && rl != "creatures" then
      if let some atk := parseObj rhs then
        return some (lhs, zones, explicitZone, ctrlPreds, #[.combatRole (.blockingObject atk)] ++ extraPreds)
  if let some (lhs, rhs) := sl.splitLastLow? " blocked by " false then
    let ll := lower lhs
    let rl := lower rhs
    if !ll.endsWith " or" && !ll.endsWith "target" && ll != "a" && ll != "an" &&
        ll != "each" && ll != "all" && ll != "any" && ll != "other" && ll != "another" &&
        rl != "creature" && rl != "creatures" then
      if let some blk := parseObj rhs then
        return some (lhs, zones, explicitZone, ctrlPreds, #[.combatRole (.blockedByObject blk)] ++ extraPreds)
  return none

@[noinline] private def peelNounTrailingStepB?
    (parseWithAtom : String → Option ObjectPred)
    (sl : LowerSlice) (zones : ZoneSetSpec) (explicitZone : Bool)
    (ctrlPreds extraPreds : Array ObjectPred) :
    Option (String × ZoneSetSpec × Bool × Array ObjectPred × Array ObjectPred) := Id.run do
  if let some (lhs, rhs) := sl.splitLastLow? " without " false then
    let items := (rhs.replace " or " " and ").splitOn " and " |>.map cleanClause |>.filter (!·.isEmpty)
    let mut parsed : Array ObjectPred := #[]
    let mut ok := !items.isEmpty
    for item in items do
      match parseWithAtom item with
      | some (.counterCount k? .ge (.const 1)) =>
        parsed := parsed.push (.counterCount k? .eq (.const 0))
      | some p => parsed := parsed.push (.not p)
      | none => ok := false
    if ok then
      return some (lhs, zones, explicitZone, ctrlPreds, parsed ++ extraPreds)
  if let some (lhs0, rhs) := sl.splitLastLow? " with " false then
    let lhs := (dropSuffixCI? lhs0 " each").getD lhs0
    match parseWithAtom rhs with
    | some p =>
      return some (lhs, zones, explicitZone, ctrlPreds, #[p] ++ extraPreds)
    | none =>
      let items := rhs.splitOn " and " |>.map cleanClause |>.filter (!·.isEmpty)
      let mut parsed : Array ObjectPred := #[]
      let mut ok := !items.isEmpty
      for item in items do
        match parseWithAtom item with
        | some p => parsed := parsed.push p
        | none => ok := false
      if ok then
        return some (lhs, zones, explicitZone, ctrlPreds, parsed ++ extraPreds)
      else
        let orItems := rhs.splitOn " or " |>.map cleanClause |>.filter (!·.isEmpty)
        if orItems.length >= 2 then
          let mut orParsed : Array ObjectPred := #[]
          let mut orOk := true
          for item in orItems do
            match parseWithAtom item with
            | some p => orParsed := orParsed.push p
            | none => orOk := false
          if orOk then
            return some (lhs, zones, explicitZone, ctrlPreds, #[.any orParsed] ++ extraPreds)
  if !explicitZone then
    for (sfx, zSpec) in nounZoneSuffixes do
      if let some pre := sl.dropSuffixLow? sfx then
        return some (pre, zSpec, true, ctrlPreds, extraPreds)
    if let some (lhs, rhs) := (sl.splitLastLow? " in " false).orElse (fun _ => sl.splitLastLow? " from " false) then
      if let some (ownerStr, zoneStr) := splitFirstCI? rhs "'s " then
        if let some zk := parseZoneKind? zoneStr then
          if let some pf := parsePlayerFilter? ownerStr then
            return some (lhs, { zones := #[zk], owner := .matching pf }, true, ctrlPreds, extraPreds)
          else if let some pe := parsePlayerExpr? ownerStr then
            return some (lhs, { zones := #[zk], owner := .ofPlayer pe }, true, ctrlPreds, extraPreds)
  if let some (lhs, anchor) := sl.splitLastLow? " whose chosen option is " false then
    return some (lhs, zones, explicitZone, ctrlPreds, extraPreds.push (.chosenAnchorIs (cleanClause anchor)))
  else if let some pre := (sl.dropSuffixLow? " except those that share a creature type with a creature that convoked this spell").orElse
      (fun _ => (sl.dropSuffixLow? " that doesn't share a creature type with creatures that convoked this permanent").orElse
        (fun _ => (sl.dropSuffixLow? " that don't share a creature type with creatures that convoked this permanent").orElse
          (fun _ => (sl.dropSuffixLow? " that doesn't share a creature type with creatures that convoked this spell").orElse
            (fun _ => sl.dropSuffixLow? " that don't share a creature type with creatures that convoked this spell")))) then
    return some (pre, zones, explicitZone, ctrlPreds, extraPreds.push (.not (.shares .creatureType .convokedByThis)))
  else if let some pre := sl.dropSuffixLow? " of their choice" then
    return some (pre, zones, explicitZone, ctrlPreds, extraPreds)
  if ctrlPreds.isEmpty then
    for (sfx, ps) in nounCtrlSuffixes do
      if let some pre := sl.dropSuffixLow? sfx then
        return some (pre, zones, explicitZone, ctrlPreds ++ ps, extraPreds)
  return none

/-! ### Mutual Stage-4 Expression Sub-Grammars (`parseNounPhrase`, `parseValueExpr`) -/

mutual

/-- Parse a comparison bound right-hand side (`"4 or greater"`, `"3 or less"`,
`"less than 3"`, `"greater than X"`, `"not equal to 0"`, `"2"`). -/
partial def parseCmpBound? (raw : String) : Option (CmpOp × ValueExpr) :=
  let sl := LowerSlice.ofClean raw
  if let some pre := sl.dropSuffixLow? " or greater" then
    (parseValueExpr pre).map (.ge, ·)
  else if let some pre := sl.dropSuffixLow? " or more" then
    (parseValueExpr pre).map (.ge, ·)
  else if let some pre := sl.dropSuffixLow? " or less" then
    (parseValueExpr pre).map (.le, ·)
  else if let some pre := sl.dropSuffixLow? " or fewer" then
    (parseValueExpr pre).map (.le, ·)
  else if let some rest := sl.dropPrefixLow? "greater than or equal to " then
    (parseValueExpr rest).map (.ge, ·)
  else if let some rest := sl.dropPrefixLow? "less than or equal to " then
    (parseValueExpr rest).map (.le, ·)
  else if let some rest := sl.dropPrefixLow? "greater than " then
    (parseValueExpr rest).map (.gt, ·)
  else if let some rest := sl.dropPrefixLow? "more than " then
    (parseValueExpr rest).map (.gt, ·)
  else if let some rest := sl.dropPrefixLow? "less than " then
    (parseValueExpr rest).map (.lt, ·)
  else if let some rest := sl.dropPrefixLow? "fewer than " then
    (parseValueExpr rest).map (.lt, ·)
  else if let some rest := sl.dropPrefixLow? "not equal to " then
    (parseValueExpr rest).map (.ne, ·)
  else if let some rest := sl.dropPrefixLow? "at least " then
    (parseValueExpr rest).map (.ge, ·)
  else if let some rest := sl.dropPrefixLow? "at most " then
    (parseValueExpr rest).map (.le, ·)
  else if let some rest := sl.dropPrefixLow? "equal to " then
    (parseValueExpr rest).map (.eq, ·)
  else if let some rest := sl.dropPrefixLow? "exactly " then
    (parseValueExpr rest).map (.eq, ·)
  else
    (parseValueExpr sl.orig).map (.eq, ·)

/-- Parse a single `"with ..."` predicate atom inside a noun phrase. -/
private partial def parseWithClauseAtom? (raw : String) : Option ObjectPred :=
  let sl := LowerSlice.ofClean raw
  let s := sl.orig
  let low := sl.low
  if let some kw := KeywordTag.ofOracle? s then
    some (.hasKeyword kw)
  else if let some kw := (((sl.dropPrefixLow? "a ").orElse (fun _ => sl.dropPrefixLow? "an ")).bind (dropSuffixCI? · " ability")).bind KeywordTag.ofOracle? then
    some (.hasKeyword kw)
  else if low == "the same name" then
    some (.shares .name .this)
  else if let some rest := (sl.dropPrefixLow? "an odd ").orElse (fun _ => sl.dropPrefixLow? "odd ") then
    (parseStatKind? rest).map (.statParity · .odd)
  else if let some rest := (sl.dropPrefixLow? "an even ").orElse (fun _ => sl.dropPrefixLow? "even ") then
    (parseStatKind? rest).map (.statParity · .even)
  else if let some pre := (sl.dropSuffixLow? " of the chosen quality").orElse (fun _ => sl.dropSuffixLow? " of that quality") then
    (parseStatKind? pre).map (.statParity · .chosenOnSource)
  else if low == "the chosen name" || low == "that name" then
    some (.named .chosenOnSource)
  else if low == "a single target" then
    some (.isKind .singleTargetSpell)
  else if low == "no abilities" then
    some (.isKind .noAbilities)
  else if low == "mana abilities" || low == "a mana ability" then
    some (.isKind .hasManaAbility)
  else if low == "activated abilities" || low == "an activated ability" then
    some .hasActivatedAbility
  else if low == "an activated ability that isn't a mana ability" ||
      low == "activated abilities that aren't mana abilities" then
    some (.isKind .hasNonManaActivatedAbility)
  else if low == "an ability that isn't a keyword ability" || low == "any abilities other than keywords" then
    some (.isKind .hasNonKeywordAbility)
  else if low == "an activated ability with {t} in its cost" || low == "an activated ability with {t} in its activation cost" then
    some (.isKind .hasTapActivatedAbility)
  else if low == "\"sacrifice this permanent: add {c}.\"" || low == "\"sacrifice this creature: add {c}.\"" then
    some (.isKind .hasSacrificeAddColorless)
  else if let some mcRest := sl.dropPrefixLow? "mana cost " then
    let parseSimpleCost (tok : String) : Option ManaCost := Id.run do
      let mut left := tok.trimAscii.copy
      let mut syms : Array ManaSymbol := #[]
      if left.isEmpty || !left.startsWith "{" then return none
      while !left.isEmpty do
        if !left.startsWith "{" then return none
        match (left.drop 1).copy.splitOn "}" with
        | head :: rest =>
          let up := head.trimAscii.copy.map Char.toUpper
          let sym? : Option ManaSymbol :=
            match up with
            | "W" => some (.colored .white) | "U" => some (.colored .blue)
            | "B" => some (.colored .black) | "R" => some (.colored .red)
            | "G" => some (.colored .green) | "C" => some .colorless
            | "S" => some .snow | "X" => some .x
            | _ => if !up.isEmpty && up.all Char.isDigit then up.toNat?.map .generic else none
          match sym? with
          | some sym => syms := syms.push sym; left := (String.intercalate "}" rest).trimAscii.copy
          | none => return none
        | [] => return none
      if syms.isEmpty then none else some { symbols := syms }
    let pieces := ((mcRest.replace ", or " " or ").splitOn " or ").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    let costs := pieces.filterMap parseSimpleCost
    if !costs.isEmpty && costs.length == pieces.length then
      some (.manaCostOneOf costs.toArray)
    else none
  else if low == "a basic land type" then
    some (.any #[
      .hasSubtype (.literal .plains),
      .hasSubtype (.literal .island),
      .hasSubtype (.literal .swamp),
      .hasSubtype (.literal .mountain),
      .hasSubtype (.literal .forest)
    ])
  else if low == "{x} in its mana cost" || low == "{x} in their mana cost" then
    some (.isKind .hasXInManaCost)
  else if let some objStr := sl.dropPrefixLow? "the same name as " then
    (parseSimpleObjectExpr? objStr).map (.shares .name ·)
  else if let some rest := sl.dropPrefixLow? "total power and toughness " then
    (parseCmpBound? rest).map fun (op, v) => .stat .powerPlusToughness op v
  else if let some rest := sl.dropPrefixLow? "power or toughness " then
    (parseCmpBound? rest).map fun (op, v) =>
      .any #[.stat .power op v, .stat .toughness op v]
  else if let some rest := sl.dropPrefixLow? "power, toughness, or mana value " then
    (parseCmpBound? rest).map fun (op, v) =>
      .any #[.stat .power op v, .stat .toughness op v, .stat .manaValue op v]
  else if low == "the greatest power among creatures that player controls" ||
      low == "the greatest power among creatures they control" then
    some (.greatestStatAmongControllers .power)
  else if low == "the greatest toughness among creatures that player controls" ||
      low == "the greatest toughness among creatures they control" then
    some (.greatestStatAmongControllers .toughness)
  else if low == "the greatest mana value among creatures that player controls" ||
      low == "the greatest mana value among creatures they control" then
    some (.greatestStatAmongControllers .manaValue)
  else if let some rest := sl.dropPrefixLow? "the greatest " then
    match splitFirstCI? rest " among all " with
    | some (statStr, typeStr) =>
      let sk? : Option StatKind :=
        match lower statStr with
        | "power" => some .power
        | "toughness" => some .toughness
        | "mana value" => some .manaValue
        | _ => none
      let ct? : Option CardType :=
        match lower typeStr with
        | "creatures" => some .creature
        | "artifacts" => some .artifact
        | "enchantments" => some .enchantment
        | "lands" => some .land
        | "planeswalkers" => some .planeswalker
        | _ => none
      match sk?, ct? with
      | some sk, some ct => some (.greatestStatAmongControllers sk true ct)
      | _, _ => none
    | none => none
  else if low == "greater power" || low == "power greater than this creature's power" ||
      low == "power greater than this permanent's power" then
    some (.stat .power .gt (.objectStat .power .this))
  else if low == "lesser power" ||
      low == "power less than this creature's power" ||
      low == "power less than this permanent's power" ||
      low == "power less than this creature's" ||
      low == "power less than this permanent's" then
    some (.stat .power .lt (.objectStat .power .this))
  else if low == "power greater than its base power" ||
      low == "power greater than that creature's base power" then
    some (.stat .power .gt (.objectBaseStat .power .candidate))
  else if low == "toughness greater than its power" then
    some (.stat .toughness .gt (.objectStat .power .candidate))
  else if low == "power equal to its toughness" then
    some (.stat .power .eq (.objectStat .toughness .candidate))
  else if let some rest := sl.dropPrefixLow? "base power and toughness " then
    match rest.splitOn "/" with
    | [pStr, tStr] =>
      match parseValueExpr pStr, parseValueExpr tStr with
      | some pv, some tv =>
        some (.all #[.stat .power .eq pv (baseOnly := true), .stat .toughness .eq tv (baseOnly := true)])
      | _, _ => none
    | _ => none
  else if let some rest := (sl.dropPrefixLow? "base power or toughness ").orElse
      (fun _ => sl.dropPrefixLow? "base power or base toughness ") then
    (parseCmpBound? rest).map fun (op, v) =>
      .any #[.stat .power op v (baseOnly := true), .stat .toughness op v (baseOnly := true)]
  else if let some rest := sl.dropPrefixLow? "base power " then
    (parseCmpBound? rest).map fun (op, v) => .stat .power op v (baseOnly := true)
  else if let some rest := sl.dropPrefixLow? "base toughness " then
    (parseCmpBound? rest).map fun (op, v) => .stat .toughness op v (baseOnly := true)
  else if low == "equal or lesser mana value" || low == "equal or lesser mana value than that spell" ||
      low == "equal or lesser mana value than that permanent" ||
      low == "mana value less than or equal to that spell's mana value" ||
      low == "mana value less than or equal to that permanent's mana value" then
    some (.stat .manaValue .le (.objectStat .manaValue .triggerSubject))
  else if low == "mana value less than or equal to its power" ||
      low == "mana value less than or equal to this permanent's power" ||
      low == "mana value less than or equal to this creature's power" then
    some (.stat .manaValue .le (.objectStat .power .this))
  else if low == "mana value less than or equal to that damage" ||
      low == "mana value less than or equal to that amount" ||
      low == "mana value less than or equal to the amount of {e} paid this way" ||
      low == "mana value that damage or less" ||
      low == "mana value that much or less" then
    some (.stat .manaValue .le .eventAmount)
  else if low == "mana value equal to the damage dealt" ||
      low == "mana value equal to that damage" ||
      low == "mana value equal to that amount" then
    some (.stat .manaValue .eq .eventAmount)
  else if low == "lesser mana value" || low == "lesser mana value than that spell" ||
      low == "mana value less than that spell's mana value" then
    some (.stat .manaValue .lt (.objectStat .manaValue .triggerSubject))
  else if let some rest := sl.dropPrefixLow? "mana value " then
    let items0 := splitTopLevelList rest
    let items :=
      if items0.size ≥ 2 then items0
      else ((rest.splitOn " or ").map cleanClause |>.filter (!·.isEmpty)).toArray
    if items.size ≥ 2 then
      let ns := items.filterMap fun p =>
        let pc := cleanClause p
        parseNatWord? ((dropPrefixCI? pc "or ").getD pc)
      if ns.size == items.size then
        some (.any (ns.map fun n => .stat .manaValue .eq (.const (Int.ofNat n))))
      else (parseCmpBound? rest).map fun (op, v) => .stat .manaValue op v
    else (parseCmpBound? rest).map fun (op, v) => .stat .manaValue op v
  else if let some rest := sl.dropPrefixLow? "power " then
    (parseCmpBound? rest).map fun (op, v) => .stat .power op v
  else if let some rest := sl.dropPrefixLow? "toughness " then
    (parseCmpBound? rest).map fun (op, v) => .stat .toughness op v
  else if let some rest := sl.dropPrefixLow? "loyalty " then
    (parseCmpBound? rest).map fun (op, v) => .stat .loyalty op v
  else if let some ctRest := sl.dropSuffixLow? " card types" then
    match parseCmpBound? ctRest with
    | some (op, .const n) => some (.cardTypeCount op n.toNat)
    | _ => none
  else if let some rest := sl.dropPrefixLow? "defense " then
    (parseCmpBound? rest).map fun (op, v) => .stat .defense op v
  else
    let core := (sl.dropSuffixLow? " on it").getD ((sl.dropSuffixLow? " on them").getD s)
    let coreSl := LowerSlice.of core
    let coreLow := coreSl.low
    if coreLow == "a counter" || coreLow == "one or more counters" || coreLow == "counters" then
      some (.counterCount none .ge (.const 1))
    else if coreLow == "no counters" then
      some (.counterCount none .eq (.const 0))
    else if let some pre := coreSl.dropSuffixLow? " counters" then
      if let some rest := dropPrefixCI? pre "no " then
        match CounterKind.ofPrefix (splitWords rest).toList with
        | some (k, n) =>
          if n == (splitWords rest).size then some (.counterCount (some k) .eq (.const 0))
          else none
        | none => none
      else
        let ws := splitWords pre
        let matchedKind? : Option (CounterKind × Nat) :=
          if hws2 : ws.size ≥ 2 then
            match CounterKind.ofPrefix [lower ws[ws.size - 2], lower ws[ws.size - 1]] with
            | some (k, 2) => some (k, 2)
            | _ =>
              match CounterKind.ofPrefix [lower ws[ws.size - 1]] with
              | some (k, 1) => some (k, 1)
              | _ => none
          else if hws1 : ws.size = 1 then
            match CounterKind.ofPrefix [lower ws[0]] with
            | some (k, 1) => some (k, 1)
            | _ => none
          else none
        match matchedKind? with
        | some (k, kLen) =>
          let boundStr := String.intercalate " " (ws.extract 0 (ws.size - kLen)).toList
          if boundStr.isEmpty then some (.counterCount (some k) .ge (.const 1))
          else (parseCmpBound? boundStr).map fun (op, v) => .counterCount (some k) op v
        | none =>
          (parseCmpBound? pre).map fun (op, v) => .counterCount none op v
    else
      match CounterKind.matchPhrase ((splitWords core).toList.map lower) with
      | some (n, k, consumed) =>
        if consumed == (splitWords core).size then
          some (.counterCount (some k) .ge (.const (Int.ofNat n)))
        else none
      | none =>
        if let some attStr := ((sl.dropSuffixLow? " attached to it").orElse fun _ =>
            sl.dropSuffixLow? " attached to them") then
          (parseNounPhrase attStr).map fun np => .hasAttachment np.filter
        else none

/-- Parse a `"that ..."` or trailing participial clause on a noun phrase. -/
private partial def parseThatClause? (raw : String) : Option ObjectPred :=
  let sl := LowerSlice.ofClean raw
  (parseThatClauseExactAndHistory? sl).orElse fun _ =>
    parseThatClauseCopyColorAndRel? parseObjectExpr? parseNounPhrase sl

/-- Parse a general `ObjectExpr` (either a simple object reference or a noun phrase). -/
partial def parseObjectExpr? (raw : String) : Option ObjectExpr :=
  let sl := LowerSlice.ofClean raw
  let s := sl.orig
  if let some obj := parseSimpleObjectExpr? s then
    some obj
  else if let some srcOfStr := sl.dropPrefixLow? "the source of " then
    (parseObjectExpr? srcOfStr).map ObjectExpr.sourceOf
  else if sl.low == "creatures that convoked this spell" || sl.low == "each creature that convoked this spell" ||
      sl.low == "creatures that convoked this permanent" || sl.low == "creatures that convoked it" then
    some .convokedByThis
  else if sl.low == "spells cast this turn" then
    some (.spellsCastThisTurn .any)
  else if sl.low == "spells cast before it this turn" then
    some (.spellsCastThisTurn .any true)
  else if sl.low == "spells you've cast this turn" || sl.low == "spells you cast this turn" then
    some (.spellsCastThisTurn .you)
  else if sl.low == "spells you've cast before it this turn" || sl.low == "spells you cast before it this turn" then
    some (.spellsCastThisTurn .you true)
  else if sl.low == "permanents sacrificed this turn" then
    some (.sacrificedThisTurn .any)
  else if sl.low == "permanents you've sacrificed this turn" || sl.low == "permanents you sacrificed this turn" then
    some (.sacrificedThisTurn .you)
  else if sl.low == "permanents your opponents have sacrificed this turn" || sl.low == "permanents your opponents sacrificed this turn" then
    some (.sacrificedThisTurn .opponent)
  else if let some pre := ((sl.dropSuffixLow? " spells you've cast before it this turn").orElse
      (fun _ => sl.dropSuffixLow? " spells you cast before it this turn")).filter
        (fun p => !(lower p).endsWith " and") then
    (parseNounPhrase (pre ++ " spells")).map fun np =>
      let cleanPred := match np.filter.pred with
        | .isKind .spell => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
        | other => other
      if cleanPred == .anyObject then .spellsCastThisTurn .you true
      else .filter (.spellsCastThisTurn .you true) cleanPred
  else if let some pre := ((sl.dropSuffixLow? " spells you've cast this turn").orElse
      (fun _ => sl.dropSuffixLow? " spells you cast this turn")).filter
        (fun p => !(lower p).endsWith " and") then
    (parseNounPhrase (pre ++ " spells")).map fun np =>
      let cleanPred := match np.filter.pred with
        | .isKind .spell => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
        | other => other
      if cleanPred == .anyObject then .spellsCastThisTurn .you
      else .filter (.spellsCastThisTurn .you) cleanPred
  else if sl.low == "spells they've cast this turn" || sl.low == "spells they cast this turn" ||
      sl.low == "spells that player has cast this turn" || sl.low == "spells that player cast this turn" then
    some (.spellsCastThisTurn .thatPlayer)
  else if let some pre := ((sl.dropSuffixLow? " spells they've cast this turn").orElse
      (fun _ => (sl.dropSuffixLow? " spells they cast this turn").orElse
      (fun _ => (sl.dropSuffixLow? " spells that player has cast this turn").orElse
      (fun _ => sl.dropSuffixLow? " spells that player cast this turn")))).filter
        (fun p => !(lower p).endsWith " and") then
    (parseNounPhrase (pre ++ " spells")).map fun np =>
      let cleanPred := match np.filter.pred with
        | .isKind .spell => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
        | other => other
      if cleanPred == .anyObject then .spellsCastThisTurn .thatPlayer
      else .filter (.spellsCastThisTurn .thatPlayer) cleanPred
  else if let some preAtt := (sl.dropSuffixLow? " that was attached to it").orElse
      (fun _ => sl.dropSuffixLow? " that were attached to it") then
    (parseNounPhrase preAtt).map fun np =>
      let flat := match np.filter.pred with | .all ps => ps | p => #[p]
      ObjectExpr.inZones .battlefield (ObjectPred.andAll (rankObjectPreds (flat.push (.attachedTo .triggerSubject))))
  else if let some (baseStr, predStr) := sl.splitFirstLow? " matching " false then
    match parseObjectExpr? baseStr,
        (parseNounPhrase predStr).map (·.filter.pred)
          |>.orElse (fun _ => (CardSubtype.ofOracle? predStr).map fun sub => .hasSubtype (.literal sub)) with
    | some b, some p => some (.filter b p)
    | _, _ => none
  else if let some (lhsStr, srcStr) := ((sl.splitFirstLow? " linked with " false).orElse fun _ =>
      sl.splitFirstLow? " assimilated with " false) then
    match parseObjectExpr? srcStr with
    | some src =>
      let ll := lower lhsStr
      if ll == "objects" || ll == "the objects" || ll == "permanents" || ll == "the permanents" ||
          ll == "the borg" || ll == "borg" then
        some (.linkedObjects src)
      else
        match parseNounPhrase lhsStr with
        | some np => some (.filter (.linkedObjects src) np.filter.pred)
        | none => some (.linkedObjects src)
    | none => none
  else if let some (lhsStr, srcStr) := sl.splitFirstLow? " used to craft " false then
    let srcObj? : Option ObjectExpr :=
      let slS := lower (cleanClause srcStr)
      if slS == "it" || isSelfObjectPhrase srcStr then some .this
      else parseObjectExpr? srcStr
    match srcObj? with
    | some src =>
      let ll := lower (cleanClause lhsStr)
      if ll == "the exiled cards" || ll == "exiled cards" || ll == "an exiled card" || ll == "exiled card" || ll == "the exiled card" then
        some (.craftedWith src)
      else
        match parseNounPhrase lhsStr with
        | some np =>
          let cleanPred := match np.filter.pred with
            | .isKind .card => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
            | other => other
          if cleanPred == .anyObject then some (.craftedWith src)
          else some (.filter (.craftedWith src) cleanPred)
        | none => some (.craftedWith src)
    | none => none
  else if let some (lhsStr, srcStr) := sl.splitFirstLow? " exiled with " false then
    match parseObjectExpr? srcStr with
    | some src =>
      let ll := lower lhsStr
      if ll == "cards" || ll == "the cards" || ll == "a card" || ll == "card" then
        some (.linkedExile src)
      else
        match parseNounPhrase lhsStr with
        | some np =>
          let cleanPred := match np.filter.pred with
            | .isKind .card => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
            | other => other
          if cleanPred == .anyObject then some (.linkedExile src)
          else some (.filter (.linkedExile src) cleanPred)
        | none => none
    | none => none
  else if let some preThisWay0 := ((sl.dropSuffixLow? " revealed this way").orElse fun _ =>
      (sl.dropSuffixLow? " destroyed this way").orElse fun _ =>
      (sl.dropSuffixLow? " exiled this way").orElse fun _ =>
      (sl.dropSuffixLow? " discarded this way").orElse fun _ =>
      sl.dropSuffixLow? " milled this way") then
    let preThisWay := ((dropSuffixCI? preThisWay0 " that was").orElse fun _ =>
      (dropSuffixCI? preThisWay0 " that were").orElse fun _ =>
      (dropSuffixCI? preThisWay0 " that is").orElse fun _ =>
      dropSuffixCI? preThisWay0 " that are") |>.getD preThisWay0
    let pl := lower preThisWay
    if pl == "cards" || pl == "the cards" || pl == "permanents" || pl == "the permanents" ||
        pl == "objects" || pl == "the objects" then
      some (.stepObjects ⟨0⟩)
    else
      match parseNounPhrase preThisWay with
      | some np =>
        let cleanPred := match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
        if cleanPred == .anyObject then some (.stepObjects ⟨0⟩)
        else some (.filter (.stepObjects ⟨0⟩) cleanPred)
      | none => some (.stepObjects ⟨0⟩)
  else if let some rest := sl.dropPrefixLow? "the bottom card of " then
    if let some whoStr := dropSuffixCI? rest " library" then
      let whoStr := (dropSuffixCI? whoStr "'s").getD whoStr
      (parsePlayerExpr? whoStr).map fun p => .bottomOfLibrary p (.const 1)
    else none
  else if let some rest := sl.dropPrefixLow? "the bottom " then
    if let some (cntStr, tail) := splitFirstCI? rest " cards of " then
      if let some whoStr := dropSuffixCI? tail " library" then
        let whoStr := (dropSuffixCI? whoStr "'s").getD whoStr
        match parseValueExpr cntStr, parsePlayerExpr? whoStr with
        | some v, some p => some (.bottomOfLibrary p v)
        | _, _ => none
      else none
    else none
  else if let some rest := sl.dropPrefixLow? "the top card of " then
    if let some whoStr := dropSuffixCI? rest " library" then
      let whoStr := (dropSuffixCI? whoStr "'s").getD whoStr
      (parsePlayerExpr? whoStr).map fun p => .topOfLibrary p (.const 1)
    else none
  else if let some rest := sl.dropPrefixLow? "the top " then
    if let some (cntStr, tail) := splitFirstCI? rest " cards of " then
      if let some whoStr := dropSuffixCI? tail " library" then
        let whoStr := (dropSuffixCI? whoStr "'s").getD whoStr
        match parseValueExpr cntStr, parsePlayerExpr? whoStr with
        | some v, some p => some (.topOfLibrary p v)
        | _, _ => none
      else none
    else none
  else if let some (lhs, rhs) := sl.splitFirstLow? " other than " false then
    match parseObjectExpr? lhs, parseObjectExpr? rhs with
    | some a, some b => some (.diff a b)
    | _, _ => none
  else
    match parseNounPhrase s with
    | some np => some np.filter.toExpr
    | none =>
      match sl.splitFirstLow? " and " false with
      | some (lhs, rhs) =>
        match parseObjectExpr? lhs, parseObjectExpr? rhs with
        | some a, some b => some (.union #[a, b])
        | _, _ => none
      | none => none

/-- Peel trailing `that`/`with`/`without`/zone/controller suffixes right-to-left using
`LowerSlice` (one lowercase pass per peeled clause). -/
private partial def peelNounTrailingClauses (s0 : String) :
    String × ZoneSetSpec × Bool × Array ObjectPred × Array ObjectPred := Id.run do
  let mut s := s0
  let mut extraPreds : Array ObjectPred := #[]
  let mut ctrlPreds : Array ObjectPred := #[]
  let mut zones : ZoneSetSpec := .battlefield
  let mut explicitZone := false
  let mut progress := true
  while progress do
    progress := false
    let sl := LowerSlice.of s
    if let some (s', z', ez', cp', ep') :=
        (peelNounTrailingStepA? parseThatClause? parseObjectExpr? parseNounPhrase sl zones explicitZone ctrlPreds extraPreds).orElse
        (fun _ => peelNounTrailingStepB? parseWithClauseAtom? sl zones explicitZone ctrlPreds extraPreds) then
      s := s'; zones := z'; explicitZone := ez'; ctrlPreds := cp'; extraPreds := ep'; progress := true
  return (s, zones, explicitZone, ctrlPreds, extraPreds)

/-- Stage-4 compositional Oracle noun-phrase parser:
`[quantifier] [another/other] [target] [modifiers] <type/subtype/noun> [controller] [zone] [with/without ...] [that ...]`. -/
partial def parseNounPhrase (raw : String) : Option ParsedNounPhrase := Id.run do
  let s0 := cleanClause raw
  if s0.isEmpty then return none
  let low0 := lower s0
  -- Bare `"you"` is always the player pronoun, never the MB2 playtest planeswalker subtype `You`.
  if low0 == "you" then return none
  if low0 == "your commander" then
    return some { quantifier := .singular, isTarget := false, filter := { zones := .battlefield, pred := .all #[.isCommander, .ownedBy .you] } }
  if low0 == "your commanders" || low0 == "commanders you own in any zone" ||
      low0 == "commander you own in any zone" ||
      low0 == "commander cards you own in any zone" ||
      low0 == "commander card you own in any zone" then
    return some { quantifier := .plural, isTarget := false, filter := { zones := .allZones, pred := .all #[.isCommander, .ownedBy .you] } }
  if low0 == "your commander you control" then
    return some { quantifier := .singular, isTarget := false, filter := { zones := .battlefield, pred := .all #[.isCommander, .controlledBy .you, .ownedBy .you] } }

  -- 0. Compound `"<A> card or <B>"` / `"<A> or <B>"` disjunctions with per-branch modifiers.
  let stripPlainCard (p : ObjectPred) : ObjectPred :=
    match p with
    | .isKind .card => .anyObject
    | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
    | other => other
  let sl0 := LowerSlice.of s0
  -- Multi-item `"a <X> card, a <Y> card, or a <Z> card"` disjunction (`An Unearthly Child`).
  if (sl0.startsWithLow "a " || sl0.startsWithLow "an ") &&
      (sl0.low.contains ", or a " || sl0.low.contains ", or an ") &&
      (sl0.low.contains ", a " || sl0.low.contains ", an ") then
    if let some (headList, lastItem) := (sl0.splitLastLow? ", or " false) then
      let rawItems := (headList.splitOn ", ").map cleanClause |>.filter (!·.isEmpty)
      let allItems := rawItems ++ [cleanClause lastItem]
      if allItems.length ≥ 3 && allItems.all (fun it => let l := lower it; l.startsWith "a " || l.startsWith "an ") then
        let parsed := allItems.filterMap parseNounPhrase
        if parsed.length == allItems.length then
          if let some np0 := parsed.head? then
            let allHaveCard := parsed.all fun np =>
              match np.filter.pred with
              | .isKind .card => true
              | .all ps => ps.contains (.isKind .card)
              | _ => false
            let branchPreds := parsed.toArray.map fun np => stripPlainCard np.filter.pred
            let anyP := ObjectPred.any branchPreds
            let finalPred := if allHaveCard then ObjectPred.all #[anyP, .isKind .card] else anyP
            return some {
              quantifier := np0.quantifier
              isTarget := np0.isTarget
              filter := { zones := np0.filter.zones, pred := finalPred }
            }
  if let some (lhs, rhs) := sl0.splitFirstLow? " card or " false then
    match parseNounPhrase (lhs ++ " card"), parseNounPhrase rhs with
    | some np1, some np2 =>
      if np1.filter.zones == np2.filter.zones || np1.filter.zones == .battlefield then
        let p1 := stripPlainCard np1.filter.pred
        let p2 := stripPlainCard np2.filter.pred
        let flatBranches :=
          let b1 := match p1 with | .any ps => ps | x => #[x]
          let b2 := match p2 with | .any ps => ps | x => #[x]
          b1 ++ b2
        return some {
          quantifier := np1.quantifier
          isTarget := np1.isTarget
          filter := { zones := np2.filter.zones, pred := .all #[.any flatBranches, .isKind .card] }
        }
    | _, _ => pure ()
  if let some (lhsRaw, rhsPre, modPfx) :=
      (sl0.splitFirstLow? ", or nonbasic " false).map (fun (a, b) => (a, b, "nonbasic "))
      |>.orElse (fun _ => (sl0.splitFirstLow? ", or basic " false).map (fun (a, b) => (a, b, "basic ")))
      |>.orElse (fun _ => (sl0.splitFirstLow? ", or legendary " false).map (fun (a, b) => (a, b, "legendary "))) then
    let lhsRawToks := splitWords lhsRaw
    let (lhsIdx, quant0, hasExplicitQuant0, _, sawPluralLead0, isTarget0) := parseNounLeadingQuant lhsRawToks
    let lhsTail := String.intercalate " " (lhsRawToks.extract lhsIdx lhsRawToks.size).toList
    let lhsParts := (lhsTail.splitOn ",").map cleanClause |>.filter (!·.isEmpty)
    let lhsPreds := lhsParts.filterMap fun p => (parseNounPhrase p).map (fun np => stripPlainCard np.filter.pred)
    if lhsParts.length ≥ 2 && lhsPreds.length == lhsParts.length then
      if let some rhsNp := parseNounPhrase (modPfx ++ rhsPre) then
        let p2 := stripPlainCard rhsNp.filter.pred
        let hasCard := (lower rhsPre).contains " card"
        let anyP := ObjectPred.any (lhsPreds.toArray.push p2)
        let pred := if hasCard then ObjectPred.all #[anyP, .isKind .card] else anyP
        let finalQuant := if !hasExplicitQuant0 && sawPluralLead0 then .plural else quant0
        return some {
          quantifier := finalQuant
          isTarget := isTarget0
          filter := { zones := rhsNp.filter.zones, pred }
        }
  let joinLhs (pre tail : String) : String :=
    if pre.isEmpty then tail else pre ++ " " ++ tail
  if let some (lhs, rhs) :=
      (sl0.splitFirstLow? "basic land or " false).map (fun (pre, r) => (joinLhs pre "basic land", r))
      |>.orElse (fun _ => (sl0.splitFirstLow? "plains or nonland " false).map (fun (pre, r) => (joinLhs pre "Plains", "nonland " ++ r)))
      |>.orElse (fun _ => (sl0.splitFirstLow? "plains or creature with " false).map (fun (pre, r) => (joinLhs pre "Plains", "creature with " ++ r)))
      |>.orElse (fun _ => (sl0.splitFirstLow? " or basic " false).map (fun (pre, r) => (pre, "basic " ++ r)))
      |>.orElse (fun _ => (sl0.splitFirstLow? " or nonbasic " false).map (fun (pre, r) => (pre, "nonbasic " ++ r)))
      |>.orElse (fun _ =>
        match (sl0.splitFirstLow? " and/or other " false).orElse (fun _ => sl0.splitFirstLow? " or other " false) with
        | some (pre, r) => some (pre, "other " ++ r)
        | none => none)
      |>.orElse (fun _ =>
        match (sl0.splitFirstLow? "legendary and/or " false).orElse (fun _ => sl0.splitFirstLow? "legendary or " false) with
        | some (pre, r) => some (joinLhs pre "legendary card", r)
        | none => none)
      |>.orElse (fun _ =>
        match sl0.splitFirstLow? " or legendary " false with
        | some (pre, r) =>
          let rLow := lower r
          if !rLow.contains " control" && !rLow.contains " in " &&
              rLow != "spell" && rLow != "spells" &&
              !rLow.endsWith " spell" && !rLow.endsWith " spells" then
            some (pre, "legendary " ++ r)
          else none
        | none => none) then
    match parseNounPhrase lhs, parseNounPhrase rhs with
    | some np1, some np2 =>
      let p1 := stripPlainCard np1.filter.pred
      let p2 := stripPlainCard np2.filter.pred
      let hasCard := (lower rhs).contains " card"
      let pred := if hasCard then ObjectPred.all #[.any #[p1, p2], .isKind .card] else .any #[p1, p2]
      return some {
        quantifier := np1.quantifier
        isTarget := np1.isTarget
        filter := { zones := np2.filter.zones, pred }
      }
    | _, _ => pure ()
  if let some (lhsPre, rhs) := sl0.splitFirstLow? " spell or " false then
    let rLow := lower rhs
    if rLow.endsWith " spell" || rLow.endsWith " spells" then
      let stripPlainSpell : ObjectPred → ObjectPred
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
        | p => p
      match parseNounPhrase (lhsPre ++ " spell"), parseNounPhrase rhs with
      | some np1, some np2 =>
        let p1 := stripPlainSpell np1.filter.pred
        let p2 := stripPlainSpell np2.filter.pred
        return some {
          quantifier := np1.quantifier
          isTarget := np1.isTarget
          filter := { zones := .stack, pred := ObjectPred.andAll (rankObjectPreds #[.any #[p1, p2], .isKind .spell]) }
        }
      | _, _ => pure ()

  -- 1. Peel trailing clauses right-to-left.
  let (s1, zones0, explicitZone, ctrlPreds, extraPreds) := peelNounTrailingClauses s0
  -- 1a. Handle `"each equipped creature and Equipment"` / `"equipped creature and Equipment"` (`Hemlock Vial`)
  let s1Low := lower (cleanClause s1)
  if s1Low == "each equipped creature and equipment" || s1Low == "equipped creature and equipment" ||
      s1Low == "equipped creatures and equipment" || s1Low == "all equipped creatures and equipment" ||
      s1Low == "equipped creature or equipment" || s1Low == "equipped creatures or equipment" ||
      s1Low == "creatures with equipment attached to it or equipment" ||
      s1Low == "creature with equipment attached to it or equipment" then
    let eqAtt : ObjectPred := .hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }
    let eqCreOrEq : ObjectPred := .any #[.all #[.hasType .creature, eqAtt], .hasSubtype (.literal .equipment)]
    let allPreds := rankObjectPreds (#[eqCreOrEq] ++ ctrlPreds ++ extraPreds)
    return some {
      quantifier := if s1Low.startsWith "each " then .each else .plural
      isTarget := false
      filter := { zones := zones0, pred := ObjectPred.andAll allPreds }
    }
  -- 1b. Handle `"<type1>, <type2>, or tapped <type3>"` / `"<type1> or tapped <type2>"` (`Summon: Yojimbo`)
  let s1Sl := LowerSlice.of s1
  if let some (lhsRaw, rhsTap) := (s1Sl.splitFirstLow? ", or tapped " false).orElse
      (fun _ => s1Sl.splitFirstLow? " or tapped " false) then
    let lhsRawToks := splitWords lhsRaw
    let (lhsIdx, quant0, hasExplicitQuant0, _, sawPluralLead0, isTarget0) := parseNounLeadingQuant lhsRawToks
    let lhsTail := String.intercalate " " (lhsRawToks.extract lhsIdx lhsRawToks.size).toList
    let lhsTailLow := lower lhsTail
    let isCombatModOnly := lhsTailLow == "attacking" || lhsTailLow == "blocking" || lhsTailLow == "attacking, blocking"
    let lhsParts := (lhsTail.splitOn ",").map cleanClause |>.filter (!·.isEmpty)
    let lhsPreds := lhsParts.filterMap fun p => (parseNounPhrase p).map (·.filter.pred)
    if !isCombatModOnly && !lhsParts.isEmpty && lhsPreds.length == lhsParts.length then
      if let some rhsNp := parseNounPhrase ("tapped " ++ rhsTap) then
        let anyP := ObjectPred.any (lhsPreds.toArray.push rhsNp.filter.pred)
        let allPreds := rankObjectPreds (#[anyP] ++ ctrlPreds ++ extraPreds)
        let finalQuant := if !hasExplicitQuant0 && sawPluralLead0 then .plural else quant0
        return some {
          quantifier := finalQuant
          isTarget := isTarget0
          filter := { zones := zones0, pred := ObjectPred.andAll allPreds }
        }

  -- 2. Parse leading quantifier, optional `another`/`other`, and optional `target`.
  let s2 := ((dropPrefixCI? s1 "each of ").getD s1).replace " and/or " " or "
  let rawToks := splitWords s2
  let tokHasComma := rawToks.map (·.endsWith ",")
  let toks := rawToks.map fun w => if w.endsWith "," then (w.dropEnd 1).copy else w
  if toks.isEmpty then return none
  let (idx0, quant, hasExplicitQuant, otherBeforeTarget, sawPluralLead, isTarget) := parseNounLeadingQuant toks
  let (idx, zones0, explicitZone) : Nat × ZoneSetSpec × Bool :=
    if !explicitZone && toks[idx0]?.map (fun t => lower (stripTrailingComma t)) == some "exiled" then
      (idx0 + 1, .exile, true)
    else (idx0, zones0, explicitZone)

  -- 3. Scan modifiers and head noun(s).
  let some (preds, sawPluralBody, sawSpellHead, sawCardHead) := scanNounTokens toks idx otherBeforeTarget tokHasComma | return none
  let sawPluralHead := sawPluralLead || sawPluralBody

  -- 4. Infer default zone & sort predicates into canonical MTG Oracle order.
  let zones :=
    if !explicitZone && sawSpellHead then ZoneSetSpec.stack
    else if !explicitZone && (preds.contains (.isKind .suspended) || preds.contains (.isKind .foretold)) then ZoneSetSpec.exile
    else if !explicitZone && sawCardHead && ctrlPreds.isEmpty then ZoneSetSpec.battlefield
    else zones0
  let rawAllPreds := rankObjectPreds (preds ++ ctrlPreds ++ extraPreds)
  let mentionsCand : Bool :=
    rawAllPreds.any fun
      | .shares _ .candidate _ => true
      | _ => false
  let allPreds :=
    if mentionsCand then
      rawAllPreds.map fun
        | .otherThan .this => .otherThan .candidate
        | other => other
    else rawAllPreds
  let finalQuant :=
    if !hasExplicitQuant && sawPluralHead then .plural else quant
  return some {
    quantifier := finalQuant
    isTarget
    filter := { zones, pred := ObjectPred.andAll allPreds }
  }

/-- Stage-4 compositional Oracle value-expression parser (`ValueExpr`). -/
partial def parseValueExpr (raw : String) : Option ValueExpr := Id.run do
  let mut s := cleanClause raw
  if s.isEmpty then return none
  if let some rest := dropPrefixCI? s "where x is " then s := rest
  else if let some rest := dropPrefixCI? s "equal to " then s := rest
  let sl := LowerSlice.of s
  if let some v := exactValueMap.get? sl.low then return some v
  if let some n := parseIntWord? s then return some (.const n)
  if let some v := parseValueCombinator? parseValueExpr sl then return some v
  if let some v := parseValuePlayerMetric? parseObjectExpr? sl then return some v
  if let some v := parseValueAggregateAndCounter? parseObjectExpr? sl then return some v
  -- Rich player-filter counts needing `parseNounPhrase` (e.g. opponents who control more creatures than you,
  -- opponents who control a creature with power 4 or greater, opponents dealt combat damage by this or a Dragon).
  let pfRest? : Option String :=
    (sl.dropPrefixLow? "the number of players matching ").orElse fun _ =>
    (sl.dropPrefixLow? "the number of ").orElse fun _ =>
    sl.dropPrefixLow? "for each "
  if let some pfRest := pfRest? then
    let pfLow := lower (cleanClause pfRest)
    if let some (head, predStr) := splitFirstCI? pfLow " who " then
      let rel? : Option PlayerRelation :=
        match head.trimAscii.copy with
        | "a player" | "the player" | "player" | "players" | "any player" | "each player" => some .anyPlayer
        | "an opponent" | "opponent" | "opponents" | "your opponents" | "any opponent" | "each opponent" => some .opponent
        | "a teammate" | "teammate" | "teammates" | "each teammate" => some .teammate
        | _ => none
      if let some rel := rel? then
        let pSl := LowerSlice.of predStr
        if let some moreRest := (pSl.dropPrefixLow? "controls more ").orElse (fun _ => pSl.dropPrefixLow? "control more ") then
          if let some npStr := dropSuffixCI? moreRest " than you" then
            if let some np := parseNounPhrase npStr then
              return some (.playerMetric .one (.matching rel (.controlsMoreThan .you np.filter.pred)))
        if let some ctrlRest := (pSl.dropPrefixLow? "controls ").orElse (fun _ => pSl.dropPrefixLow? "control ") then
          if let some np := parseNounPhrase ctrlRest then
            return some (.playerMetric .one (.matching rel (.controls np.filter (.const 1))))
        if let some dmgRest0 := (pSl.dropPrefixLow? "were dealt ").orElse (fun _ => pSl.dropPrefixLow? "was dealt ") then
          if let some dmgRest := dropSuffixCI? dmgRest0 " this turn" then
            let (combatOnly, afterDmg?) : Bool × Option String :=
              if let some r := dropPrefixCI? dmgRest "combat damage" then (true, some r)
              else if let some r := dropPrefixCI? dmgRest "damage" then (false, some r)
              else (false, none)
            if let some afterDmg := afterDmg? then
              let aTrim := afterDmg.trimAscii.copy
              if aTrim.isEmpty then
                return some (.playerMetric .one (.matching rel (.wasDealtDamageThisTurn combatOnly none)))
              else if let some byStr := dropPrefixCI? aTrim "by " then
                let parseSrcAtom (x : String) : Option ObjectPred :=
                  let xl := lower (cleanClause x)
                  if isSelfObjectPhrase xl then some (.sameAs .this)
                  else (parseNounPhrase x).map (·.filter.pred)
                let srcPred? : Option ObjectPred :=
                  match splitFirstCI? byStr " or " with
                  | some (lhs, rhs) =>
                    match parseSrcAtom lhs, parseSrcAtom rhs with
                    | some p1, some p2 => some (.any #[p1, p2])
                    | _, _ => parseSrcAtom byStr
                  | none => parseSrcAtom byStr
                if let some sp := srcPred? then
                  return some (.playerMetric .one (.matching rel (.wasDealtDamageThisTurn combatOnly (some sp))))
  return none

end

/-- Parse a count phrase (`"a"`/`"an"`/`"one"`/`"two"`/`"3"`/`"X"`/`ValueExpr`). -/
def parseCountVal? (raw : String) : Option ValueExpr :=
  let s := cleanClause raw
  let l := lower s
  if l == "a" || l == "an" then some (.const 1)
  else if l == "x" then some .chosenX
  else if l == "that many" || l == "that much" then some .eventAmount
  else
    match parseNatWord? s with
    | some n => some (.const (Int.ofNat n))
    | none => parseValueExpr s

/-- Parse a signed stat delta (`+P`, `−P`, `+X`, `−X`) into `ValueExpr`. -/
def parseSignedVal? (raw : String) : Option ValueExpr :=
  let s := raw.trimAscii.copy
  if s.isEmpty then none
  else if s == "+X" || s == "+x" || s == "X" || s == "x" then some .chosenX
  else if s == "-X" || s == "-x" || s == "−X" || s == "−x" then
    some (.binary .sub (.const 0) .chosenX)
  else if s.startsWith "+" then
    let rest := (s.drop 1).trimAscii.copy
    match parseNatWord? rest with
    | some n => some (.const (Int.ofNat n))
    | none => parseValueExpr rest
  else if s.startsWith "-" || s.startsWith "−" then
    let rest := (s.drop 1).trimAscii.copy
    match parseNatWord? rest with
    | some n => some (.const (-(Int.ofNat n)))
    | none => (parseValueExpr rest).map fun v => .binary .sub (.const 0) v
  else
    match parseNatWord? s with
    | some n => some (.const (Int.ofNat n))
    | none => parseValueExpr s

/-- Parse `"+2/+1"`, `"−1/−1"`, `"+X/+0"`, `"+0/+8"` into `(powerVal, toughnessVal)`. -/
def parsePTDeltaExpr? (raw : String) : Option (ValueExpr × ValueExpr) :=
  let s := (cleanClause raw).replace "−" "-"
  match s.splitOn "/" with
  | [p, t] =>
    if (p.startsWith "+" || p.startsWith "-") && (t.startsWith "+" || t.startsWith "-") then
      match parseSignedVal? p, parseSignedVal? t with
      | some pv, some tv => some (pv, tv)
      | _, _ => none
    else none
  | _ => none

/-- Parse fixed `"+2/+1"` or `"−1/−1"` into `Int × Int`. -/
def parsePTDeltaInt? (raw : String) : Option (Int × Int) :=
  match parsePTDeltaExpr? raw with
  | some (.const p, .const t) => some (p, t)
  | _ => none

/-- Parse a counter phrase (`"a +1/+1 counter"`, `"two shield counters"`, `"X loyalty counters"`,
`"a number of +1/+1 counters equal to ..."`). -/
def parseCounterSpec? (raw : String) : Option (CounterKind × ValueExpr) := Id.run do
  let s := cleanClause raw
  let ws := (splitWordsRaw s).toList.map lower
  if let some (n, kind, consumed) := CounterKind.matchPhrase ws then
    if consumed == ws.length then
      return some (kind, .const (Int.ofNat n))
  let core? :=
    (dropSuffixCI? s " counters").orElse (fun _ => dropSuffixCI? s " counter")
  let some core := core? | return none
  let cws := splitWordsRaw core
  if hcws : cws.size < 2 then return none
  else
    if hcws3 : cws.size >= 3 then
      if let some (kind, kLen) := CounterKind.ofPrefix [lower cws[cws.size - 2], lower cws[cws.size - 1]] then
        if kLen == 2 then
          let cntStr := String.intercalate " " (cws.extract 0 (cws.size - 2)).toList
          if let some v := parseCountVal? cntStr then
            return some (kind, v)
    if let some (kind, kLen) := CounterKind.ofPrefix [lower cws[cws.size - 1]] then
      if kLen == 1 then
        let cntStr := String.intercalate " " (cws.extract 0 (cws.size - 1)).toList
        if let some v := parseCountVal? cntStr then
          return some (kind, v)
    return none

end Mtg.Engine.Parser
