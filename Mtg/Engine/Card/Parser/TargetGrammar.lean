import Mtg.Engine.Card.Targeting
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.ExprNounValue

/-!
# Stage-4 Compositional Targeting Grammar (`TargetGrammar`, CR 115)

Compositional lowering of object, player, CR 115.4 `"any target"`, stack-ability,
multi-domain, and multi-slot target phrases into `TargetSlot` / `TargetSpec`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine

/-- Add `.hasType .creature` after bare battlefield creature-subtype predicates
(e.g. `"target Elf you control"`, `"target Goblin or Orc you control"`), while
leaving non-creature subtypes (`Equipment`, `Aura`, `Forest`, ...) and non-battlefield
cards untouched. -/
private def normalizeTargetObjectPred (zones : ZoneSetSpec) (pred : ObjectPred) : ObjectPred :=
  if zones != .battlefield then pred
  else
    let atoms := match pred with | .all ps => ps | p => #[p]
    let hasExplicitTypeOrKind := atoms.any fun
      | .hasType _ | .not (.hasType _) | .isKind _ => true
      | .any ps =>
        ps.any (fun
          | .hasType _ | .hasSupertype _ => true
          | .all inner => inner.any (fun | .hasType _ => true | _ => false)
          | _ => false)
      | _ => false
    if hasExplicitTypeOrKind || pred == ObjectPred.worthy then pred
    else
      let isCreatureSubAtom : ObjectPred → Bool
        | .hasSubtype (.literal s) => s.isCreatureType
        | .any ps =>
          !ps.isEmpty && ps.all (fun
            | .hasSubtype (.literal s) => s.isCreatureType
            | _ => false)
        | _ => false
      let rec insertAfterSub : List ObjectPred → Bool → List ObjectPred
        | [], _ => []
        | a :: rest, false =>
          if isCreatureSubAtom a then a :: .hasType .creature :: rest
          else a :: insertAfterSub rest false
        | xs, true => xs
      let updated := insertAfterSub atoms.toList false
      if updated.length == atoms.size then pred
      else ObjectPred.andAll (rankObjectPreds updated.toArray)

/-- Strip a leading target quantifier (`"up to N "`, `"up to X "`, `"up to that many "`,
`"any number of "`, `"lo or hi "`, `"N "`, `"X "`). Returns `(count, rest, hasExplicitQuant, xBound?)`. -/
private def stripTargetQuantPrefix (s : String) : CountRange × String × Bool × Option ValueExpr := Id.run do
  let toks := splitWords s
  if h0 : 0 < toks.size then
    let w0 := lower toks[0]
    if w0 == "x" && toks.size >= 2 then
      return (.exactX, String.intercalate " " (toks.toList.drop 1), true, none)
    if h3 : toks.size >= 3 then
      let w1 := lower toks[1]
      let w2 := lower toks[2]
      if w0 == "any" && w1 == "number" && w2 == "of" then
        return (.anyNumber, String.intercalate " " (toks.toList.drop 3), true, none)
      if h4 : toks.size >= 4 then
        if w0 == "up" && w1 == "to" && w2 == "that" && lower toks[3] == "many" then
          return (.upToX, String.intercalate " " (toks.toList.drop 4), true, some .eventAmount)
        if w0 == "up" && w1 == "to" && w2 == "one" && lower toks[3] == "hundred" then
          return (.upTo 100, String.intercalate " " (toks.toList.drop 4), true, none)
        if w2 == "or" then
          let t0 := (toks[0].replace "," "").trimAscii.copy
          let t1 := (toks[1].replace "," "").trimAscii.copy
          match parseNatWord? t0, parseNatWord? t1, parseNatWord? toks[3] with
          | some lo, some mid, some hi =>
            if lo >= 1 && mid == lo + 1 && hi == mid + 1 then
              return (.between lo hi, String.intercalate " " (toks.toList.drop 4), true, none)
          | _, _, _ => pure ()
      if w0 == "that" && w1 == "many" &&
          (w2 == "target" || w2 == "targets" || w2 == "other") then
        return (.exactX, String.intercalate " " (toks.toList.drop 2), true, some .eventAmount)
      if w0 == "up" && w1 == "to" && w2 == "x" then
        return (.upToX, String.intercalate " " (toks.toList.drop 3), true, none)
      if w0 == "up" && w1 == "to" then
        if let some n := parseNatWord? toks[2] then
          return (.upTo n, String.intercalate " " (toks.toList.drop 3), true, none)
      if w1 == "or" || w1 == "to" then
        match parseNatWord? toks[0], parseNatWord? toks[2] with
        | some lo, some hi =>
          if lo >= 1 && hi > lo then
            return (.between lo hi, String.intercalate " " (toks.toList.drop 3), true, none)
        | _, _ => pure ()
    if let some n := parseNatWord? toks[0] then
      if n >= 1 then
        return (.exact n, String.intercalate " " (toks.toList.drop 1), true, none)
  return (.exact 1, s, false, none)

/-- Parse a `PlayerPred` after `"player who "` / `"opponent who "` (matching `printPlayerPred`). -/
private def parsePlayerPredClause? (raw : String) : Option PlayerPred := Id.run do
  let sl := LowerSlice.ofClean raw
  let low := sl.low
  if low == "is the monarch" then return some .isMonarch
  if low == "is the active player" then return some .isActivePlayer
  if low == "is the defending player" then return some .isDefendingPlayer
  if low == "has the most life or is tied for most life" || low == "has the most life" then
    return some .mostLife
  if low == "has the city's blessing" || low == "has the citys blessing" then
    return some (.hasDesignation .citysBlessing)
  if low == "has an enduring story" then
    return some (.hasDesignation .enduringStory)
  if let some rest := (sl.dropPrefixLow? "controls ").orElse (fun _ => sl.dropPrefixLow? "control ") then
    if let some (cntStr, npStr) := splitFirstCI? rest " or more " then
      match parseValueExpr cntStr, parseNounPhrase npStr with
      | some v, some np => return some (.controls np.filter v)
      | _, _ => pure ()
    if let some np := parseNounPhrase rest then
      return some (.controls np.filter (.const 1))
  if let some rest := (sl.dropPrefixLow? "has ").orElse (fun _ => sl.dropPrefixLow? "have ") then
    let rSl := LowerSlice.of rest
    if let some b := rSl.dropSuffixLow? " life" then
      if let some (op, v) := parseCmpBound? b then return some (.metric .life op v)
    if let some b := (rSl.dropSuffixLow? " cards in hand").orElse (fun _ => rSl.dropSuffixLow? " cards in their hand") then
      if let some (op, v) := parseCmpBound? b then return some (.metric .handSize op v)
    if let some b := (rSl.dropSuffixLow? " cards in their graveyard").orElse (fun _ => rSl.dropSuffixLow? " cards in graveyard") then
      if let some (op, v) := parseCmpBound? b then return some (.metric .graveyardSize op v)
    if let some b := (rSl.dropSuffixLow? " poison counters").orElse (fun _ => rSl.dropSuffixLow? " poison counter") then
      if let some (op, v) := parseCmpBound? b then return some (.metric .poisonCounters op v)
    if let some (n, k, consumed) := CounterKind.matchPhrase ((splitWords rest).toList.map lower) then
      if consumed == (splitWords rest).size then
        return some (.metric (.counterCount k) .ge (.const (Int.ofNat n)))
  if let some rest := (sl.dropPrefixLow? "doesn't have ").orElse (fun _ => sl.dropPrefixLow? "don't have ") then
    if let some (_, k, consumed) := CounterKind.matchPhrase ((splitWords rest).toList.map lower) then
      if consumed == (splitWords rest).size then
        return some (.metric (.counterCount k) .eq (.const 0))
  if let some rest := sl.dropPrefixLow? "was dealt " then
    if let some body := dropSuffixCI? rest " this turn" then
      let bLow := lower body
      if bLow.startsWith "combat damage" || bLow.startsWith "damage" then
        let (combatOnly, afterDmg) : Bool × String :=
          match dropPrefixCI? body "combat damage" with
          | some r => (true, r.trimAscii.copy)
          | none => (false, ((dropPrefixCI? body "damage").getD "").trimAscii.copy)
        if afterDmg.isEmpty then
          return some (.wasDealtDamageThisTurn combatOnly none 1)
        else if let some byRest := dropPrefixCI? afterDmg "by " then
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
            else (parseNounPhrase srcStr).map (·.filter.pred)
          if srcPred?.isSome || lower srcStr == "sources" || lower srcStr == "source" then
            return some (.wasDealtDamageThisTurn combatOnly srcPred? minD)
  return none

/-- Parse a player-target phrase after stripping `"target "` (e.g. `"player"`,
`"opponent"`, `"players"`, `"player who controls an artifact"`, `"opponent whose turn it is"`). -/
private def parseTargetPlayerDomain? (raw : String) : Option TargetDomain := Id.run do
  let sl := LowerSlice.ofClean raw
  let low := sl.low
  if low == "player" || low == "players" then return some (.player .any)
  if low == "opponent" || low == "opponents" then return some (.player .opponent)
  if low == "teammate" || low == "teammates" then return some (.player .teammate)
  if low == "defending player" then return some (.player .defendingPlayer)
  if low == "opponent whose turn it is" || low == "opponent who is the active player" then
    return some (.player { relation := .opponent, pred := .isActivePlayer })
  if low == "player whose turn it is" || low == "player who is the active player" then
    return some (.player { relation := .anyPlayer, pred := .isActivePlayer })
  if let some (head, predStr) := sl.splitFirstLow? " who " false then
    let rel? : Option PlayerRelation :=
      match lower head with
      | "player" | "players" => some .anyPlayer
      | "opponent" | "opponents" => some .opponent
      | "teammate" | "teammates" => some .teammate
      | _ => none
    match rel? with
    | some rel =>
      if let some p := parsePlayerPredClause? predStr then
        return some (.player { relation := rel, pred := p })
    | none => pure ()
  return none

/-- Parse a stack-ability target domain after stripping `"target "` (e.g.
`"activated or triggered ability you control from an artifact source"`). -/
private def parseStackAbilityDomain? (raw : String) : Option TargetDomain := Id.run do
  let sl := LowerSlice.ofClean raw
  let kindAndRest? : Option (StackAbilityTargetKind × String) :=
    ((sl.dropPrefixLow? "activated or triggered abilities").orElse fun _ =>
      sl.dropPrefixLow? "activated or triggered ability").map (.activatedOrTriggered, ·)
    |>.orElse fun _ =>
      ((sl.dropPrefixLow? "activated abilities").orElse fun _ =>
        sl.dropPrefixLow? "activated ability").map (.activated, ·)
    |>.orElse fun _ =>
      ((sl.dropPrefixLow? "triggered abilities").orElse fun _ =>
        sl.dropPrefixLow? "triggered ability").map (.triggered, ·)
  let some (kind, rest) := kindAndRest? | return none
  let mut r := rest.trimAscii.copy
  let mut srcPred : ObjectPred := .anyObject
  if let some (beforeFrom, fromStr) := splitFirstCI? r " from " then
    let inner := (dropSuffixCI? fromStr " source").getD fromStr
    let inner := (dropPrefixCI? inner "an ").getD ((dropPrefixCI? inner "a ").getD inner)
    if let some ty := CardType.ofOracle? inner then
      srcPred := .hasType ty
      r := beforeFrom.trimAscii.copy
    else if let some np := parseNounPhrase inner then
      srcPred := np.filter.pred
      r := beforeFrom.trimAscii.copy
    else
      return none
  let rl := lower r
  let ctrl : PlayerFilter ←
    if rl.isEmpty then .any
    else if rl == "you control" then .you
    else if rl == "an opponent controls" || rl == "opponents control" then .opponent
    else if rl == "that player controls" then .thatPlayer
    else return none
  return some (.stackAbility ctrl srcPred kind)

private def groupConstraintSuffixes : Array (String × GroupTargetConstraint) := #[
  (" that share a color", .shareCharacteristic .color),
  (" that share a card type", .shareCharacteristic .cardType),
  (" that share a permanent type", .shareCharacteristic .permanentType),
  (" that share a creature type", .shareCharacteristic .creatureType),
  (" that share a land type", .shareCharacteristic .landType),
  (" that share a subtype", .shareCharacteristic .subtype),
  (" with different controllers", .distinctControllers),
  (" controlled by different players", .distinctControllers),
  (" controlled by the same player", .sameController),
  (" with different names", .distinctNames),
  (" with different powers", .distinctPowers),
  (" with equal toughness", .sameToughness),
  (" of each card type", .distinctCardTypes)
]

/-- Parse one Oracle target phrase corresponding to a single `"target"` word
(CR 115.1 / 115.4 / 601.2c). -/
partial def parseTargetSlot (raw : String) : Option TargetSlot := Id.run do
  let mut s := cleanClause raw
  if s.isEmpty then return none

  -- 1. Optional `"for each opponent, ..."` / `"for any number of opponents, ..."` prefix.
  let mut forEach? : Option PlayerFilter := none
  let mut upgradeToUpTo := false
  if let some rest := (dropPrefixCI? s "for each opponent, ").orElse
      (fun _ => dropPrefixCI? s "for each opponent ") then
    forEach? := some .opponent; s := rest
  else if let some rest := (dropPrefixCI? s "for each player, ").orElse
      (fun _ => dropPrefixCI? s "for each player ") then
    forEach? := some .any; s := rest
  else if let some rest := (dropPrefixCI? s "for any number of opponents, ").orElse
      (fun _ => dropPrefixCI? s "for any number of opponents ") then
    forEach? := some .opponent; upgradeToUpTo := true; s := rest
  else if let some rest := (dropPrefixCI? s "for any number of players, ").orElse
      (fun _ => dropPrefixCI? s "for any number of players ") then
    forEach? := some .any; upgradeToUpTo := true; s := rest

  -- 2. Optional trailing `of ...'s choice` / `chosen at random` / `GroupTargetConstraint` suffix.
  let mut chooser? : Option PlayerFilter := none
  if let some pre := dropSuffixCI? s " of an opponent's choice" then
    chooser? := some .opponent; s := pre
  else if let some (lhs, rhs) := splitFirstCI? s " of an opponent's choice " then
    chooser? := some .opponent
    s := lhs ++ " " ++ rhs
  else if let some pre := dropSuffixCI? s " of that player's choice" then
    chooser? := some { relation := .anyPlayer, pred := .matchesExpr (.triggerPlayer .damagedPlayer) }; s := pre
  else if let some (lhs, rhs) := splitFirstCI? s " of that player's choice " then
    chooser? := some { relation := .anyPlayer, pred := .matchesExpr (.triggerPlayer .damagedPlayer) }
    s := lhs ++ " " ++ rhs
  else if let some pre := dropSuffixCI? s " of a player's choice" then
    chooser? := some .any; s := pre
  else if let some pre := dropSuffixCI? s " of your choice" then
    s := pre
  let mut atRandom := false
  if let some pre := (dropSuffixCI? s " chosen at random").orElse (fun _ => dropSuffixCI? s " at random") then
    atRandom := true; s := pre
  let mut gc? : Option GroupTargetConstraint := none
  let sl := LowerSlice.of s
  if let some (lhs, rhs) := sl.splitLastLow? " with total mana value " false then
    if let some vStr := dropSuffixCI? rhs " or less" then
      if let some v := parseValueExpr vStr then
        gc? := some (.totalManaValueAtMost v); s := lhs
    else if let some (vStr, tail) := splitFirstCI? rhs " or less " then
      if let some v := parseValueExpr vStr then
        gc? := some (.totalManaValueAtMost v); s := lhs ++ " " ++ tail
  else if let some (lhs, rhs) := sl.splitLastLow? " with total power " false then
    if let some vStr := dropSuffixCI? rhs " or less" then
      if let some v := parseValueExpr vStr then
        gc? := some (.totalPowerAtMost v); s := lhs
    else if let some (vStr, tail) := splitFirstCI? rhs " or less " then
      if let some v := parseValueExpr vStr then
        gc? := some (.totalPowerAtMost v); s := lhs ++ " " ++ tail
  else if let some pre := sl.dropSuffixLow? " from a single graveyard" then
    gc? := some .sameOwner; s := pre ++ " from a graveyard"
  else if let some pre := sl.dropSuffixLow? " controlled by the same opponent" then
    gc? := some .sameController; s := pre ++ " an opponent controls"
  else
    let mut matchedGc := false
    for (sfx, gc) in groupConstraintSuffixes do
      if let some pre := sl.dropSuffixLow? sfx then
        gc? := some gc; s := pre; matchedGc := true; break
    if !matchedGc then
      for (sfx, gc) in groupConstraintSuffixes do
        if let some (a, b) := sl.splitFirstLow? (sfx ++ " ") false then
          gc? := some gc; s := a ++ " " ++ b; matchedGc := true; break

  let mkSlot (domain : TargetDomain) (count : CountRange) (xBound? : Option ValueExpr := none) : TargetSlot :=
    let count :=
      if upgradeToUpTo then
        match count with | .exact n => .upTo n | other => other
      else count
    let count :=
      if gc? == some .distinctCardTypes && count == .upTo 1 then .upTo 8
      else count
    let domain :=
      match forEach? with
      | some pf =>
        if pf == .opponent then domain.substitutePlayerFilter .thatPlayer .opponent
        else domain
      | none => domain
    { domain, count, groupConstraint? := gc?, forEach?, xBound?, atRandom, chooser? }

  let low := lower s
  -- 3. CR 115.4 `"any target"` / `"any other target"` and bare quantified targets.
  if low == "any target" then
    return some (mkSlot (.anyTarget .any) (.exact 1))
  if low == "any other target" then
    return some (mkSlot (.anyTarget (.otherThan .this)) (.exact 1))
  if let some exclStr := dropPrefixCI? s "any target that isn't " then
    if let some np := parseNounPhrase exclStr then
      return some (mkSlot (.anyTarget (.filtered (.not np.filter.pred) .any)) (.exact 1))

  let (qCount, afterQuant, hasExplicitQuant, qXBound?) := stripTargetQuantPrefix s
  let aqLow := lower afterQuant
  if hasExplicitQuant then
    if aqLow == "target" || aqLow == "targets" then
      return some (mkSlot (.anyTarget .any) qCount qXBound?)
    if aqLow == "other target" || aqLow == "other targets" then
      return some (mkSlot (.anyTarget (.otherThan .this)) qCount qXBound?)

  -- 4. Special non-single-object domains after `"target "` / `"another target "` / `"other target "`.
  if let some afterAnother := dropPrefixCI? afterQuant "another target " then
    if lower afterAnother == "permanent or opponent" then
      return some (mkSlot (.anyOf #[.object .battlefield (.otherThan .this), .player .opponent]) qCount qXBound?)
    if lower afterAnother == "battle or opponent" then
      return some (mkSlot (.anyOf #[.object .battlefield (.all #[.otherThan .this, .hasType .battle]), .player .opponent]) qCount qXBound?)
    if let some (.player pf) := parseTargetPlayerDomain? afterAnother then
      if pf.relation == .anyPlayer && pf.pred == .any then
        return some (mkSlot (.player { relation := .anyPlayer, pred := .not (.matchesExpr .you) }) qCount qXBound?)
  if let some afterOther := dropPrefixCI? afterQuant "other target " then
    if lower afterOther == "creature or spell" || lower afterOther == "creatures or spells" then
      return some (mkSlot (.anyOf #[.object .battlefield (.all #[.otherThan .this, .hasType .creature]), .object .stack .isSpell]) qCount qXBound?)
    if lower afterOther == "creatures from the battlefield and/or creature cards from graveyards" ||
        lower afterOther == "creatures on the battlefield and/or creature cards in graveyards" ||
        lower afterOther == "creature from the battlefield or creature card from a graveyard" ||
        lower afterOther == "creatures or creature cards in graveyards" ||
        lower afterOther == "creatures or creature cards in a graveyard" then
      return some (mkSlot (.anyOf #[
        .object .battlefield (.all #[.otherThan .this, .hasType .creature]),
        .object .anyGraveyard (.all #[.hasType .creature, .isKind .card])
      ]) qCount qXBound?)
    if let some (.player pf) := parseTargetPlayerDomain? afterOther then
      if pf.relation == .anyPlayer && pf.pred == .any then
        return some (mkSlot (.player { relation := .anyPlayer, pred := .not (.matchesExpr .you) }) qCount qXBound?)
  if let some afterTarget := dropPrefixCI? afterQuant "target " then
    let atLow := lower afterTarget
    if let some pd := parseTargetPlayerDomain? afterTarget then
      return some (mkSlot pd qCount qXBound?)
    if let some sd := parseStackAbilityDomain? afterTarget then
      return some (mkSlot sd qCount qXBound?)
    if atLow == "activated ability, triggered ability, or noncreature spell" ||
        atLow == "activated or triggered ability or noncreature spell" ||
        atLow == "noncreature spell, activated ability, or triggered ability" ||
        atLow == "noncreature spell or activated or triggered ability" then
      return some (mkSlot (.anyOf #[
        .stackAbility .any .anyObject .activatedOrTriggered false,
        .object .stack (.all #[.not (.hasType .creature), .isSpell])
      ]) qCount qXBound?)
    if atLow == "instant or sorcery card from your graveyard or exiled card with flashback you own" ||
        atLow == "instant or sorcery card in your graveyard or exiled card with flashback you own" then
      return some (mkSlot (.anyOf #[
        .object .yourGraveyard (.all #[.any #[.hasType .instant, .hasType .sorcery], .isKind .card]),
        .object .exile (.all (rankObjectPreds #[.isKind .card, .hasKeyword (.param .flashback), .ownedBy .you]))
      ]) qCount qXBound?)
    if atLow == "artifact, enchantment, emblem, or gameplay tracker" ||
        atLow == "artifact, enchantment, or emblem or tracker" ||
        atLow == "artifact or enchantment, or emblem or tracker" ||
        atLow == "artifact or enchantment or emblem or tracker" then
      return some (mkSlot (.anyOf #[.object .battlefield (.any #[.hasType .artifact, .hasType .enchantment]), .emblemOrTracker]) qCount qXBound?)
    if atLow == "creature it's blocking" || atLow == "creature this creature is blocking" ||
        atLow == "creature this permanent is blocking" || atLow == "creature blocked by this permanent" ||
        atLow == "creature blocked by this creature" then
      return some (mkSlot (.object .battlefield (.all #[.hasType .creature, .combatRole (.blockedByObject .this)])) qCount qXBound?)
    if atLow == "spell, activated ability, or triggered ability" ||
        atLow == "spell or activated or triggered ability" ||
        atLow == "spell or ability" ||
        atLow == "spells or abilities" ||
        atLow == "spells and/or abilities" ||
        atLow == "spells or activated or triggered abilities" then
      return some (mkSlot (.anyOf #[.object .stack .isSpell, .stackAbility .any .anyObject]) qCount qXBound?)
    if atLow == "instant spell, sorcery spell, activated ability, or triggered ability" ||
        atLow == "instant or sorcery spell or activated or triggered ability" then
      return some (mkSlot (.anyOf #[.object .stack (.all #[.isSpell, .any #[.hasType .instant, .hasType .sorcery]]), .stackAbility .any .anyObject .activatedOrTriggered false]) qCount qXBound?)
    if atLow == "instant spell, sorcery spell, or triggered ability" ||
        atLow == "instant or sorcery spell or triggered ability" then
      return some (mkSlot (.anyOf #[.object .stack (.all #[.isSpell, .any #[.hasType .instant, .hasType .sorcery]]), .stackAbility .any .anyObject .triggered false]) qCount qXBound?)
    if atLow == "spell or ability with a single target" then
      return some (mkSlot (.anyOf #[.object .stack (.isKind .singleTargetSpell), .stackAbility .any .anyObject .activatedOrTriggered true]) qCount qXBound?)
    if let some tgtStr := (dropPrefixCI? afterTarget "spell or ability that targets ").orElse
        (fun _ => dropPrefixCI? afterTarget "spells or abilities that target ") then
      let tgt? : Option ObjectOrPlayerExpr :=
        match splitFirstCI? tgtStr " or " with
        | some (lhsT, rhsT) =>
          match parsePlayerExpr? lhsT, parseObjectExpr? rhsT with
          | some p, some o => some (.either o p)
          | _, _ =>
            match parseObjectExpr? lhsT, parsePlayerExpr? rhsT with
            | some o, some p => some (.either o p)
            | _, _ => none
        | none =>
          match parsePlayerExpr? tgtStr with
          | some p => some (.player p)
          | none => (parseObjectExpr? tgtStr).map .object
      if let some tgt := tgt? then
        return some (mkSlot (.anyOf #[.object .stack (.all #[.isSpell, .targets tgt]), .stackAbility .any .anyObject .activatedOrTriggered false (some tgt)]) qCount qXBound?)
    if atLow == "spell or creature" || atLow == "spells or creatures" then
      return some (mkSlot TargetDomain.spellOrCreature qCount qXBound?)
    if atLow == "spell or permanent" || atLow == "spells or permanents" then
      return some (mkSlot (.anyOf #[.object .stack .isSpell, .object .battlefield .anyObject]) qCount qXBound?)
    if atLow == "permanent or suspended card" || atLow == "permanents or suspended cards" ||
        atLow == "permanent or suspended card in exile" then
      return some (mkSlot (.anyOf #[.object .battlefield .anyObject, .object .exile (.all #[.isKind .suspended, .isKind .card])]) qCount qXBound?)
    if atLow == "spell or nonland permanent" || atLow == "spells or nonland permanents" then
      return some (mkSlot (.anyOf #[.object .stack .isSpell, .object .battlefield (.not (.hasType .land))]) qCount qXBound?)
    if atLow == "spell or nonland permanent an opponent controls" ||
        atLow == "spells or nonland permanents an opponent controls" ||
        atLow == "spell an opponent controls or nonland permanent an opponent controls" then
      return some (mkSlot (.anyOf #[
        .object .stack (.all #[.isSpell, .controlledBy .opponent]),
        .object .battlefield (.all #[.not (.hasType .land), .controlledBy .opponent])
      ]) qCount qXBound?)
    if atLow == "creature or spell" || atLow == "creatures or spells" then
      return some (mkSlot (.anyOf #[.object .battlefield (.hasType .creature), .object .stack .isSpell]) qCount qXBound?)
    if atLow == "permanent or player" || atLow == "permanents or players" then
      return some (mkSlot TargetDomain.permanentOrPlayer qCount qXBound?)
    if atLow == "creature token, player, or planeswalker" ||
        atLow == "creature token, planeswalker, or player" ||
        atLow == "creature token or player or planeswalker" then
      return some (mkSlot (.anyOf #[
        .object .battlefield (.all #[.hasType .creature, .isToken true]),
        .player .any,
        .object .battlefield (.hasType .planeswalker)
      ]) qCount qXBound?)
    if atLow == "planeswalker that player controls or battle that player protects" ||
        atLow == "planeswalker that opponent controls or battle that opponent protects" then
      return some (mkSlot (.anyOf #[
        .object .battlefield (.all #[.hasType .planeswalker, .controlledBy .thatPlayer]),
        .object .battlefield (.all #[.hasType .battle, .protectedBy .thatPlayer])
      ]) qCount qXBound?)
    if atLow == "opponent, creature an opponent controls, or planeswalker an opponent controls" then
      return some (mkSlot (.anyOf #[
        .player .opponent,
        .object .battlefield (.all #[.any #[.hasType .creature, .hasType .planeswalker], .controlledBy .opponent])
      ]) qCount qXBound?)
    if atLow == "creature or creature card in a graveyard" ||
        atLow == "creature or creature card from a graveyard" ||
        atLow == "creature on the battlefield or creature card in a graveyard" then
      return some (mkSlot TargetDomain.creatureOrGyCreatureCard qCount qXBound?)
    if atLow == "spell, nonland permanent, or card in a graveyard" ||
        atLow == "spell, nonland permanent, or card from a graveyard" then
      return some (mkSlot (.anyOf #[
        .object .stack .isSpell,
        .object .battlefield (.not (.hasType .land)),
        .object .anyGraveyard (.isKind .card)
      ]) qCount qXBound?)
    if let some (lhs, rhs) := splitFirstCI? afterTarget " or " then
      if let some sd := parseStackAbilityDomain? lhs then
        if let some np := parseNounPhrase rhs then
          let pred := normalizeTargetObjectPred np.filter.zones np.filter.pred
          return some (mkSlot (.anyOf #[sd, .object np.filter.zones pred]) qCount qXBound?)
    if let some (lhs, rhs) := splitLastCI? afterTarget " or " then
      if let some pd := parseTargetPlayerDomain? rhs then
        if let some np := parseNounPhrase lhs then
          let pred := normalizeTargetObjectPred np.filter.zones np.filter.pred
          return some (mkSlot (.anyOf #[.object np.filter.zones pred, pd]) qCount qXBound?)
      if let some pd := parseTargetPlayerDomain? lhs then
        if let some np := parseNounPhrase rhs then
          let pred := normalizeTargetObjectPred np.filter.zones np.filter.pred
          return some (mkSlot (.anyOf #[pd, .object np.filter.zones pred]) qCount qXBound?)
      let hasZoneWord (s : String) : Bool :=
        let sl := lower s
        sl.contains "graveyard" || sl.contains "exile" || sl.contains "exiled" || sl.contains "from your hand" || sl.contains "in your hand"
      if hasZoneWord lhs && hasZoneWord rhs then
        match parseNounPhrase lhs, parseNounPhrase rhs with
        | some np1, some np2 =>
          if np1.filter.zones != np2.filter.zones then
            let p1 := normalizeTargetObjectPred np1.filter.zones np1.filter.pred
            let p2 := normalizeTargetObjectPred np2.filter.zones np2.filter.pred
            return some (mkSlot (.anyOf #[.object np1.filter.zones p1, .object np2.filter.zones p2]) qCount qXBound?)
        | _, _ => pure ()

  -- 4d. Explicit quantifier prefixes (`X target <object>`, `up to X target <object>`, `one, two, or three target <object>`).
  if qCount == .exactX || qCount == .upToX || (hasExplicitQuant && match qCount with | .between _ _ => true | _ => false) then
    if let some np := parseNounPhrase afterQuant then
      if np.isTarget then
        let pred := normalizeTargetObjectPred np.filter.zones np.filter.pred
        return some (mkSlot (.object np.filter.zones pred) qCount qXBound?)

  -- 5. General object target via `parseNounPhrase`.
  let some np := parseNounPhrase s | return none
  if !np.isTarget then return none
  let count : CountRange ←
    match np.quantifier with
    | .singular => .exact 1
    | .exact n => .exact n
    | .upTo n => .upTo n
    | .between lo hi => .between lo hi
    | .anyNumber => .anyNumber
    | .each | .plural => return none
  let pred := normalizeTargetObjectPred np.filter.zones np.filter.pred
  return some (mkSlot (.object np.filter.zones pred) count)

/-- Parse a single-slot or multi-slot Oracle target specification (CR 115.1 / 115.3). -/
partial def parseTargetSpec (raw : String) : Option TargetSpec := Id.run do
  let sl := LowerSlice.ofClean raw
  let s := sl.orig
  if s.isEmpty then return none

  if let some (lhs, rhs) := sl.splitFirstLow? " and a second " false then
    match parseTargetSlot lhs, parseTargetSlot rhs with
    | some s0, some s1 =>
      return some (TargetSpec.ofSlots #[s0, s1] #[{ slots := #[0, 1], relation := .distinct }])
    | _, _ => pure ()

  if let some (lhs, rhs) := sl.splitFirstLow? ", and " false then
    if (lower rhs).contains "target" then
      match parseTargetSpec lhs, parseTargetSpec rhs with
      | some tsL, some tsR =>
        return some (TargetSpec.append tsL tsR)
      | _, _ => pure ()

  if let some (lhs, rhs) := sl.splitFirstLow? ", target " false then
    match parseTargetSlot lhs, parseTargetSpec ("target " ++ rhs) with
    | some s0, some tsRest =>
      return some (TargetSpec.append (TargetSpec.single s0) tsRest)
    | _, _ => pure ()

  if let some (lhs, rhs) := sl.splitFirstLow? " and " false then
    if (lower rhs).contains "target" then
      match parseTargetSlot lhs, parseTargetSpec rhs with
      | some s0, some tsRest =>
        return some (TargetSpec.append (TargetSpec.single s0) tsRest)
      | _, _ => pure ()

  if let some slot := parseTargetSlot s then
    return some (TargetSpec.single slot)

  if let some (lhs, rhs) := sl.splitFirstLow? ", and " false then
    if (lower rhs).contains "target" then
      match parseTargetSpec lhs, parseTargetSpec rhs with
      | some tsL, some tsR =>
        return some (TargetSpec.append tsL tsR)
      | _, _ => pure ()

  if let some (lhs, rhs) := sl.splitFirstLow? ", target " false then
    match parseTargetSlot lhs, parseTargetSpec ("target " ++ rhs) with
    | some s0, some tsRest =>
      return some (TargetSpec.append (TargetSpec.single s0) tsRest)
    | _, _ => pure ()

  if let some (lhs, rhs) := sl.splitFirstLow? " and " false then
    let rhsBody? := (dropPrefixCI? rhs "an ").orElse (fun _ => dropPrefixCI? rhs "a ")
    if let some rhsBody := rhsBody? then
      match parseTargetSlot lhs, parseTargetSlot s!"target {rhsBody}" with
      | some s0, some s1 => return some (TargetSpec.ofSlots #[s0, s1])
      | _, _ => pure ()

  return none

end Mtg.Engine.Parser
