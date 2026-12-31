import Mtg.Engine.Card.Parser.StaticTables
import Mtg.Engine.Card.Parser.CostGrammar

/-!
# Stage-4c-ii Board, Replacement & Card-Level Static Rules (`StaticBoardReplRules`)

Compositional parser for player/combat/game/trigger static rules,
ETB/as-enters/replacement effects, and card-level continuous abilities,
importing `StaticTables` + `CostGrammar` (without directly importing
`TargetGrammar`, and off `KeywordGrammar`) and compiling in parallel with
`StaticPlayCostRules`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

private def parseFlexCounterCount? (rawC : String) : Option (ValueExpr × Option CounterKind) :=
  (match parseCounterPhrase? rawC with
  | some (.count v, k?) => some (v, k?)
  | _ => none).orElse fun _ => Id.run do
    let cNoWord := (dropSuffixCI? rawC " counters").orElse (fun _ => dropSuffixCI? rawC " counter") |>.getD ""
    if cNoWord.isEmpty then return none
    let cws := splitWordsRaw cNoWord
    if cws.size < 2 then return none
    for kLen in #[1, 2] do
      if cws.size > kLen then
        let kWords := (cws.extract (cws.size - kLen) cws.size).toList.map lower
        if let some (k, consumed) := CounterKind.ofPrefix kWords then
          if consumed == kLen then
            let cntStr := String.intercalate " " (cws.extract 0 (cws.size - kLen)).toList
            if let some v := parseValueExpr cntStr then
              return some (v, some k)
    return none

@[noinline] private def parseBoardPlayerCombatRuleStaticA? (sl : LowerSlice) :
    Option (Array StaticAbility) := Id.run do
  -- 5a. Player / Combat / Game rules (part 1)
  if let some restForEach := sl.dropPrefixLow? "for each " then
    if let some (symPart, afterCost) := splitFirstCI? restForEach " in a cost, " then
      if let some (whoPart, lifeTail) := splitFirstCI? afterCost " may pay " then
        if let some amtStr := dropSuffixCI? lifeTail " life rather than pay that mana" then
          let symTrim := symPart.trimAscii.copy
          let col? : Option Color :=
            match lower symTrim with
            | "{w}" => some .white
            | "{u}" => some .blue
            | "{b}" => some .black
            | "{r}" => some .red
            | "{g}" => some .green
            | _ => none
          let who? : Option PlayerFilter :=
            if lower whoPart == "you" then some .you else parsePlayerFilter? whoPart
          match col?, who?, parseNatWord? amtStr with
          | some col, some who, some amt =>
            return some #[.ruleModifying none (.player (.mayPayLifeForColoredMana who col amt))]
          | _, _, _ => pure ()
  if let some (whoStr, sorcTail) := sl.splitFirstLow? " can cast spells only any time " false then
    let stLow := lower sorcTail
    if stLow == "they could cast a sorcery" || stLow == "you could cast a sorcery" then
      let who? : Option PlayerFilter :=
        match lower whoStr with
        | "each opponent" | "your opponents" => some .opponent
        | "each player" | "players" => some .any
        | "you" => some .you
        | _ => parsePlayerFilter? whoStr
      if let some who := who? then
        return some #[.ruleModifying none (.player (.castSpellsOnlyAsSorcery who))]
  if let some preFlash := sl.dropSuffixLow? " that aren't on the battlefield have flash" then
    let (whatPart?, who?) : Option String × Option PlayerFilter :=
      match dropSuffixCI? preFlash " you own" with
      | some w => (some w, some .you)
      | none =>
        match splitLastCI? preFlash " " with
        | some (w0, ownsW) =>
          if lower ownsW == "owns" then
            match splitLastCI? w0 " " with
            | some (what, pStr) => (some what, parsePlayerFilter? pStr)
            | none => (none, none)
          else (none, none)
        | none => (none, none)
    if let (some whatPart, some who) := (whatPart?, who?) then
      let wLow := lower (cleanClause whatPart)
      let cardPred? : Option ObjectPred :=
        if wLow == "cards" then some .anyObject
        else if wLow == "creature cards" then some (.hasType .creature)
        else (parseNounPhrase whatPart).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      if let some cp := cardPred? then
        return some #[.ruleModifying none (.play (.cardsNotOnBattlefieldHaveFlash who cp))]
  if sl.low == "players have no maximum hand size" then
    return some #[.ruleModifying none (.player (.maxHandSize .any none))]
  if sl.low == "you draw cards from the bottom of your library rather than the top" then
    return some #[.ruleModifying none (.player (.drawFromBottom .you))]
  if sl.low == "while voting, you may vote an additional time" then
    return some #[.ruleModifying none (.player (.extraVote .you 1 true))]
  if sl.low == "while voting, you vote an additional time" then
    return some #[.ruleModifying none (.player (.extraVote .you 1 false))]
  if let some restTrig := sl.dropPrefixLow? "triggered abilities you control can't cause you to sacrifice or exile " then
    if let some np := parseNounPhrase restTrig then
      return some #[.ruleModifying none (.player (.cantSacrificeOrExileFromOwnTriggers .you np.filter.pred))]
  if sl.startsWithLow "counters remain on " && sl.endsWithLow " as it moves to any zone other than a player's hand or library" then
    return some #[.ruleModifying none (.game (.countersRemainAcrossZones .self))]
  if sl.low == "you have no maximum hand size and don't lose the game for having 0 or less life" then
    return some #[
      .ruleModifying none (.player (.maxHandSize .you none)),
      .ruleModifying none (.player (.dontLoseForZeroLife .you))
    ]
  if let some (subjStr, _) := sl.splitFirstLow? " can be the targets of spells and abilities as though they didn't have hexproof" false then
    if let some np := parseNounPhrase subjStr then
      return some #[.ruleModifying none (.game (.ignoreHexproofAndWard np.filter))]
  if sl.low == "you control your opponents while they're searching their libraries" ||
      sl.low == "you control your opponents while they are searching their libraries" then
    return some #[.ruleModifying none (.player (.controlWhileSearching .opponent))]
  if sl.low == "skip your draw step" then
    return some #[.ruleModifying none (.player (.skipStep .you .draw))]
  if let some manaRest := sl.dropPrefixLow? "you don't lose unspent " then
    if let some colTail := dropSuffixCI? manaRest " as steps and phases end" then
      if lower colTail == "mana" then
        return some #[.ruleModifying none (.player (.dontLoseUnspentMana .you none))]
      if let some colStr := dropSuffixCI? colTail " mana" then
        if let some col := parseColorWord? colStr then
          return some #[.ruleModifying none (.player (.dontLoseUnspentMana .you (some col)))]
  if let some restSkip := sl.dropPrefixLow? "skip your " then
    if let some (.step st) := parseStepOrPhase? restSkip then
      return some #[.ruleModifying none (.player (.skipStep .you st))]
  if let some (whoStr, restSkip) := sl.splitFirstLow? " skips their " false then
    if let some (.step st) := parseStepOrPhase? restSkip then
      let who? : Option PlayerFilter :=
        match lower whoStr with
        | "each player" | "players" => some .any
        | "each opponent" | "your opponents" => some .opponent
        | "you" => some .you
        | _ => parsePlayerFilter? whoStr
      if let some who := who? then
        return some #[.ruleModifying none (.player (.skipStep who st))]
  if let some (whoStr, restSkip) := sl.splitFirstLow? " skip their " false then
    let stepStr :=
      if restSkip.endsWith "s" then (restSkip.dropEnd 1).copy else restSkip
    if let some (.step st) := parseStepOrPhase? stepStr then
      let who? : Option PlayerFilter :=
        match lower whoStr with
        | "each player" | "players" => some .any
        | "each opponent" | "your opponents" => some .opponent
        | "you" => some .you
        | _ => parsePlayerFilter? whoStr
      if let some who := who? then
        return some #[.ruleModifying none (.player (.skipStep who st))]
  if let some (whoStr, maxDrawRest) := sl.splitFirstLow? " can't draw more than " false then
    if let some cardPart := dropSuffixCI? maxDrawRest " each turn" then
      let ws := splitWordsRaw cardPart
      if hws : ws.size >= 2 then
        if let some n := parseNatWord? (ws[0]'(by omega)) then
          let who? : Option PlayerFilter :=
            match lower whoStr with
            | "each player" | "players" => some .any
            | "each opponent" | "your opponents" => some .opponent
            | "you" => some .you
            | _ => parsePlayerFilter? whoStr
          if let some who := who? then
            return some #[.ruleModifying none (.player (.maxDrawsPerTurn who n))]
  if let some (whoStr, atkMustRest) := sl.splitFirstLow? " must attack " false then
    if let some tgtPart := dropSuffixCI? atkMustRest " with at least one creature each combat if able" then
      let who? : Option PlayerFilter :=
        match lower whoStr with
        | "each opponent" | "your opponents" => some .opponent
        | "each player" | "players" => some .any
        | "you" => some .you
        | _ => parsePlayerFilter? whoStr
      let (tgtStr, incPw) : String × Bool :=
        match (dropSuffixCI? tgtPart " or a planeswalker you control").orElse
            (fun _ => (dropSuffixCI? tgtPart " or a planeswalker they control").orElse
              (fun _ => dropSuffixCI? tgtPart " or planeswalkers you control")) with
        | some pre => (pre, true)
        | none => (tgtPart, false)
      let tgt? : Option PlayerFilter :=
        if lower (cleanClause tgtStr) == "you" then some .you
        else parsePlayerFilter? tgtStr
      if let (some who, some tgt) := (who?, tgt?) then
        return some #[.ruleModifying none (.combat (.mustAttackWithAtLeastOne who tgt incPw))]
  if let some (whoStr, parRest) := sl.splitFirstLow? " can't attack with " false then
    if let some parCore := dropSuffixCI? parRest " number of creatures" then
      let who? : Option PlayerFilter :=
        match lower whoStr with
        | "you" => some .you
        | "each player" | "players" => some .any
        | "each opponent" | "your opponents" => some .opponent
        | _ => parsePlayerFilter? whoStr
      let par? : Option ParityRef :=
        match lower (cleanClause parCore) with
        | "an odd" | "odd" => some .odd
        | "an even" | "even" => some .even
        | _ => none
      if let (some who, some par) := (who?, par?) then
        return some #[.ruleModifying none (.combat (.cantAttackWithParity who par))]
  if let some preCantEnter := sl.dropSuffixLow? " can't enter the battlefield" then
    if let some (cardPart, zonesPart) := splitFirstCI? preCantEnter " in " then
      let zParts := ((zonesPart.replace " and " " or ").splitOn " or ").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
      let zs := zParts.filterMap parseZoneKind?
      if !zs.isEmpty && zs.length == zParts.length then
        let cLow := lower (cleanClause cardPart)
        let pred? : Option ObjectPred :=
          if cLow == "creature cards" then some (.hasType .creature)
          else (parseNounPhrase cardPart).map fun np =>
            match np.filter.pred with
            | .isKind .card => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
            | other => other
        if let some pred := pred? then
          return some #[.ruleModifying none (.game (.cantEnterFromZones pred zs.toArray))]
  if let some (whoStr, maxRest) := sl.splitFirstLow? " can't cast more than " false then
    if let some spellPart := dropSuffixCI? maxRest " each turn" then
      let ws := splitWordsRaw spellPart
      if hws : ws.size >= 2 then
        if let some n := parseNatWord? (ws[0]'(by omega)) then
          let spTail := String.intercalate " " (ws.extract 1 ws.size).toList
          let spCore := (dropSuffixCI? spTail " spells").orElse (fun _ => dropSuffixCI? spTail " spell") |>.getD spTail
          let who? : Option PlayerFilter :=
            match lower whoStr with
            | "each player" | "players" => some .any
            | "each opponent" | "your opponents" => some .opponent
            | "you" => some .you
            | _ => parsePlayerFilter? whoStr
          let pred : ObjectPred :=
            let sl0 := lower spCore
            if sl0.isEmpty || sl0 == "spell" || sl0 == "spells" then .anyObject
            else if sl0 == "noncreature" then .not (.hasType .creature)
            else match parseNounPhrase ("a " ++ spCore) with
              | some np => match np.filter.pred with
                | .isKind .spell => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                | other => other
              | none => .anyObject
          if let some who := who? then
            return some #[.ruleModifying none (.player (.maxSpellsPerTurn who n pred))]
  if let some rest := sl.dropPrefixLow? "spells and abilities your opponents control can't cause you to sacrifice " then
    let rLow := lower (cleanClause rest)
    let pred? : Option ObjectPred :=
      if rLow == "permanents" || rLow == "a permanent" then some .anyObject
      else (parseNounPhrase rest).map (·.filter.pred)
    if let some pred := pred? then
      return some #[.ruleModifying none (.player (.cantSacrifice .you pred true))]
  if let some rest := sl.dropPrefixLow? "you can't sacrifice " then
    if let some np := parseNounPhrase rest then
      return some #[.ruleModifying none (.player (.cantSacrifice .you np.filter.pred))]
  if let some rest := sl.dropPrefixLow? "players can't sacrifice " then
    if let some np := parseNounPhrase rest then
      return some #[.ruleModifying none (.player (.cantSacrifice .any np.filter.pred))]
  if let some subjStr := sl.dropSuffixLow? " can't be sacrificed" then
    if isSelfObjectPhrase subjStr then
      return some #[.ruleModifying none (.player (.cantSacrifice .any (.sameAs .this)))]
    else if let some np := parseNounPhrase subjStr then
      return some #[.ruleModifying none (.player (.cantSacrifice .any np.filter.pred))]
  if let some (subjStr, maxRest) := sl.splitFirstLow? " can't be blocked by more than " false then
    let nWord := (splitWordsRaw maxRest).getD 0 ""
    if let some n := parseNatWord? nWord then
      if isSelfObjectPhrase subjStr then
        return some #[.ruleModifying none (.combat (.maxBlockers .self n))]
      else if let some np := parseNounPhrase subjStr then
        return some #[.ruleModifying none (.combat (.maxBlockers (.matching np.filter) n))]
  if let some rest := sl.dropPrefixLow? "untap all " then
    if let some scopeStr := dropSuffixCI? rest " during each other player's untap step" then
      if let some np := parseNounPhrase scopeStr then
        return some #[.ruleModifying none (.game (.untapDuringOthersUntapStep np.filter))]
  if let some rest := sl.dropPrefixLow? "untap " then
    if let some subjStr := dropSuffixCI? rest " during each other player's untap step" then
      if isSelfObjectPhrase subjStr then
        return some #[.ruleModifying none (.game (.untapDuringOthersUntapStep StaticAbility.scopeSelf))]
      else if let some np := parseNounPhrase subjStr then
        return some #[.ruleModifying none (.game (.untapDuringOthersUntapStep np.filter))]
  return none

@[noinline] private def parseBoardPlayerCombatRuleStaticB? (sl : LowerSlice) :
    Option (Array StaticAbility) := Id.run do
  -- 5a. Player / Combat / Game rules (part 2)
  if let some (subjStr, bonusRest) := sl.splitFirstLow? " saddles mounts and crews vehicles as though its power were " false then
    if let some nStr := dropSuffixCI? bonusRest " greater" then
      if let some n := parseNatWord? nStr then
        if isSelfObjectPhrase subjStr then
          return some #[.ruleModifying none (.game (.saddleCrewPowerBonus .self n false))]
        else if let some np := parseNounPhrase subjStr then
          return some #[.ruleModifying none (.game (.saddleCrewPowerBonus (.matching np.filter) n false))]
  if let some (subjStr, bonusRest) := sl.splitFirstLow? " crews vehicles as though its power were " false then
    if let some nStr := dropSuffixCI? bonusRest " greater" then
      if let some n := parseNatWord? nStr then
        if isSelfObjectPhrase subjStr then
          return some #[.ruleModifying none (.game (.saddleCrewPowerBonus .self n true))]
        else if let some np := parseNounPhrase subjStr then
          return some #[.ruleModifying none (.game (.saddleCrewPowerBonus (.matching np.filter) n true))]
  if let some subjStr := sl.dropSuffixLow? " saddles mounts and crews vehicles using its toughness rather than its power" then
    if isSelfObjectPhrase subjStr then
      return some #[.ruleModifying none (.game (.saddleCrewByToughness .self false))]
    else if let some np := parseNounPhrase subjStr then
      return some #[.ruleModifying none (.game (.saddleCrewByToughness (.matching np.filter) false))]
  if let some subjStr := sl.dropSuffixLow? " crews vehicles using its toughness rather than its power" then
    if isSelfObjectPhrase subjStr then
      return some #[.ruleModifying none (.game (.saddleCrewByToughness .self true))]
    else if let some np := parseNounPhrase subjStr then
      return some #[.ruleModifying none (.game (.saddleCrewByToughness (.matching np.filter) true))]
  if let some (subjStr, multRest) := sl.splitFirstLow? " stations spacecraft and crews vehicles as though its power were " false then
    let factor? : Option Nat :=
      match lower multRest with
      | "doubled" => some 2
      | "tripled" => some 3
      | s => (dropPrefixCI? s "multiplied by ").bind parseNatWord?
    if let some factor := factor? then
      if isSelfObjectPhrase subjStr then
        return some #[.ruleModifying none (.game (.crewStationPowerMultiplier .self factor))]
      else if let some np := parseNounPhrase subjStr then
        return some #[.ruleModifying none (.game (.crewStationPowerMultiplier (.matching np.filter) factor))]
  if let some rest := sl.dropPrefixLow? "damage isn't removed from " then
    if let some subjStr := dropSuffixCI? rest " during cleanup steps" then
      let subj? : Option StaticSubject :=
        if isSelfObjectPhrase subjStr then some .self
        else (parseNounPhrase subjStr).map fun np => .matching np.filter
      if let some subj := subj? then
        return some #[.ruleModifying none (.game (.damageNotRemovedDuringCleanup subj))]
  if let some rest := sl.dropPrefixLow? "you may choose not to untap " then
    if let some subjStr := dropSuffixCI? rest " during your untap step" then
      if isSelfObjectPhrase subjStr then
        return some #[.ruleModifying none (.game (.mayChooseNotToUntap .self))]
      else if let some np := parseNounPhrase subjStr then
        return some #[.ruleModifying none (.game (.mayChooseNotToUntap (.matching np.filter)))]
  if let some subjStr := sl.dropSuffixLow? " can't be beamed up" then
    if isSelfObjectPhrase subjStr then
      return some #[.ruleModifying none (.game (.cantBeBeamedUp .self))]
    else if lower subjStr == "enchanted permanent" || lower subjStr == "enchanted creature" then
      return some #[.ruleModifying none (.game (.cantBeBeamedUp (.matching ObjectFilter.enchantedPermanent)))]
    else if let some np := parseNounPhrase subjStr then
      return some #[.ruleModifying none (.game (.cantBeBeamedUp (.matching np.filter)))]
  if let some rest := (sl.dropPrefixLow? "if there are exactly two permanents named ").orElse
      (fun _ => (sl.dropPrefixLow? "as long as the number of permanents named ").orElse
        (fun _ => sl.dropPrefixLow? "as long as the number of permanents you control named ")) then
    let isYouCtrl := sl.startsWithLow "as long as the number of permanents you control named "
    if let some (nameStr, tail) := (splitFirstCI? rest " on the battlefield, the \"legend rule\" doesn't apply to them").orElse
        (fun _ => splitFirstCI? rest " is 2, the \"legend rule\" doesn't apply to permanents named ") then
      let nm := cleanClause nameStr
      if !nm.isEmpty then
        let condPred : ObjectPred := if isYouCtrl then .all #[.controlledBy .you, .named (.literal nm)] else .named (.literal nm)
        let cond : Condition := .cmp .eq (.aggregate .count .one (.inZones .battlefield condPred)) (.const 2)
        let _ := tail
        return some #[.ruleModifying (some cond) (.game (.legendRuleDisabled .any (some (.named (.literal nm)))))]
  if let some rest := (sl.dropPrefixLow? "the \"legend rule\" doesn't apply to ").orElse
      (fun _ => sl.dropPrefixLow? "the legend rule doesn't apply to ") then
    let rLow := lower rest
    if rLow == "permanents you control" then
      return some #[.ruleModifying none (.game (.legendRuleDisabled .you none))]
    if let some what := dropSuffixCI? rest " you control" then
      if let some np := parseNounPhrase what then
        return some #[.ruleModifying none (.game (.legendRuleDisabled .you (some np.filter.pred)))]
    if let some nm := dropPrefixCI? rest "permanents named " then
      let nmClean := cleanClause nm
      if !nmClean.isEmpty then
        return some #[.ruleModifying none (.game (.legendRuleDisabled .any (some (.named (.literal nmClean)))))]
  if let some subjStr :=
      (sl.dropSuffixLow? " can't attack, block, or transform, and its activated abilities can't be activated").orElse
      (fun _ => sl.dropSuffixLow? " can't attack, block, or convert, and its activated abilities can't be activated") then
    let subj? : Option StaticSubject :=
      if isSelfObjectPhrase subjStr then some .self
      else if lower subjStr == "enchanted permanent" then some (.matching ObjectFilter.enchantedPermanent)
      else if lower subjStr == "enchanted creature" then some (.matching ObjectFilter.enchantedCreature)
      else if lower subjStr == "equipped creature" then some (.matching ObjectFilter.equippedCreature)
      else if lower subjStr == "fortified land" then some (.matching ObjectFilter.fortifiedLand)
      else (parseNounPhrase subjStr).map fun np => .matching np.filter
    if let some subj := subj? then
      return some #[.ruleModifying none (.all #[
        .combat (.cantAttack subj),
        .combat (.cantBlock subj none),
        .game (.cantTransform subj),
        .game (.cantActivateAbilitiesOf subj false)
      ])]
  if let some subjStr := sl.dropSuffixLow? " can block any number of creatures" then
    let subj? : Option StaticSubject :=
      if isSelfObjectPhrase subjStr then some .self
      else if lower subjStr == "enchanted creature" then some (.matching ObjectFilter.enchantedCreature)
      else if lower subjStr == "equipped creature" then some (.matching ObjectFilter.equippedCreature)
      else (parseNounPhrase subjStr).map fun np => .matching np.filter
    if let some subj := subj? then
      return some #[.ruleModifying none (.combat (.canBlockAnyNumber subj))]
  if let some subjStr :=
      (sl.dropSuffixLow? " can't attack, block, or transform").orElse
      (fun _ => sl.dropSuffixLow? " can't attack, block, or convert") then
    let subj? : Option StaticSubject :=
      if isSelfObjectPhrase subjStr then some .self
      else if lower subjStr == "enchanted permanent" then some (.matching ObjectFilter.enchantedPermanent)
      else if lower subjStr == "enchanted creature" then some (.matching ObjectFilter.enchantedCreature)
      else if lower subjStr == "equipped creature" then some (.matching ObjectFilter.equippedCreature)
      else (parseNounPhrase subjStr).map fun np => .matching np.filter
    if let some subj := subj? then
      return some #[.ruleModifying none (.all #[
        .combat (.cantAttack subj),
        .combat (.cantBlock subj none),
        .game (.cantTransform subj)
      ])]
  if let some subjStr :=
      (sl.dropSuffixLow? " can't transform or convert").orElse fun _ =>
      (sl.dropSuffixLow? " can't convert or transform").orElse fun _ =>
      (sl.dropSuffixLow? " can't transform").orElse fun _ =>
      sl.dropSuffixLow? " can't convert" then
    let subj? : Option StaticSubject :=
      if isSelfObjectPhrase subjStr then some .self
      else if lower subjStr == "enchanted permanent" then some (.matching ObjectFilter.enchantedPermanent)
      else if lower subjStr == "enchanted creature" then some (.matching ObjectFilter.enchantedCreature)
      else if lower subjStr == "equipped creature" then some (.matching ObjectFilter.equippedCreature)
      else if lower subjStr == "fortified land" then some (.matching ObjectFilter.fortifiedLand)
      else (parseNounPhrase subjStr).map fun np => .matching np.filter
    if let some subj := subj? then
      return some #[.ruleModifying none (.game (.cantTransform subj))]
  let (abCore, unlessManaFetters) :=
    match sl.dropSuffixLow? " unless they're mana abilities" with
    | some pre => (LowerSlice.of pre, true)
    | none => (sl, false)
  if let some subjStr := abCore.dropSuffixLow? " can't attack or block, and its activated abilities can't be activated" then
    let subj? : Option StaticSubject :=
      if isSelfObjectPhrase subjStr then some .self
      else if lower subjStr == "enchanted permanent" then some (.matching ObjectFilter.enchantedPermanent)
      else if lower subjStr == "enchanted creature" then some (.matching ObjectFilter.enchantedCreature)
      else if lower subjStr == "equipped creature" then some (.matching ObjectFilter.equippedCreature)
      else (parseNounPhrase subjStr).map fun np => .matching np.filter
    if let some subj := subj? then
      return some #[.ruleModifying none (.all #[
        .combat (.cantAttack subj),
        .combat (.cantBlock subj none),
        .game (.cantActivateAbilitiesOf subj unlessManaFetters)
      ])]
  if let some rest := sl.dropPrefixLow? "activated abilities of " then
    let (core, unlessMana) :=
      match dropSuffixCI? rest " unless they're mana abilities" with
      | some pre => (pre, true)
      | none => (rest, false)
    if let some subjStr := dropSuffixCI? core " can't be activated" then
      let subjLow := lower subjStr
      let subj? : Option StaticSubject :=
        if isSelfObjectPhrase subjStr then some .self
        else if subjLow == "enchanted permanent" then some (.matching ObjectFilter.enchantedPermanent)
        else if subjLow == "enchanted creature" then some (.matching ObjectFilter.enchantedCreature)
        else if subjLow == "equipped creature" then some (.matching ObjectFilter.equippedCreature)
        else if subjLow == "fortified land" then some (.matching ObjectFilter.fortifiedLand)
        else if subjLow == "sources with the chosen name" then
          some (.matching { zones := .allZones, pred := .named .chosenOnSource })
        else (parseNounPhrase subjStr).map fun np =>
          let z := if subjLow.contains "source" then ZoneSetSpec.allZones else np.filter.zones
          .matching { np.filter with zones := z }
      if let some subj := subj? then
        return some #[.ruleModifying none (.game (.cantActivateAbilitiesOf subj unlessMana))]
  if let some rest := sl.dropPrefixLow? "lands on the battlefield and land cards in graveyards can't be the targets of " then
    let rSl := LowerSlice.of rest
    let (abOnly, ctrlPart?) :=
      if let some r := rSl.dropPrefixLow? "abilities " then (true, some r)
      else if let some r := rSl.dropPrefixLow? "spells or abilities " then (false, some r)
      else (false, none)
    if let some ctrlPart := ctrlPart? then
      let cLow := lower (cleanClause ctrlPart)
      let ctrl? : Option PlayerFilter :=
        if cLow == "your opponents control" || cLow == "opponents control" then some .opponent
        else if cLow == "you control" then some .you
        else none
      if let some ctrl := ctrl? then
        let landZones : ZoneSetSpec := { zones := #[.battlefield, .graveyard], owner := .any }
        return some #[.ruleModifying none (.game (.cantBeTargetedBy (.matching { zones := landZones, pred := .hasType .land }) .anyObject ctrl abOnly))]
  if let some rest := sl.dropPrefixLow? "cards in graveyards can't be the targets of " then
    let rSl := LowerSlice.of rest
    let (abOnly, ctrlPart?) :=
      if rSl.low == "spells or abilities" then (false, some "")
      else if rSl.low == "abilities" then (true, some "")
      else if let some r := rSl.dropPrefixLow? "abilities " then (true, some r)
      else if let some r := rSl.dropPrefixLow? "spells or abilities " then (false, some r)
      else (false, none)
    if let some ctrlPart := ctrlPart? then
      let cLow := lower (cleanClause ctrlPart)
      let ctrl? : Option PlayerFilter :=
        if cLow.isEmpty then some .any
        else if cLow == "your opponents control" || cLow == "opponents control" then some .opponent
        else if cLow == "you control" then some .you
        else none
      if let some ctrl := ctrl? then
        let gyZones : ZoneSetSpec := { zones := #[.graveyard], owner := .any }
        return some #[.ruleModifying none (.game (.cantBeTargetedBy (.matching { zones := gyZones, pred := .anyObject }) .anyObject ctrl abOnly))]
  if let some whoRaw := (sl.dropPrefixLow? "all damage is dealt to ").bind (fun r => dropSuffixCI? r " as though its source had infect") then
    if let some who := parsePlayerFilter? whoRaw then
      return some #[.ruleModifying none (.player (.damageDealtAsInfect who))]
  if let some (subjStr, rest) := sl.splitFirstLow? " can't be the target of " false then
    let rSl := LowerSlice.of rest
    let subj? : Option StaticSubject :=
      if isSelfObjectPhrase subjStr then some .self
      else (parseNounPhrase subjStr).map fun np => .matching np.filter
    if let some subj := subj? then
      if let some restNon := rSl.dropPrefixLow? "non" then
        if let some (colWord, afterCol) := splitFirstCI? restNon " spells " then
          if let some c := parseColorWord? colWord then
            let aLow := lower (cleanClause afterCol)
            if aLow == s!"your opponents control or abilities from non{c.englishName} sources your opponents control" ||
                aLow == s!"opponents control or abilities from non{c.englishName} sources opponents control" then
              return some #[.ruleModifying none (.game (.cantBeTargetedBy subj (.not (.hasColor (.literal c))) .opponent false))]
            else if aLow == s!"you control or abilities from non{c.englishName} sources you control" then
              return some #[.ruleModifying none (.game (.cantBeTargetedBy subj (.not (.hasColor (.literal c))) .you false))]
            else if aLow == s!"or abilities from non{c.englishName} sources" then
              return some #[.ruleModifying none (.game (.cantBeTargetedBy subj (.not (.hasColor (.literal c))) .any false))]
    let (abOnly, fromPart?) :=
      if let some r := rSl.dropPrefixLow? "abilities from " then (true, some r)
      else if let some r := rSl.dropPrefixLow? "spells or abilities from " then (false, some r)
      else (false, none)
    if let some fromPart := fromPart? then
      let fSl := LowerSlice.of fromPart
      let (srcPart, ctrl) : String × PlayerFilter :=
        if let some pre := fSl.dropSuffixLow? " your opponents control" then (pre, .opponent)
        else if let some pre := fSl.dropSuffixLow? " opponents control" then (pre, .opponent)
        else if let some pre := fSl.dropSuffixLow? " you control" then (pre, .you)
        else (fromPart, .any)
      let srcClean := (dropSuffixCI? srcPart " sources").getD ((dropSuffixCI? srcPart " source").getD srcPart)
      let srcPred? : Option ObjectPred :=
        if let some ct := CardType.ofOracle? srcClean then some (.hasType ct)
        else if let some c := parseColorWord? srcClean then some (.hasColor (.literal c))
        else (parseNounPhrase srcClean).map (·.filter.pred)
      if let (some subj, some sp) := (subj?, srcPred?) then
        return some #[.ruleModifying none (.game (.cantBeTargetedBy subj sp ctrl abOnly))]
    -- Bare `"abilities your opponents control"` / `"spells or abilities your opponents control"` (`Shanna, Sisay's Legacy`)
    let (bareAbOnly, bareTail?) : Bool × Option String :=
      if rSl.low == "abilities" then (true, some "")
      else if let some r := rSl.dropPrefixLow? "abilities " then (true, some r)
      else if rSl.low == "spells or abilities" then (false, some "")
      else if let some r := rSl.dropPrefixLow? "spells or abilities " then (false, some r)
      else (false, none)
    if let (some subj, some bareTail) := (subj?, bareTail?) then
      let cLow := lower (cleanClause bareTail)
      let ctrl? : Option PlayerFilter :=
        if cLow.isEmpty then some .any
        else if cLow == "your opponents control" || cLow == "opponents control" then some .opponent
        else if cLow == "you control" then some .you
        else none
      if let some ctrl := ctrl? then
        return some #[.ruleModifying none (.game (.cantBeTargetedBy subj .anyObject ctrl bareAbOnly))]
  return none

@[noinline] private def parseBoardPlayerCombatRuleStatic? (sl : LowerSlice) :
    Option (Array StaticAbility) :=
  (parseBoardPlayerCombatRuleStaticA? sl).orElse fun _ =>
  parseBoardPlayerCombatRuleStaticB? sl

@[noinline] private def parseBoardTriggerMiscRuleStatic? (cleaned : String) (sl : LowerSlice) :
    Option (Array StaticAbility) := Id.run do
  let selfLow := sl.low
  -- 5b. Extra-trigger, alternative-cost & named shortcut rules
  if sl.startsWithLow "if you casting or copying " && selfLow.contains " causes a triggered ability of " &&
      sl.endsWithLow " to trigger, that ability triggers an additional time" then
    if let some rest := sl.dropPrefixLow? "if you casting or copying " then
      if let some (spStr, afterSp) := splitFirstCI? rest " causes a triggered ability of " then
        if let some scStr := dropSuffixCI? afterSp " to trigger, that ability triggers an additional time" then
          let spCore := (dropSuffixCI? spStr " spell").getD spStr
          match parseNounPhrase spCore, parseNounPhrase scStr with
          | some spNp, some scNp =>
            let spPred := match spNp.filter.pred with
              | .isKind .spell => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
              | other => other
            return some #[.ruleModifying none (.trigger (.extraTrigger scNp.filter 1 (some (.castOrCopySpell spPred))))]
          | _, _ => pure ()
  if sl.startsWithLow "if you gaining life causes a triggered ability of " &&
      sl.endsWithLow " to trigger, that ability triggers an additional time" then
    if let some rest := sl.dropPrefixLow? "if you gaining life causes a triggered ability of " then
      if let some scStr := dropSuffixCI? rest " to trigger, that ability triggers an additional time" then
        if let some np := parseNounPhrase scStr then
          return some #[.ruleModifying none (.trigger (.extraTrigger np.filter 1 (some (.gainedLife 1))))]
  if sl.startsWithLow "if a player drawing a card causes a triggered ability of " &&
      sl.endsWithLow " to trigger, that ability triggers an additional time" then
    if let some rest := sl.dropPrefixLow? "if a player drawing a card causes a triggered ability of " then
      if let some scStr := dropSuffixCI? rest " to trigger, that ability triggers an additional time" then
        if let some np := parseNounPhrase scStr then
          return some #[.ruleModifying none (.trigger (.extraTrigger np.filter 1 (some (.drewCard 1))))]
  if sl.startsWithLow "if " &&
      (selfLow.contains " entering causes a triggered ability of " ||
       selfLow.contains " entering the battlefield causes a triggered ability of ") &&
      sl.endsWithLow " to trigger, that ability triggers an additional time" then
    if let some rest := sl.dropPrefixLow? "if " then
      let entSplit? :=
        (splitFirstCI? rest " entering the battlefield causes a triggered ability of ").orElse
          (fun _ => splitFirstCI? rest " entering causes a triggered ability of ")
      if let some (entStr, afterEnt) := entSplit? then
        if let some scStr := dropSuffixCI? afterEnt " to trigger, that ability triggers an additional time" then
          match parseNounPhrase entStr, parseNounPhrase scStr with
          | some entNp, some scNp =>
            return some #[.ruleModifying none (.trigger (.extraTrigger scNp.filter 1 (some (.permanentEntered entNp.filter.pred))))]
          | _, _ => pure ()
  if sl.startsWithLow "if " && selfLow.contains " entering or leaving the battlefield causes a triggered ability of " &&
      sl.endsWithLow " to trigger, that ability triggers an additional time" then
    if let some rest := sl.dropPrefixLow? "if " then
      if let some (entStr, afterEnt) := splitFirstCI? rest " entering or leaving the battlefield causes a triggered ability of " then
        if let some scStr0 := dropSuffixCI? afterEnt " to trigger, that ability triggers an additional time" then
          let (scStr, incEmb) :=
            match dropSuffixCI? scStr0 " or an emblem you own" with
            | some pre => (pre, true)
            | none => (scStr0, false)
          let entPred? : Option ObjectPred :=
            (parseNounPhrase entStr).map (·.filter.pred)
            |>.orElse fun _ =>
              match (splitFirstCI? entStr " or an ").orElse (fun _ => splitFirstCI? entStr " or a ") with
              | some (lhs, rhs) =>
                match parseNounPhrase lhs, parseNounPhrase ("a " ++ rhs) with
                | some np1, some np2 => some (.any #[np1.filter.pred, np2.filter.pred])
                | _, _ => none
              | none => none
          match entPred?, parseNounPhrase scStr with
          | some entPred, some scNp =>
            return some #[.ruleModifying none (.trigger (.extraTrigger scNp.filter 1 (some (.permanentEnteredOrLeft entPred)) incEmb))]
          | _, _ => pure ()
  if sl.startsWithLow "if " && selfLow.contains " attacking causes a triggered ability of " &&
      sl.endsWithLow " to trigger, that ability triggers an additional time" then
    if let some rest := sl.dropPrefixLow? "if " then
      if let some (atkStr, afterAtk) := splitFirstCI? rest " attacking causes a triggered ability of " then
        if let some scStr := dropSuffixCI? afterAtk " to trigger, that ability triggers an additional time" then
          match parseNounPhrase atkStr, parseNounPhrase scStr with
          | some atkNp, some scNp =>
            return some #[.ruleModifying none (.trigger (.extraTrigger scNp.filter 1 (some (.attackedWith atkNp.filter.pred 1))))]
          | _, _ => pure ()
  if sl.startsWithLow "if " && selfLow.contains " dying causes a triggered ability of " &&
      sl.endsWithLow " to trigger, that ability triggers an additional time" then
    if let some rest := sl.dropPrefixLow? "if " then
      if let some (diedStr, afterDied) := splitFirstCI? rest " dying causes a triggered ability of " then
        if let some scStr0 := dropSuffixCI? afterDied " to trigger, that ability triggers an additional time" then
          let (scStr, incEmb) :=
            match dropSuffixCI? scStr0 " or an emblem you own" with
            | some pre => (pre, true)
            | none => (scStr0, false)
          let scFilter? : Option ObjectFilter :=
            if isSelfObjectPhrase scStr then some StaticAbility.scopeSelf
            else (parseNounPhrase scStr).map (·.filter)
          match parseNounPhrase diedStr, scFilter? with
          | some diedNp, some scF =>
            return some #[.ruleModifying none (.trigger (.extraTrigger scF 1 (some (.permanentDied diedNp.filter.pred 1)) incEmb))]
          | _, _ => pure ()
  if sl.startsWithLow "if turning " && selfLow.contains " face up causes a triggered ability of " &&
      sl.endsWithLow " to trigger, that ability triggers an additional time" then
    if let some rest := sl.dropPrefixLow? "if turning " then
      if let some (turnedStr, afterTurn) := splitFirstCI? rest " face up causes a triggered ability of " then
        if let some scStr := dropSuffixCI? afterTurn " to trigger, that ability triggers an additional time" then
          let scFilter? : Option ObjectFilter :=
            if isSelfObjectPhrase scStr then some StaticAbility.scopeSelf
            else (parseNounPhrase scStr).map (·.filter)
          match parseNounPhrase turnedStr, scFilter? with
          | some turnedNp, some scF =>
            return some #[.ruleModifying none (.trigger (.extraTrigger scF 1 (some (.turnedFaceUp turnedNp.filter.pred))))]
          | _, _ => pure ()
  if sl.startsWithLow "if " && selfLow.contains " dealing combat damage to a player causes a triggered ability of " &&
      sl.endsWithLow " to trigger, that ability triggers an additional time" then
    if let some rest := sl.dropPrefixLow? "if " then
      if let some (srcStr, afterDmg) := splitFirstCI? rest " dealing combat damage to a player causes a triggered ability of " then
        if let some scStr := dropSuffixCI? afterDmg " to trigger, that ability triggers an additional time" then
          match parseNounPhrase srcStr, parseNounPhrase scStr with
          | some srcNp, some scNp =>
            return some #[.ruleModifying none (.trigger (.extraTrigger scNp.filter 1
              (some (.dealtDamage (combatOnly := true) (sourcePred? := some srcNp.filter.pred) (toPlayerOnly := true)))))]
          | _, _ => pure ()
  if sl.startsWithLow "if " && selfLow.contains " being dealt damage causes a triggered ability of " &&
      sl.endsWithLow " to trigger, that ability triggers an additional time" then
    if let some rest := sl.dropPrefixLow? "if " then
      if let some (dmgStr, afterDmg) := splitFirstCI? rest " being dealt damage causes a triggered ability of " then
        if let some scStr := dropSuffixCI? afterDmg " to trigger, that ability triggers an additional time" then
          let scFilter? : Option ObjectFilter :=
            if isSelfObjectPhrase scStr then some StaticAbility.scopeSelf
            else (parseNounPhrase scStr).map (·.filter)
          match parseNounPhrase dmgStr, scFilter? with
          | some dmgNp, some scF =>
            return some #[.ruleModifying none (.trigger (.extraTrigger scF 1
              (some (.permanentDealtDamage dmgNp.filter.pred))))]
          | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "you may " then
    if let some (costStr, condStr) := splitFirstCI? rest " rather than pay this spell's mana cost if " then
      match parseCostSpec costStr, parseStaticCondition? condStr with
      | some cs, some cond =>
        return some #[.costModifier (some cond) .thisSpell (.alternativeCost cs)]
      | _, _ => pure ()
    if let some costStr := dropSuffixCI? rest " rather than pay this spell's mana cost" then
      if let some cs := parseCostSpec costStr then
        return some #[.costModifier none .thisSpell (.alternativeCost cs)]
  if let some rest := sl.dropPrefixLow? "if " then
    if let some (condStr, costStr) := splitFirstCI? rest ", rather than pay this spell's mana cost, you may " then
      match parseStaticCondition? condStr, parseCostSpec costStr with
      | some cond, some cs =>
        return some #[.costModifier (some cond) .thisSpell (.alternativeCost cs)]
      | _, _ => pure ()
    if let some (condStr, tail) := splitFirstCI? rest ", you may " then
      if let some costStr := dropSuffixCI? tail " rather than pay this spell's mana cost" then
        match parseStaticCondition? condStr, parseCostSpec costStr with
        | some cond, some cs =>
          return some #[.costModifier (some cond) .thisSpell (.alternativeCost cs)]
        | _, _ => pure ()
  if sl.low == "enchanted creature's controller may have it assign its combat damage as though it weren't blocked" then
    return some #[.ruleModifying none (.combat (.mayAssignDamageAsUnblocked StaticAbility.scopeEnchantedCreature))]
  if let some rest := sl.dropPrefixLow? "for each " then
    if let some (nounStr, _) := splitFirstCI? rest ", you may have that creature assign its combat damage as though it weren't blocked" then
      if let some np := parseNounPhrase nounStr then
        return some #[.ruleModifying none (.combat (.mayAssignDamageAsUnblocked np.filter))]
  if let some rest := sl.dropPrefixLow? "you may have " then
    if let some subjStr := dropSuffixCI? rest " assign its combat damage as though it weren't blocked" then
      if isSelfObjectPhrase subjStr then
        return some #[.ruleModifying none (.combat (.mayAssignDamageAsUnblocked StaticAbility.scopeSelf))]
      else if let some np := parseNounPhrase subjStr then
        return some #[.ruleModifying none (.combat (.mayAssignDamageAsUnblocked np.filter))]
  if selfLow.contains "you can't lose the game" && selfLow.contains "your opponents can't win the game" then
    return some #[StaticAbility.cantLoseAndOpponentsCantWin]
  if selfLow.contains "creatures you control can't have -1/-1 counters put on them" then
    return some #[StaticAbility.creaturesCantGetMinusCounters]
  if selfLow.contains "you may play an additional land" && selfLow.contains "as long as you control another " then
    if let some (_, afterAnother) := splitFirstCI? cleaned "another " then
      let subWord := ((afterAnother.splitOn ",").headD afterAnother).splitOn "." |>.headD "" |>.trimAscii.copy
      if let some sub := CardSubtype.ofOracle? subWord then
        return some #[StaticAbility.extraLandIfOtherSubtype sub]
  if sl.startsWithLow "if this " && selfLow.contains "power is negative," &&
      selfLow.contains "assigns combat damage as though" && sl.endsWithLow "power were positive" then
    return some #[StaticAbility.negativePowerAssignsAsPositive]
  if selfLow.contains "power is equal to the number of card types among cards in all graveyards" &&
      selfLow.contains "toughness is equal to that number plus 1" then
    return some #[StaticAbility.ptEqualGraveyardCardTypes]
  if selfLow.contains "you've put one or more +1/+1 counters on" &&
      selfLow.contains "this turn," && sl.endsWithLow "has flying" then
    return some #[StaticAbility.flyingIfPlusOneThisTurn]
  return none

private def parseBoardRuleStatic? (cleaned : String) (sl : LowerSlice) :
    Option (Array StaticAbility) :=
  (parseBoardPlayerCombatRuleStatic? sl).orElse fun _ =>
  parseBoardTriggerMiscRuleStatic? cleaned sl

@[noinline] private def parseIfDamageModReplStatic? (selfLow rest : String) :
    Option (Array StaticAbility) := Id.run do
  -- Floor replacement (`Ojer Axonil`: `"<src> would deal an amount of [noncombat] damage less than <val> to <rec>, that source deals damage equal to <val> instead"`)
  if let some (srcStr, dmgTail) := (splitFirstCI? rest " would deal an amount of noncombat damage less than ").orElse
      (fun _ => splitFirstCI? rest " would deal an amount of damage less than ") then
    let noncombat := selfLow.contains " would deal an amount of noncombat damage less than "
    if let some (minAndRec, replPart) := splitFirstCI? dmgTail ", " then
      if let some (minStr, recToStr) := splitFirstCI? minAndRec " to " then
        let srcSc? : Option ObjectFilter :=
          let sLow := lower srcStr
          if sLow == "another source you control" then
            some { zones := .allZones, pred := .all #[.otherThan .this, .controlledBy .you] }
          else if sLow == "a source you control" then
            some { zones := .allZones, pred := .controlledBy .you }
          else (parseNounPhrase srcStr).map fun np =>
            if sLow.contains "source" then { np.filter with zones := .allZones } else np.filter
        let rec? : Option RecipientFilter :=
          if let some pf := parsePlayerFilter? recToStr then some (.player pf)
          else (parseNounPhrase recToStr).map fun np => .object np.filter
        if let (some srcSc, some rec, some minVal) := (srcSc?, rec?, parseValueExpr minStr) then
          if (lower replPart).contains " deals damage equal to " && (lower replPart).endsWith " instead" then
            return some #[.replacement none (.modifyDamage srcSc noncombat rec 1 (.const 0) (some minVal))]
  let some (srcStr, dmgTail) := (splitFirstCI? rest " would deal noncombat damage").orElse
      (fun _ => (splitFirstCI? rest " would deal combat damage").orElse
        (fun _ => splitFirstCI? rest " would deal damage")) | return none
  let noncombat := selfLow.contains " would deal noncombat damage"
  let combatOnly := selfLow.contains " would deal combat damage"
  let splitRecRepl? : Option (String × String) :=
    (match splitFirstCI? dmgTail ", it " with | some (a, b) => some (a, "it " ++ b) | none => none).orElse fun _ =>
    (match splitFirstCI? dmgTail ", that " with | some (a, b) => some (a, "that " ++ b) | none => none).orElse fun _ =>
    (match splitFirstCI? dmgTail ", they " with | some (a, b) => some (a, "they " ++ b) | none => none).orElse fun _ =>
    (match splitFirstCI? dmgTail ", double " with | some (a, b) => some (a, "double " ++ b) | none => none).orElse fun _ =>
    (match splitFirstCI? dmgTail ", triple " with | some (a, b) => some (a, "triple " ++ b) | none => none).orElse fun _ =>
    splitFirstCI? dmgTail ", "
  if let some (recPart0, replPart) := splitRecRepl? then
    let (recPart, whileCond?) : String × Option Condition :=
      match splitFirstCI? recPart0 " while " with
      | some (rp, cStr) =>
        match parseStaticCondition? cStr with
        | some c => (rp, some c)
        | none => (recPart0, none)
      | none => (recPart0, none)
    let rec? : Option RecipientFilter :=
      let rClean0 := recPart.trimAscii.copy
      let rClean := (dropSuffixCI? rClean0 " this turn").getD rClean0
      if rClean.isEmpty then some .any
      else if let some toStr := dropPrefixCI? rClean "to " then
        let tl := lower toStr
        if tl == "a permanent or player" || tl == "a permanent or a player" || tl == "a player or permanent" then
          some .any
        else if tl == "an opponent or a permanent an opponent controls" then
          some (.playerOrObject .opponent { zones := .battlefield, pred := .controlledBy .opponent })
        else if tl == "a creature, battle, or opponent" || tl == "an opponent or a creature or battle" then
          some (.playerOrObject .opponent { zones := .battlefield, pred := .any #[.hasType .creature, .hasType .battle] })
        else if tl == "that player or a permanent that player controls" then
          some (.playerOrObject .thatPlayer { zones := .battlefield, pred := .controlledBy .thatPlayer })
        else if let some (pPart, oPart) := splitFirstCI? toStr " or " then
          match parsePlayerFilter? pPart, parseNounPhrase oPart with
          | some pf, some np =>
            -- Resolve anaphoric `"they control"` / `"that player controls"` in the object
            -- half against the player half's concrete `PlayerFilter` (e.g. Sawhorn Nemesis:
            -- `"the chosen player or a permanent they control"` -> `.controlledBy .isChosenPlayer`).
            let bindAnaphora : ObjectPred → ObjectPred
              | .controlledBy p => if p == .thatPlayer then .controlledBy pf else .controlledBy p
              | .ownedBy p => if p == .thatPlayer then .ownedBy pf else .ownedBy p
              | .all ps =>
                .all (ps.map fun
                  | .controlledBy p => if p == .thatPlayer then .controlledBy pf else .controlledBy p
                  | .ownedBy p => if p == .thatPlayer then .ownedBy pf else .ownedBy p
                  | other => other)
              | other => other
            let objFilter :=
              if pf != .thatPlayer then { np.filter with pred := bindAnaphora np.filter.pred }
              else np.filter
            some (.playerOrObject pf objFilter)
          | _, _ => none
        else if let some pf := parsePlayerFilter? toStr then some (.player pf)
        else if isSelfObjectPhrase (cleanClause toStr) then some (.object StaticAbility.scopeSelf)
        else if let some np := parseNounPhrase toStr then some (.object np.filter)
        else none
      else none
    let srcSc? : Option ObjectFilter :=
      let sLow := lower srcStr
      if sLow == "another source you control" then
        some { zones := .allZones, pred := .all #[.otherThan .this, .controlledBy .you] }
      else if sLow == "a source you control" then
        some { zones := .allZones, pred := .controlledBy .you }
      else if sLow == "a noncreature source you control" then
        some { zones := .allZones, pred := .all #[.not (.hasType .creature), .controlledBy .you] }
      else if sLow == "enchanted creature" then
        some ObjectFilter.enchantedCreature
      else if sLow == "equipped creature" then
        some ObjectFilter.equippedCreature
      else if sLow == "enchanted permanent" then
        some ObjectFilter.enchantedPermanent
      else
        let orSrc? : Option ObjectFilter :=
          match dropSuffixCI? srcStr " source you control" with
          | some pre0 =>
            let pre := ((dropPrefixCI? pre0 "an ").orElse fun _ => dropPrefixCI? pre0 "a ") |>.getD pre0
            match splitFirstCI? pre " or " with
            | some (aStr, bStr) =>
              let parseAtom (w : String) : Option ObjectPred :=
                match parseColorWord? (cleanClause w) with
                | some c => some (.hasColor (.literal c))
                | none => (CardType.ofOracle? (lower (cleanClause w))).map .hasType
              match parseAtom aStr, parseAtom bStr with
              | some pa, some pb =>
                some { zones := .allZones, pred := .all #[.any #[pa, pb], .controlledBy .you] }
              | _, _ => none
            | none => none
          | none => none
        orSrc?.orElse fun _ =>
          (parseNounPhrase srcStr).map fun np =>
            if sLow.contains "source" then { np.filter with zones := .allZones } else np.filter
    if let (some srcSc, some rec) := (srcSc?, rec?) then
      let rLow := lower replPart
      if let some (_, afterPlus) := splitFirstCI? replPart "that much damage plus " then
        if let some amtStr0 := dropSuffixCI? afterPlus " instead" then
          let amtStr := (dropPrefixCI? amtStr0 "an amount of damage equal to ").getD amtStr0
          if let some amt := parseValueExpr amtStr then
            return some #[.replacement whileCond? (.modifyDamage srcSc noncombat rec 1 amt none combatOnly)]
      else if let some (_, afterDeals) := splitFirstCI? replPart " deals " then
        if let some multPart := (dropSuffixCI? afterDeals " that much damage instead").orElse
            (fun _ => dropSuffixCI? afterDeals " that much instead") then
          let mult? : Option Nat :=
            if lower multPart == "twice" then some 2
            else if let some mStr := dropSuffixCI? multPart " times" then parseNatWord? mStr
            else none
          if let some m := mult? then
            return some #[.replacement whileCond? (.modifyDamage srcSc noncombat rec m (.const 0) none combatOnly)]
      if rLow.contains "triple" then
        return some #[.replacement whileCond? (.modifyDamage srcSc noncombat rec 3 (.const 0) none combatOnly)]
      else if rLow.contains "double" then
        return some #[.replacement whileCond? (.modifyDamage srcSc noncombat rec 2 (.const 0) none combatOnly)]
  return none

@[noinline] private def parseIfLifeMillDamageReplStatic? (sl : LowerSlice) :
    Option (Array StaticAbility) := Id.run do
  let selfLow := sl.low
  if let some rest := sl.dropPrefixLow? "double all damage " then
    if let some srcStr0 := dropSuffixCI? rest " would deal" then
      let srcStr := (dropPrefixCI? srcStr0 "that ").getD srcStr0
      if isSelfObjectPhrase srcStr then
        return some #[.replacement none (.modifyDamage StaticAbility.scopeSelf false .any 2 (.const 0))]
      else if lower srcStr == "creature sources you control" then
        let sc : ObjectFilter := { zones := .allZones, pred := .all #[.hasType .creature, .controlledBy .you] }
        return some #[.replacement none (.modifyDamage sc false .any 2 (.const 0))]
      else if lower srcStr == "sources you control of the chosen type" then
        let sc : ObjectFilter := { zones := .allZones, pred := .all #[.hasSubtype .chosenOnSource, .controlledBy .you] }
        return some #[.replacement none (.modifyDamage sc false .any 2 (.const 0))]
      else if let some np := parseNounPhrase srcStr then
        let sc := if (lower srcStr).contains "source" then { np.filter with zones := .allZones } else np.filter
        return some #[.replacement none (.modifyDamage sc false .any 2 (.const 0))]
  if selfLow == "if a source you control would deal damage to an opponent, prevent that damage and each opponent mills that many cards" then
    return some #[.replacement none (.preventDamageToPlayer .opponent none false (some (.controlledBy .you)) none false none false false true)]
  if let some rest := sl.dropPrefixLow? "if a source would deal damage to you, prevent that damage and put " then
    if let some (ctrStr, onStr) := splitLastCI? rest " on " then
      if isSelfObjectPhrase onStr then
        if let some (_, some k) := parseCounterPhrase? ctrStr then
          return some #[.replacement none (.preventDamageToPlayer .you none false none none false (some k))]
  if let some rest := sl.dropPrefixLow? "if a source an opponent controls would deal damage to you, prevent " then
    if let some amtStr := dropSuffixCI? rest " of that damage" then
      if let some amt := parseValueExpr amtStr then
        return some #[.replacement none (.preventDamageToPlayer .you (some amt) false (some (.controlledBy .opponent)) none)]
  if let some rest := sl.dropPrefixLow? "if a source would deal damage to you or " then
    if let some (objStr, tail) := splitFirstCI? rest ", prevent all but " then
      if let some nStr := dropSuffixCI? tail " of that damage" then
        match parseNounPhrase objStr, parseNatWord? nStr with
        | some np, some k =>
          return some #[.replacement none (.all #[
            .preventDamageToPlayer .you none false none (some k),
            .preventDamage (.matching np.filter) none none false (some k) none
          ])]
        | _, _ => pure ()
  -- Phytohydra: `"If damage would be dealt to <subj>, put that many <kind> counters on it instead."`
  if let some (rest, combatOnly, noncombatOnly) :=
      ((sl.dropPrefixLow? "if combat damage would be dealt to ").map (·, true, false)).orElse
      (fun _ => ((sl.dropPrefixLow? "if noncombat damage would be dealt to ").map (·, false, true)).orElse
        (fun _ => (sl.dropPrefixLow? "if damage would be dealt to ").map (·, false, false))) then
    if let some (subjStr, remTail) := splitFirstCI? rest ", prevent that damage. remove " then
      if isSelfObjectPhrase subjStr then
        let ctrPart? :=
          (dropSuffixCI? remTail " from this creature").orElse fun _ =>
          (dropSuffixCI? remTail " from this permanent").orElse fun _ =>
          dropSuffixCI? remTail " from it"
        if let some ctrPart := ctrPart? then
          if let some (.count (.const 1), some k) := parseCounterPhrase? ctrPart then
            return some #[.replacement none (.preventDamage .self none none combatOnly none none false false (some k) noncombatOnly none true)]
  if let some rest := sl.dropPrefixLow? "if damage would be dealt to " then
    if let some (subjStr, tail) := splitFirstCI? rest ", put that many " then
      if let some kindStr := (dropSuffixCI? tail " counters on it instead").orElse
          (fun _ => dropSuffixCI? tail " counters on this creature instead") then
        let kWords := (splitWordsRaw kindStr).toList.map lower
        if let some (k, consumed) := CounterKind.ofPrefix kWords then
          if consumed == kWords.length then
            let subj? : Option StaticSubject :=
              if isSelfObjectPhrase subjStr then some .self
              else (parseNounPhrase subjStr).map fun np => .matching np.filter
            if let some subj := subj? then
              return some #[.replacement none (.replaceDamageWithCounters subj k)]
  -- Temple Altisaur: `"Prevent all but N of the damage that would be dealt to <subj>."`
  if let some rest := sl.dropPrefixLow? "prevent all but " then
    if let some (nStr, subjStr) := splitFirstCI? rest " of the damage that would be dealt to " then
      if let some k := parseNatWord? nStr then
        let subj? : Option StaticSubject :=
          if isSelfObjectPhrase subjStr then some .self
          else (parseNounPhrase subjStr).map fun np => .matching np.filter
        if let some subj := subj? then
          return some #[.replacement none (.preventDamage subj none none false (some k) none)]
  -- CR 615.10 / 702.64a: "If a source would deal damage to this creature/permanent, prevent N of that damage."
  -- and CR 615.6 / Gisela: "If a source would deal damage to <rec>, prevent half that damage, rounded up/down."
  -- and Temple Altisaur: "If a source would deal damage to <subj>, prevent all but N of that damage."
  if let some rest := sl.dropPrefixLow? "if a source would deal damage to " then
    if let some (subjStr, tail) := splitFirstCI? rest ", prevent all but " then
      if let some nStr := dropSuffixCI? tail " of that damage" then
        if let some k := parseNatWord? nStr then
          let subj? : Option StaticSubject :=
            if isSelfObjectPhrase subjStr then some .self
            else (parseNounPhrase subjStr).map fun np => .matching np.filter
          if let some subj := subj? then
            return some #[.replacement none (.preventDamage subj none none false (some k) none)]
    if let some (subjStr, tail) := splitFirstCI? rest ", prevent " then
      let tLow := lower (cleanClause tail)
      if tLow == "half that damage, rounded up" || tLow == "half that damage, rounded down" then
        let roundUp := tLow.endsWith "rounded up"
        let rec? : Option RecipientFilter :=
          if let some (pPart, oPart) := (splitFirstCI? subjStr " or ").orElse (fun _ => splitFirstCI? subjStr " and ") then
            match parsePlayerFilter? pPart, parseNounPhrase oPart with
            | some pf, some np => some (.playerOrObject pf np.filter)
            | _, _ => none
          else if let some pf := parsePlayerFilter? subjStr then some (.player pf)
          else (parseNounPhrase subjStr).map fun np => .object np.filter
        if let some rec := rec? then
          return some #[.replacement none (.preventHalfDamage rec roundUp)]
      if let some amtStr := dropSuffixCI? tail " of that damage" then
        if isSelfObjectPhrase subjStr && !(lower amtStr).startsWith "all but " then
          if let some amt := parseValueExpr amtStr then
            return some #[.replacement none (.preventDamage .self (some amt))]
  if let some rest := sl.dropPrefixLow? "if you would get one or more " then
    if let some (ctrPart, afterInstead) := splitFirstCI? rest ", instead you get " then
      if let some kStr := dropSuffixCI? ctrPart " counters" then
        let kWords := (splitWordsRaw kStr).toList.map lower
        if let some (k, consumed) := CounterKind.ofPrefix kWords then
          if consumed == kWords.length then
            let aLow := lower (cleanClause afterInstead)
            if aLow == s!"one {k.oracleName} counter and you can't get additional {k.oracleName} counters this turn" then
              return some #[.replacement none (.capPlayerCountersOncePerTurn .you k 1)]
    if let some (ctrPart, afterComma) := splitFirstCI? rest ", you get " then
      let kOpt? : Option (Option CounterKind) :=
        let cLow := lower (cleanClause ctrPart)
        if cLow == "{e}" || cLow == "energy counters" then some (some .energy)
        else if cLow == "counters" then some none
        else if let some kStr := dropSuffixCI? ctrPart " counters" then
          let kWords := (splitWordsRaw kStr).toList.map lower
          match CounterKind.ofPrefix kWords with
          | some (k, consumed) => if consumed == kWords.length then some (some k) else none
          | none => none
        else none
      if let some k? := kOpt? then
        let aLow := lower afterComma
        if aLow.contains "twice that many" then
          return some #[.replacement none (.modifyPlayerCounters .you k? 0 2)]
        else if let some (mPart, _) := splitFirstCI? afterComma " times that many" then
          if let some m := parseNatWord? mPart then
            return some #[.replacement none (.modifyPlayerCounters .you k? 0 m)]
        else if let some (_, afterPlus) := splitFirstCI? afterComma "that many plus " then
          let nWord := (afterPlus.splitOn " ").headD ""
          if let some n := parseNatWord? nWord then
            return some #[.replacement none (.modifyPlayerCounters .you k? n 1)]
  -- Phial of Galadriel: `"If you would gain life while <cond>, you gain twice/N times that much life instead"`
  if let some rest := sl.dropPrefixLow? "if you would gain life while " then
    if let some (condStr, gainTail) := splitFirstCI? rest ", you gain " then
      if let some cond := parseStaticCondition? condStr then
        if lower gainTail == "twice that much life instead" then
          return some #[.replacement (some cond) (.modifyLifeGain .you 0 2)]
        if let some multStr := dropSuffixCI? gainTail " times that much life instead" then
          if let some m := parseNatWord? multStr then
            return some #[.replacement (some cond) (.modifyLifeGain .you 0 m)]
        if let some addStr := dropPrefixCI? gainTail "that much life plus " then
          if let some nStr := dropSuffixCI? addStr " instead" then
            if let some n := parseNatWord? nStr then
              return some #[.replacement (some cond) (.modifyLifeGain .you n 1)]
  if let some rest := sl.dropPrefixLow? "if a player would gain life, " then
    let rLow := lower (cleanClause rest)
    if rLow == "that player gains no life instead" || rLow == "they gain no life instead" then
      return some #[.replacement none (.modifyLifeGain .any 0 0)]
  if let some rest := sl.dropPrefixLow? "if you would gain life, you gain " then
    if lower (cleanClause rest) == "no life instead" then
      return some #[.replacement none (.modifyLifeGain .you 0 0)]
    if lower rest == "twice that much life instead" then
      return some #[.replacement none (.modifyLifeGain .you 0 2)]
    if let some multStr := dropSuffixCI? rest " times that much life instead" then
      if let some m := parseNatWord? multStr then
        return some #[.replacement none (.modifyLifeGain .you 0 m)]
    if let some addStr := dropPrefixCI? rest "that much life plus " then
      if let some nStr := dropSuffixCI? addStr " instead" then
        if let some n := parseNatWord? nStr then
          return some #[.replacement none (.modifyLifeGain .you n 1)]
  if let some rest := sl.dropPrefixLow? "if " then
    if let some (whoStr, loseTail, cond?) :=
        (splitFirstCI? rest " would lose life during your turn, ").map (fun (w, t) => (w, t, some Condition.isYourTurn))
        |>.orElse (fun _ => (splitFirstCI? rest " would lose life, ").map (fun (w, t) => (w, t, none))) then
      if let some who := parsePlayerFilter? whoStr then
        if let some (_, afterLose) := splitFirstCI? loseTail " lose " then
          if let some multPart := dropSuffixCI? afterLose " that much life instead" then
            let mult? : Option Nat :=
              if lower multPart == "twice" then some 2
              else if let some mStr := dropSuffixCI? multPart " times" then parseNatWord? mStr
              else none
            if let some m := mult? then
              return some #[.replacement cond? (.modifyLifeLoss who 0 m)]
          if let some addStr := dropPrefixCI? afterLose "that much life plus " then
            if let some nStr := dropSuffixCI? addStr " instead" then
              if let some n := parseNatWord? nStr then
                return some #[.replacement cond? (.modifyLifeLoss who n 1)]
    if let some (whoStr, millTail) := splitFirstCI? rest " would mill one or more cards, " then
      if let some who := parsePlayerFilter? whoStr then
        if let some (_, afterMill) := splitFirstCI? millTail " mill " then
          if let some multPart := dropSuffixCI? afterMill " that many cards instead" then
            let mult? : Option Nat :=
              if lower multPart == "twice" then some 2
              else if let some mStr := dropSuffixCI? multPart " times" then parseNatWord? mStr
              else none
            if let some m := mult? then
              return some #[.replacement none (.modifyMill who 0 m)]
          if let some addStr := dropPrefixCI? afterMill "that many cards plus " then
            if let some nStr := dropSuffixCI? addStr " instead" then
              if let some n := parseNatWord? nStr then
                return some #[.replacement none (.modifyMill who n 1)]
    if let some res := parseIfDamageModReplStatic? selfLow rest then
      return some res
  return none

@[noinline] private def parseIfZoneDrawReplStatic? (sl : LowerSlice) :
    Option (Array StaticAbility) := Id.run do
  let selfLow := sl.low
  if let some rest := sl.dropPrefixLow? "if " then
    if let some (whoStr, scryTail) := splitFirstCI? rest " would scry a number of cards, " then
      let who? : Option PlayerFilter :=
        match lower (cleanClause whoStr) with
        | "you" => some .you
        | "a player" | "each player" => some .any
        | "an opponent" | "each opponent" => some .opponent
        | _ => parsePlayerFilter? whoStr
      if let some who := who? then
        let plusPart? : Option String :=
          (splitFirstCI? scryTail "that many cards plus ").map Prod.snd
        if let some plusPart := plusPart? then
          if let some nStr := dropSuffixCI? plusPart " instead" then
            if let some n := parseNatWord? (cleanClause nStr) then
              return some #[.replacement none (.modifyScry who n)]
    if let some (whoStr, drawTail) := splitFirstCI? rest " would draw " then
      if let some (nStr, afterOrMore) := splitFirstCI? drawTail " or more cards, instead you and that player each draw a card" then
        if afterOrMore.trimAscii.isEmpty then
          let who? : Option PlayerFilter :=
            if lower (cleanClause whoStr) == "an opponent" then some .opponent
            else parsePlayerFilter? whoStr
          match who?, parseNatWord? nStr with
          | some who, some n =>
            return some #[.replacement none (.replaceMultiDraw who n)]
          | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "if you would lose unspent mana, that mana becomes " then
    if let some colStr := dropSuffixCI? rest " instead" then
      if lower colStr == "colorless" then
        return some #[.replacement none (.unspentManaBecomesColorless .you none)]
      else if let some col := parseColorWord? colStr then
        return some #[.replacement none (.unspentManaBecomesColorless .you (some col))]
  if sl.startsWithLow "if an opponent would draw a card except the first one they draw in each of their draw steps" &&
      selfLow.contains "skips that draw and you draw a card" then
    return some #[.replacement none (.redirectDraw .opponent .you true)]
  if sl.startsWithLow "if an opponent would draw a card except the first one they draw in each of their draw steps" &&
      (selfLow.contains "instead you create a treasure token" || selfLow.contains "instead create a treasure token") then
    return some #[.replacement none (.replaceDraw .opponent true (.create (.tokens .you (.const 1) (.predefined .treasure #[]))))]
  if sl.startsWithLow "if a player would draw a card except the first one they draw in each of their draw steps" &&
      (selfLow.contains "that player discards a card instead" || selfLow.contains "instead that player discards a card") then
    let chainsBody : Instruction :=
      .bind ⟨0⟩
        (.moveZone (.inZones (.handOf (.triggerPlayer .actor)) .anyObject) .graveyard .discard
          { choice? := some { chooser := .player (.triggerPlayer .actor), count := .exact (.const 1) } })
        (.ifCond (.stepSucceeded ⟨0⟩)
          (.player (.drawCards (.triggerPlayer .actor) (.const 1)))
          (.moveZone (.topOfLibrary (.triggerPlayer .actor) (.const 1)) .graveyard .mill {}))
    return some #[.replacement none (.replaceDraw .any true chainsBody)]
  -- `Underrealm Lich`: `"If you would draw a card, instead look at the top N cards of your library, then put one into your hand and the rest into your graveyard"`
  if let some topRest := sl.dropPrefixLow? "if you would draw a card, instead look at the top " then
    if let some (nStr, afterCards) := (splitFirstCI? topRest " cards of your library, then put ").orElse
        (fun _ => splitFirstCI? topRest " cards of your library. put ") then
      let acLow := lower (cleanClause afterCards)
      if acLow == "one into your hand and the rest into your graveyard" ||
          acLow == "one of them into your hand and the rest into your graveyard" ||
          acLow == "a card(s) from among them into your hand. put the rest into your graveyard" then
        if let some n := parseNatWord? nStr then
          let lichBody : Instruction := .player (.inspectLibrary {
            source := .topCards .you (.const (Int.ofNat n)) false
            action := .takeMatching .anyObject (.exact (.const 1)) (.hand .controller) {}
            rest := .graveyard
          })
          return some #[.replacement none (.replaceDraw .you false lichBody)]
  if sl.startsWithLow "if a land is tapped for " &&
      selfLow.endsWith " instead of any other type and amount" then
    if let some rest := sl.dropPrefixLow? "if a land is tapped for " then
      if let some (amtPart, prodRest) := splitFirstCI? rest ", it produces " then
        if let some symStr := dropSuffixCI? prodRest " instead of any other type and amount" then
          let minAmt? : Option Nat :=
            if lower (cleanClause amtPart) == "mana" then some 1
            else (dropSuffixCI? (cleanClause amtPart) " or more mana").bind parseNatWord?
          let mt? : Option ManaType :=
            match lower symStr.trimAscii.copy with
            | "{w}" => some (.colored .white)
            | "{u}" => some (.colored .blue)
            | "{b}" => some (.colored .black)
            | "{r}" => some (.colored .red)
            | "{g}" => some (.colored .green)
            | "{c}" => some .colorless
            | _ => none
          if let (some minAmt, some mt) := (minAmt?, mt?) then
            return some #[.replacement none (.replaceTappedMana (.hasType .land) mt minAmt)]
  if sl.startsWithLow "if " &&
      (selfLow.endsWith " would enter and it wasn't cast, exile it instead" ||
       selfLow.endsWith " would enter the battlefield and it wasn't cast, exile it instead") then
    if let some rest := sl.dropPrefixLow? "if " then
      let subjStr? :=
        (dropSuffixCI? rest " would enter the battlefield and it wasn't cast, exile it instead").orElse
          (fun _ => dropSuffixCI? rest " would enter and it wasn't cast, exile it instead")
      if let some subjStr := subjStr? then
        if let some np := parseNounPhrase subjStr then
          return some #[.replacement none (.exileIfNotCast np.filter)]
  if sl.startsWithLow "if you would lose life, instead put " &&
      (selfLow.contains "shields into your hand" || selfLow.contains "exiled with this") &&
      selfLow.contains "if you can't, sacrifice " then
    return some #[.replacement none (.replaceLifeLossWithLinkedShield .you)]
  if sl.startsWithLow "if you would lose the game, instead exile " &&
      (selfLow.contains "transformed" || selfLow.contains "converted") then
    let repl : Instruction :=
      .moveZone .this .exile .exile
        { delayedReturn? := some (.immediately false .controller false), enterTransformed := true }
    return some #[.replacement none (.replaceLoseGame .you repl)]
  if sl.startsWithLow "if an opponent would create one or more tokens, they create half that many" &&
      selfLow.contains "rounded down" then
    return some #[.replacement none (.multiplyTokens .opponent 1 2)]
  if sl.startsWithLow "if an opponent would put one or more counters on a permanent or player, they put half that many" &&
      selfLow.contains "rounded down" then
    return some #[.replacement none (.modifyCountersPut { zones := .battlefield, pred := .anyObject } none (some .opponent) 0 1 false 2 true)]
  if sl.startsWithLow "if " && selfLow.contains "would be put into a graveyard from anywhere" &&
      selfLow.contains "shuffle it into its owner's library instead" then
    let reveal := selfLow.contains "reveal "
    if let some rest := sl.dropPrefixLow? "if " then
      if let some (subjStr, _) := splitFirstCI? rest " would be put into a graveyard from anywhere" then
        if isSelfObjectPhrase subjStr then
          return some #[.replacement none (.shuffleIntoLibraryInsteadOfGraveyard .self reveal)]
        else if let some np := parseNounPhrase subjStr then
          return some #[.replacement none (.shuffleIntoLibraryInsteadOfGraveyard (.matching np.filter) reveal)]
  -- CR 702.146 Disturb back-face self-exile replacement: `"If <this> would be put into a graveyard from anywhere, exile it instead."`
  if sl.startsWithLow "if " &&
      (selfLow.endsWith " would be put into a graveyard from anywhere, exile it instead" ||
       selfLow.endsWith " would be put into a graveyard from anywhere, instead exile it") then
    if let some rest := sl.dropPrefixLow? "if " then
      if let some (subjStr, _) := splitFirstCI? rest " would be put into a graveyard from anywhere" then
        if isSelfObjectPhrase subjStr then
          return some #[.replacement none .exileSelfInsteadOfGraveyard]
  -- CR 614.1a self leave-battlefield exile replacement (e.g. granted by Realmbreaker, the Invasion Tree):
  -- `"If <this> would leave the battlefield, exile it instead of putting it anywhere else."`
  if sl.startsWithLow "if " &&
      selfLow.endsWith " would leave the battlefield, exile it instead of putting it anywhere else" then
    if let some rest := dropPrefixCI? selfLow "if " then
      if let some (subjStr, _) := splitFirstCI? rest " would leave the battlefield" then
        if isSelfObjectPhrase subjStr then
          return some #[.replacement none .exileSelfIfWouldLeaveBattlefield]
  if sl.startsWithLow "while an opponent is searching their library, they exile each card they find" then
    let ctrlMayPlay := selfLow.contains "you may play those cards"
    let anyColor := selfLow.contains "mana of any color"
    return some #[.replacement none (.exileFoundWhileSearching .opponent ctrlMayPlay anyColor)]
  if sl.low == "if an opponent would face a villainous choice, they face that choice an additional time" then
    return some #[.replacement none (.extraVillainousChoice .opponent 1)]
  if sl.low == "if one or more creatures would enter from exile or after being cast from exile, their owners shuffle them into their libraries instead" then
    return some #[.replacement none (.shuffleInsteadOfEnteringFromExile { zones := .battlefield, pred := .hasType .creature })]
  if sl.low == "if you would planeswalk, instead look at the top two cards of your planar deck, put one on the bottom of your planar deck and the other on top, then planeswalk" then
    return some #[.replacement none (.planeswalkLookTopTwo .you)]
  if sl.low == "if a player would planeswalk as a result of rolling the planar die, chaos ensues instead" then
    return some #[.replacement none .planeswalkBecomesChaos]
  if sl.low == "if you would roll one or more planar dice, instead roll that many planar dice plus one and ignore one" then
    return some #[.replacement none (.rollPlanarDieExtraIgnore .you)]
  -- CR 614.1a / 120.3c (`Deification`): `"if damage dealt to <scope> would result in all loyalty counters on it being removed, instead all but one of those counters are removed"`
  if let some dmgRest := sl.dropPrefixLow? "if damage dealt to " then
    if let some (scStr, tailStr) := splitFirstCI? dmgRest " would result in all loyalty counters on it being removed, " then
      let tLow := lower (cleanClause tailStr)
      if tLow == "instead all but one of those counters are removed" || tLow == "all but one of those counters are removed instead" then
        if let some np := parseNounPhrase scStr then
          return some #[.replacement none (.keepOneLoyaltyOnFatalDamage np.filter)]
  if sl.startsWithLow "if " && selfLow.contains " would deal combat damage to a creature, prevent that damage and that creature's owner shuffles it into their library" then
    if let some rest := sl.dropPrefixLow? "if " then
      if let some (subjStr, _) := splitFirstCI? rest " would deal combat damage to a creature" then
        if isSelfObjectPhrase subjStr then
          return some #[.replacement none (.preventCombatDamageToCreatureShuffle .self)]
  if let some restDie := sl.dropPrefixLow? "if " then
    if let some (subjStr, dieTail) := splitFirstCI? restDie " would die, " then
      if let some lifeRest := (dropPrefixCI? dieTail "instead exile it and that creature's controller loses ").orElse
          (fun _ => dropPrefixCI? dieTail "exile it instead and that creature's controller loses ") then
        if let some nStr := dropSuffixCI? lifeRest " life" then
          if let (some np, some n) := (parseNounPhrase subjStr, parseNatWord? nStr) then
            return some #[.replacement none (.exileInsteadOfDying np.filter none 0 true n)]
      if let some lifeRest := (dropPrefixCI? dieTail "instead exile it and you gain ").orElse
          (fun _ => dropPrefixCI? dieTail "exile it instead and you gain ") then
        if let some nStr := dropSuffixCI? lifeRest " life" then
          if let (some np, some n) := (parseNounPhrase subjStr, parseNatWord? nStr) then
            return some #[.replacement none (.exileInsteadOfDying np.filter none n)]
  if sl.startsWithLow "if " && selfLow.contains " would be put into " && selfLow.contains " from anywhere, " then
    if let some ifRest := sl.dropPrefixLow? "if " then
      if let some (subjPart, afterPut) := splitFirstCI? ifRest " would be put into " then
        let sLow := lower (cleanClause subjPart)
        let cardSpec? : Option (Bool × ObjectPred × Bool) :=
          if sLow == "a card or token" then some (true, .anyObject, false)
          else if sLow == "a card" then some (false, .anyObject, false)
          else if sLow == "a card you didn't control" then some (false, .anyObject, true)
          else if sLow.endsWith " card" && !isSelfObjectPhrase subjPart then
            (parseNounPhrase subjPart).map fun np =>
              let p := match np.filter.pred with
                | .isKind .card => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
                | other => other
              (false, p, false)
          else none
        if let some (incTok, cardPred, notCtrlYou) := cardSpec? then
          if let some (gyPart, replPart) := splitFirstCI? afterPut " from anywhere, " then
            let owner? : Option PlayerFilter :=
              match lower gyPart with
              | "your graveyard" => some .you
              | "a graveyard" => some .any
              | "an opponent's graveyard" => some .opponent
              | _ => none
            let rLow := lower replPart
            if let some owner := owner? then
              if rLow == "exile it instead" || rLow == "instead exile it" then
                return some #[.replacement none (.exileInsteadOfGraveyard owner incTok none cardPred notCtrlYou)]
              let exRest? :=
                (dropPrefixCI? replPart "instead exile it with ").orElse fun _ =>
                  (dropPrefixCI? replPart "exile it with ").bind fun r => dropSuffixCI? r " instead"
              if let some exRest := exRest? then
                if let some ctrStr := dropSuffixCI? exRest " on it" then
                  if let some (_, some k) := parseCounterPhrase? ctrStr then
                    return some #[.replacement none (.exileInsteadOfGraveyard owner incTok (some k) cardPred notCtrlYou)]
  if sl.startsWithLow "if an effect causes you to discard a card" &&
      selfLow.contains "put it on top of your library instead of into your graveyard" then
    return some #[.replacement none (.discardToLibraryTop .you)]
  if sl.startsWithLow "if a spell or ability an opponent controls causes you to discard this card" then
    if selfLow.contains "put it onto the battlefield instead of putting it into your graveyard" then
      return some #[.replacement none (.discardSelfToBattlefieldIfOpponent none)]
    if let some (_, afterWith) := splitFirstCI? sl.orig "put it onto the battlefield with " then
      if let some ctrStr := dropSuffixCI? afterWith " on it instead of putting it into your graveyard" then
        if let some (.count (.const (.ofNat n)), some k) := parseCounterPhrase? ctrStr then
          return some #[.replacement none (.discardSelfToBattlefieldIfOpponent (some (k, n)))]
  if sl.startsWithLow "if you would draw a card, you " &&
      selfLow.contains "choose land or nonland and reveal cards from the top of your library until you reveal a card of the chosen kind" then
    let opt := selfLow.contains "may instead"
    return some #[.replacement none (.replaceDrawWithRevealUntil .you opt)]
  if let some rest := sl.dropPrefixLow? "if you would draw one or more cards, you draw that many cards plus " then
    if let some nStr := dropSuffixCI? rest " instead" then
      if let some n := parseNatWord? nStr then
        return some #[.replacement none (.extraDraw .you 1 false false n)]
  if let some tapRest := (sl.dropPrefixLow? "if ").bind (fun r => splitFirstCI? r " for mana, it produces ") then
    let (whoPermStr, prodTail) := tapRest
    if let some multPart := dropSuffixCI? prodTail " as much of that mana instead" then
      let whoPerm? : Option (PlayerFilter × Option ObjectPred) :=
        let parsePerm (pStr : String) : Option (Option ObjectPred) :=
          let pl := lower (cleanClause pStr)
          if pl == "a permanent" then some none
          else (parseNounPhrase pStr).map fun np => some np.filter.pred
        if let some pStr := dropPrefixCI? (cleanClause whoPermStr) "you tap " then
          (parsePerm pStr).map (PlayerFilter.you, ·)
        else if let some pStr := dropPrefixCI? (cleanClause whoPermStr) "a player taps " then
          (parsePerm pStr).map (PlayerFilter.any, ·)
        else if let some (wStr, pStr) := splitFirstCI? (cleanClause whoPermStr) " taps " then
          match parsePlayerFilter? wStr, parsePerm pStr with
          | some w, some sp? => some (w, sp?)
          | _, _ => none
        else none
      let factor? : Option Nat :=
        match lower (cleanClause multPart) with
        | "twice" => some 2
        | s => (dropSuffixCI? s " times").bind parseNatWord?
      if let (some (who, sp?), some factor) := (whoPerm?, factor?) then
        return some #[.replacement none (.multiplyTappedMana who factor sp?)]
  -- Ashiok, Wicked Manipulator: `"If you would pay life while your library has at least that many cards in it, exile that many cards from the top of your library instead"`
  if selfLow == "if you would pay life while your library has at least that many cards in it, exile that many cards from the top of your library instead" then
    return some #[.replacement none (.replacePayLifeWithExileTop .you)]
  -- Phial of Galadriel: `"If you would draw a card [while <cond>], [you ]draw N cards instead"`
  if let some rest := sl.dropPrefixLow? "if you would draw a card while " then
    if let some (condStr, drawTail0) := splitFirstCI? rest ", " then
      let drawTail := (dropPrefixCI? drawTail0 "you ").getD drawTail0
      if let some nStr := (dropPrefixCI? drawTail "draw ").bind (fun r => dropSuffixCI? r " cards instead") then
        match parseStaticCondition? condStr, parseNatWord? nStr with
        | some cond, some n =>
          return some #[.replacement (some cond) (.extraDraw .you n false)]
        | _, _ => pure ()
  if let some drawTail0 := sl.dropPrefixLow? "if you would draw a card, " then
    let drawTail := (dropPrefixCI? drawTail0 "you ").getD drawTail0
    if let some nStr := (dropPrefixCI? drawTail "draw ").bind (fun r => dropSuffixCI? r " cards instead") then
      if let some n := parseNatWord? nStr then
        return some #[.replacement none (.extraDraw .you n false)]
  -- Bewitching Leechcraft: `"If this creature would untap during your untap step, remove a <kind> counter from it instead. If you do, untap it"`
  if let some rest := sl.dropPrefixLow? "if " then
    if let some (subjStr, tail) := splitFirstCI? rest " would untap during your untap step, remove " then
      if let some ctrStr := (splitFirstCI? tail " from it instead").map Prod.fst then
        if let some (_, some k) := parseCounterPhrase? ctrStr then
          let subj? : Option StaticSubject :=
            if isSelfObjectPhrase subjStr then some .self
            else (parseNounPhrase subjStr).map fun np => .matching np.filter
          if let some subj := subj? then
            return some #[.replacement none (.untapStepRemoveCounterInstead subj k)]
  if sl.low == "if you would draw a card while your library has no cards in it, you win the game instead" then
    return some #[.replacement none (.winOnEmptyLibraryDraw .you)]
  if sl.low == "if you would draw a card while your library has no cards in it, skip that draw instead" then
    return some #[.replacement none (.skipEmptyLibraryDraw .you)]
  -- Bubble Smuggler / Crowd-Control Warden: `"As this creature [enters or ]is turned face up, put <N/X> <kind> counter(s) on it[, where X is <val>]"`
  for (pfx, alsoEnters) in #[
      ("as this creature enters or is turned face up, put ", true),
      ("as this permanent enters or is turned face up, put ", true),
      ("as this creature is turned face up, put ", false),
      ("as this permanent is turned face up, put ", false)
    ] do
    if let some rest0 := sl.dropPrefixLow? pfx then
      let (ctrPart, whereVal?) : String × Option ValueExpr :=
        match splitFirstCI? rest0 " on it, where x is " with
        | some (lhs, rhs) => (lhs, parseValueExpr rhs)
        | none =>
          match dropSuffixCI? rest0 " on it" with
          | some lhs => (lhs, none)
          | none => ("", none)
      if !ctrPart.isEmpty then
        let cLow := lower (cleanClause ctrPart)
        if let some xRest := dropPrefixCI? cLow "x " then
          if let some val := whereVal? then
            let ws := (splitWords xRest).toList
            match CounterKind.ofPrefix ws with
            | some (k, _) =>
              return some #[.replacement none (.asTurnedFaceUpWithCounters k val alsoEnters)]
            | none => pure ()
        else
          match parseFlexCounterCount? ctrPart with
          | some (val, some k) =>
            return some #[.replacement none (.asTurnedFaceUpWithCounters k val alsoEnters)]
          | _ => pure ()
  if let some scopeStr := sl.dropSuffixLow? " enter untapped" then
    if let some np := parseNounPhrase scopeStr then
      return some #[.replacement none (.entersUntapped np.filter)]
  if let some scopeStr :=
      (sl.dropSuffixLow? " enter the battlefield transformed").orElse fun _ =>
      (sl.dropSuffixLow? " enter the battlefield converted").orElse fun _ =>
      (sl.dropSuffixLow? " enter transformed").orElse fun _ =>
      sl.dropSuffixLow? " enter converted" then
    if !isSelfObjectPhrase scopeStr then
      if let some np := parseNounPhrase scopeStr then
        return some #[.replacement none (.entersBackFaceUp (.matching np.filter))]
  if let some scopeStr := sl.dropSuffixLow? " enter tapped" then
    if !isSelfObjectPhrase scopeStr then
      let scSl := LowerSlice.of scopeStr
      if let some preOpp := scSl.dropSuffixLow? " your opponents control" then
        if let some (lhs, rhs) := splitFirstCI? preOpp " and " then
          match parseNounPhrase lhs, parseNounPhrase rhs with
          | some np1, some np2 =>
            return some #[.replacement none (.entersTapped (.matching {
              zones := .battlefield
              pred := .all #[.any #[np1.filter.pred, np2.filter.pred], .controlledBy .opponent]
            }))]
          | _, _ => pure ()
      if let some np := parseNounPhrase scopeStr then
        return some #[.replacement none (.entersTapped (.matching np.filter))]
  return none

@[noinline] private def parseIfEtbDestroyCounterReplStatic? (sl : LowerSlice) :
    Option (Array StaticAbility) := Id.run do
  if let some rest := sl.dropPrefixLow? "if " then
    if let some (subjStr, _) := splitFirstCI? rest " would explore, instead it explores, then it explores again" then
      let subj? : Option StaticSubject :=
        if isSelfObjectPhrase subjStr then some .self
        else (parseNounPhrase subjStr).map fun np => .matching np.filter
      if let some subj := subj? then
        return some #[.replacement none (.replaceExploreDouble subj)]
    if let some (subjStr, afterScry) := splitFirstCI? rest " would explore, instead you scry " then
      if let some (nStr, tail) := splitFirstCI? afterScry ", then " then
        if (lower tail).endsWith " explores" then
          let subj? : Option StaticSubject :=
            if isSelfObjectPhrase subjStr then some .self
            else (parseNounPhrase subjStr).map fun np => .matching np.filter
          match subj?, parseNatWord? nStr with
          | some subj, some n =>
            return some #[.replacement none (.replaceExploreScry subj n)]
          | _, _ => pure ()
    if let some (subjStr, afterDmg) := splitFirstCI? rest " would be dealt damage, prevent that damage and put that many " then
      if let some kindStr := dropSuffixCI? afterDmg " counters on it" then
        let kWords := (splitWordsRaw kindStr).toList.map lower
        let subj? : Option StaticSubject :=
          if isSelfObjectPhrase subjStr then some .self
          else if lower subjStr == "equipped creature" then some (.matching ObjectFilter.equippedCreature)
          else if lower subjStr == "enchanted creature" then some (.matching ObjectFilter.enchantedCreature)
          else (parseNounPhrase subjStr).map fun np => .matching np.filter
        match subj?, CounterKind.ofPrefix kWords with
        | some subj, some (k, consumed) =>
          if consumed == kWords.length then
            return some #[.replacement none (.preventDamage subj none none false none (some k))]
        | _, _ => pure ()
    if let some restDmgTo := dropPrefixCI? rest "damage would be dealt to " then
      if let some (subjStr, afterWhile) := splitFirstCI? restDmgTo " while it has " then
        if let some (ctrCondStr, afterPrev) := splitFirstCI? afterWhile " on it, prevent that damage, remove that many " then
          if let some (_, giveTail) := splitFirstCI? afterPrev ", then give each player " then
            let subj? : Option StaticSubject :=
              if isSelfObjectPhrase subjStr then some .self
              else if lower subjStr == "equipped creature" then some (.matching ObjectFilter.equippedCreature)
              else if lower subjStr == "enchanted creature" then some (.matching ObjectFilter.enchantedCreature)
              else (parseNounPhrase subjStr).map fun np => .matching np.filter
            let gk? : Option CounterKind :=
              match splitFirstCI? giveTail " for each " with
              | some (gPart, _) => (parseCounterPhrase? gPart).bind Prod.snd
              | none => none
            if let (some subj, some (_, some rk), some gk) := (subj?, parseCounterPhrase? ctrCondStr, gk?) then
              return some #[.replacement none (.preventDamage subj none none false none none false false (some rk) false (some gk))]
        if let some (ctrCondStr, afterPrev) := splitFirstCI? afterWhile " on it, prevent that damage and remove " then
          let subj? : Option StaticSubject :=
            if isSelfObjectPhrase subjStr then some .self
            else if lower subjStr == "equipped creature" then some (.matching ObjectFilter.equippedCreature)
            else if lower subjStr == "enchanted creature" then some (.matching ObjectFilter.enchantedCreature)
            else (parseNounPhrase subjStr).map fun np => .matching np.filter
          if let (some subj, some (_, some k)) := (subj?, parseCounterPhrase? ctrCondStr) then
            let _ := afterPrev
            return some #[.replacement none (.preventDamage subj none none false none none false false (some k))]
      if let some (subjStr, afterPrev) := splitFirstCI? restDmgTo ", prevent that damage and put that many " then
        let kindStr? :=
          (dropSuffixCI? afterPrev " counters on it").orElse fun _ =>
          (dropSuffixCI? afterPrev " counters on him").orElse fun _ =>
          (dropSuffixCI? afterPrev " counters on her").orElse fun _ =>
          dropSuffixCI? afterPrev " counters on them"
        if let some kindStr := kindStr? then
          let kWords := (splitWordsRaw kindStr).toList.map lower
          let subj? : Option StaticSubject :=
            if isSelfObjectPhrase subjStr then some .self
            else if lower subjStr == "equipped creature" then some (.matching ObjectFilter.equippedCreature)
            else if lower subjStr == "enchanted creature" then some (.matching ObjectFilter.enchantedCreature)
            else (parseNounPhrase subjStr).map fun np => .matching np.filter
          match subj?, CounterKind.ofPrefix kWords with
          | some subj, some (k, consumed) =>
            if consumed == kWords.length then
              return some #[.replacement none (.preventDamage subj none none false none (some k))]
          | _, _ => pure ()
      if let some (fromStr, toTail) := (splitFirstCI? restDmgTo ", it's dealt to ").orElse
          (fun _ => splitFirstCI? restDmgTo ", it is dealt to ") then
        if let some toStr := dropSuffixCI? toTail " instead" then
          let fromRec? : Option RecipientFilter :=
            if lower fromStr == "you" then some (.player .you)
            else if let some (pStr, oStr) := (splitFirstCI? fromStr " and ").orElse (fun _ => splitFirstCI? fromStr " or ") then
              match parsePlayerFilter? pStr, parseNounPhrase oStr with
              | some pf, some np => some (.playerOrObject pf np.filter)
              | _, _ => none
            else (parsePlayerFilter? fromStr).map RecipientFilter.player
          let toObj? : Option ObjectExpr :=
            if lower toStr == "enchanted creature" || lower toStr == "enchanted permanent" ||
                lower toStr == "equipped creature" || lower toStr == "fortified land" then
              some .attachedHost
            else if isSelfObjectPhrase toStr then some .this
            else none
          match fromRec?, toObj? with
          | some fr, some toO => return some #[.replacement none (.redirectDamage fr toO)]
          | _, _ => pure ()
      if let some (subjStr, afterPrev) := splitFirstCI? restDmgTo ", prevent that damage. put " then
        if let some (ctrPart, _) := splitFirstCI? afterPrev " on that " then
          let subj? : Option StaticSubject :=
            if isSelfObjectPhrase subjStr then some .self
            else (parseNounPhrase subjStr).map fun np => .matching np.filter
          match subj?, parseCounterPhrase? ctrPart with
          | some subj, some (_, some k) =>
            return some #[.replacement none (.preventDamage subj none none false none (some k))]
          | _, _ => pure ()
    if let some (scopeStr, condTail) := splitFirstCI? rest " would enter while " then
      if let some condStr := dropSuffixCI? condTail ", instead it enters tapped and attacking" then
        match parseNounPhrase scopeStr, parseCondition condStr with
        | some np, some c =>
          return some #[.replacement (some c) (.entersTappedAndAttacking np.filter)]
        | _, _ => pure ()
    if let some (scopeStr, tail) := splitFirstCI? rest " would be destroyed, instead remove all " then
      let lowScope := lower (cleanClause scopeStr)
      let lowTail := lower (stripTrailingPeriod (cleanClause tail))
      if lowScope == "enchanted permanent" &&
          (lowTail == "damage marked on it and destroy this aura" ||
           lowTail == "damage marked on it and destroy this permanent" ||
           lowTail == "damage from it and destroy this aura" ||
           lowTail == "damage from it and destroy this permanent") then
        return some #[.replacement none .umbraArmor]
      if let some (kindStr, _) := splitFirstCI? tail " counters from it" then
        let kWords := (splitWordsRaw kindStr).toList.map lower
        match parseNounPhrase scopeStr, CounterKind.ofPrefix kWords with
        | some np, some (k, consumed) =>
          if consumed == kWords.length then
            return some #[.replacement none (.saveFromDestroyRemoveCounters np.filter k)]
        | _, _ => pure ()
    if let some (whoStr, tailEx) := splitFirstCI? rest " would begin an extra turn, " then
      let tLow := lower tailEx
      if tLow == "that player skips that turn instead" || tLow == "you skip that turn instead" ||
          tLow == "they skip that turn instead" then
        let who? : Option PlayerFilter :=
          match lower whoStr with
          | "an opponent" | "opponent" => some .opponent
          | "you" => some .you
          | "a player" | "any player" => some .any
          | _ => parsePlayerFilter? whoStr
        if let some who := who? then
          return some #[.replacement none (.skipExtraTurn who)]
    if let some (whoStr, tailProlif) := splitFirstCI? rest " would proliferate, " then
      let tLow := lower tailProlif
      let factor? : Option Nat :=
        if tLow == "proliferate twice instead" || tLow == "they proliferate twice instead" ||
            tLow == "you proliferate twice instead" then some 2
        else if let some pre := dropSuffixCI? tailProlif " times instead" then
          let numWord := (pre.splitOn " ").getLastD ""
          parseNatWord? numWord
        else none
      let who? : Option PlayerFilter :=
        match lower whoStr with
        | "you" => some .you
        | "an opponent" | "opponent" => some .opponent
        | "a player" | "any player" => some .any
        | _ => parsePlayerFilter? whoStr
      if let (some who, some factor) := (who?, factor?) then
        return some #[.replacement none (.modifyProliferate who factor)]
    if let some (whoStr, tailLearn) := splitFirstCI? rest " would learn, " then
      let tLow := lower (cleanClause tailLearn)
      let opt? : Option Bool :=
        if tLow == "you may instead return this card to the battlefield" ||
            tLow == "you may instead return this creature to the battlefield" ||
            tLow == "you may instead return it to the battlefield" ||
            tLow == "they may instead return this card to the battlefield" ||
            tLow == "they may instead return it to the battlefield" ||
            tLow == "that player may instead return this card to the battlefield" ||
            tLow == "that player may instead return it to the battlefield" then
          some true
        else if tLow == "instead return this card to the battlefield" ||
            tLow == "instead return this creature to the battlefield" ||
            tLow == "instead return it to the battlefield" ||
            tLow == "return this card to the battlefield instead" ||
            tLow == "return it to the battlefield instead" then
          some false
        else none
      let who? : Option PlayerFilter :=
        match lower whoStr with
        | "you" => some .you
        | "an opponent" | "opponent" => some .opponent
        | "a player" | "any player" => some .any
        | _ => parsePlayerFilter? whoStr
      if let (some who, some optional) := (who?, opt?) then
        return some #[.replacement none (.replaceLearnReturnSelf who optional)]
    if let some (preOn, afterOn) := splitFirstCI? rest " counters on " then
      let preLow := lower preOn
      let afterLow := lower afterOn
      if preLow.startsWith "an effect would put one or more" && afterLow.contains "twice that many" then
        if let some (scopeStr, _) := splitFirstCI? afterOn ", it puts twice that many" then
          let kindStr := ((dropPrefixCI? preOn "an effect would put one or more ").orElse fun _ =>
            dropPrefixCI? preOn "an effect would put one or more") |>.getD "" |>.trimAscii.copy
          let kOpt? : Option (Option CounterKind) :=
            if kindStr.isEmpty then some none
            else
              let kWords := (splitWordsRaw kindStr).toList.map lower
              match CounterKind.ofPrefix kWords with
              | some (k, consumed) => if consumed == kWords.length then some (some k) else none
              | none => none
          if lower (cleanClause scopeStr) == "a permanent or player" || lower (cleanClause scopeStr) == "a permanent or a player" then
            if let some k? := kOpt? then
              return some #[.replacement none (.modifyCountersPut { zones := .battlefield, pred := .anyObject } k? none 0 2 true (includePlayers := true))]
          match parseNounPhrase scopeStr, kOpt? with
          | some np, some k? =>
            return some #[.replacement none (.modifyCountersPut np.filter k? none 0 2 true)]
          | _, _ => pure ()
      let isYouWould := preLow.startsWith "you would put one or more"
      if isYouWould && (afterLow.contains "twice that many" || afterLow.contains "that many plus one") then
        let isPlusOne := afterLow.contains "that many plus one"
        let splitRes? :=
          if isPlusOne then splitFirstCI? afterOn ", put that many plus one"
          else splitFirstCI? afterOn ", put twice that many"
        if let some (scopeStr, _) := splitRes? then
          let kindStr := ((dropPrefixCI? preOn "you would put one or more ").orElse fun _ =>
            dropPrefixCI? preOn "you would put one or more") |>.getD "" |>.trimAscii.copy
          let kOpt? : Option (Option CounterKind) :=
            if kindStr.isEmpty then some none
            else
              let kWords := (splitWordsRaw kindStr).toList.map lower
              match CounterKind.ofPrefix kWords with
              | some (k, consumed) => if consumed == kWords.length then some (some k) else none
              | none => none
          let (addAmt, multAmt) : Nat × Nat := if isPlusOne then (1, 1) else (0, 2)
          if lower (cleanClause scopeStr) == "a permanent or player" || lower (cleanClause scopeStr) == "a permanent or a player" then
            if let some k? := kOpt? then
              return some #[.replacement none (.modifyCountersPut { zones := .battlefield, pred := .anyObject } k? (some .you) addAmt multAmt (includePlayers := true))]
          match parseNounPhrase scopeStr, kOpt? with
          | some np, some k? =>
            return some #[.replacement none (.modifyCountersPut np.filter k? (some .you) addAmt multAmt)]
          | _, _ => pure ()
    if let some (prePut, afterPut) := splitFirstCI? rest " would be put on " then
      let preLow := lower prePut
      if preLow.startsWith "one or more" && preLow.endsWith "counters" then
        let kindStr0 := ((dropPrefixCI? prePut "one or more ").orElse fun _ =>
          dropPrefixCI? prePut "one or more") |>.getD ""
        let kindStr := ((dropSuffixCI? kindStr0 " counters").orElse fun _ =>
          dropSuffixCI? kindStr0 "counters") |>.getD "" |>.trimAscii.copy
        let kOpt? : Option (Option CounterKind) :=
          if kindStr.isEmpty then some none
          else
            let kWords := (splitWordsRaw kindStr).toList.map lower
            match CounterKind.ofPrefix kWords with
            | some (k, consumed) => if consumed == kWords.length then some (some k) else none
            | none => none
        let splitScopeRhs? : Option (String × String) :=
          (splitFirstCI? afterPut ", that many ").map (fun (s, r) => (s, "that many " ++ r))
          |>.orElse (fun _ => (splitFirstCI? afterPut ", twice ").map (fun (s, r) => (s, "twice " ++ r)))
          |>.orElse (fun _ => splitLastCI? afterPut ", ")
        if let some (scopeStr, rhsStr) := splitScopeRhs? then
          let rLow := lower rhsStr
          let sc? : Option ObjectFilter :=
            if isSelfObjectPhrase scopeStr then some StaticAbility.scopeSelf
            else (parseNounPhrase scopeStr).map (·.filter)
          match sc?, kOpt? with
          | some sc, some k? =>
            if rLow.contains "twice that many" then
              return some #[.replacement none (.modifyCountersPut sc k? none 0 2)]
            else if rLow.contains "that many plus one" then
              return some #[.replacement none (.modifyCountersPut sc k? none 1 1)]
          | _, _ => pure ()
  return none

private def parseIfReplacementStatic? (sl : LowerSlice) : Option (Array StaticAbility) :=
  (parseIfLifeMillDamageReplStatic? sl).orElse fun _ =>
  (parseIfZoneDrawReplStatic? sl).orElse fun _ =>
  parseIfEtbDestroyCounterReplStatic? sl

@[noinline] private def parseEtbTappedAndPreventStatic? (cleaned : String) (sl : LowerSlice) (cardName : String) :
    Option (Array StaticAbility) := Id.run do
  let selfLow := sl.low
  if let some restRedir := sl.dropPrefixLow? "all damage that would be dealt to " then
    if let some (fromStr, toTail) := splitFirstCI? restRedir " is dealt to " then
      if let some toStr := dropSuffixCI? toTail " instead" then
        let fromRec? : Option RecipientFilter :=
          if lower fromStr == "you" then some (.player .you)
          else if let some (pStr, oStr) := (splitFirstCI? fromStr " and ").orElse (fun _ => splitFirstCI? fromStr " or ") then
            match parsePlayerFilter? pStr, parseNounPhrase oStr with
            | some pf, some np => some (.playerOrObject pf np.filter)
            | _, _ => none
          else (parsePlayerFilter? fromStr).map RecipientFilter.player
        let toObj? : Option ObjectExpr :=
          if lower toStr == "enchanted creature" || lower toStr == "enchanted permanent" || lower toStr == "equipped creature" then
            some .attachedHost
          else if isSelfObjectPhrase toStr then some .this
          else none
        match fromRec?, toObj? with
        | some fr, some toO => return some #[.replacement none (.redirectDamage fr toO)]
        | _, _ => pure ()
  if selfLow.contains "choose a basic land type" && selfLow.contains "enters tapped" &&
      selfLow.contains " life" && (selfLow.contains "you may pay " || selfLow.contains "unless you pay ") then
    let afterPay? :=
      (splitFirstCI? selfLow "you may pay ").map Prod.snd
      |>.orElse fun _ => (splitFirstCI? selfLow "unless you pay ").map Prod.snd
    if let some afterPay := afterPay? then
      let digits := (afterPay.takeWhile Char.isDigit).copy
      if let some n := digits.toNat? then
        return some #[.replacement none (.all #[.asEntersChoose .basicLandType, .entersTappedUnlessPay (CostSpec.ofItem (.payLife (.const n)))])]
  if selfLow.contains "enters tapped" && selfLow.contains " life" && !selfLow.contains "choose " &&
      (selfLow.contains "you may pay " || selfLow.contains "unless you pay ") then
    let afterPay? :=
      (splitFirstCI? selfLow "you may pay ").map Prod.snd
      |>.orElse fun _ => (splitFirstCI? selfLow "unless you pay ").map Prod.snd
    if let some afterPay := afterPay? then
      let digits := (afterPay.takeWhile Char.isDigit).copy
      if let some n := digits.toNat? then
        return some #[StaticAbility.entersTappedUnlessPayLife n]
  if selfLow.contains "you may behold " && selfLow.contains "if you don't" && selfLow.contains "enters tapped" then
    if let some (_, afterBehold) := splitFirstCI? cleaned "you may behold " then
      let head := (afterBehold.splitOn ".").headD afterBehold |>.trimAscii.copy
      let word := (dropPrefixCI? head "an ").orElse (fun _ => dropPrefixCI? head "a ") |>.getD head
      if let some sub := CardSubtype.ofOracle? word then
        return some #[StaticAbility.entersTappedUnlessBehold sub]
  if selfLow.contains "you may reveal " && selfLow.contains "from your hand" &&
      selfLow.contains "enters tapped" then
    if selfLow.contains "if you don't" then
      if let some (_, afterRev) := splitFirstCI? cleaned "you may reveal " then
        let head := (afterRev.splitOn ".").headD afterRev |>.trimAscii.copy
        if let some ci := parseCostItem ("reveal " ++ head) then
          return some #[.replacement none (.entersTappedUnlessPay (CostSpec.ofItem ci))]
    else if let some (_, afterOr) := splitFirstCI? cleaned " this way or " then
      if let some (_, afterRev) := splitFirstCI? cleaned "you may reveal " then
        let head := (afterRev.splitOn ".").headD afterRev |>.trimAscii.copy
        if let (some ci, some cond) := (parseCostItem ("reveal " ++ head), parseStaticCondition? afterOr cardName) then
          return some #[.replacement none (.entersTappedUnlessPay (CostSpec.ofItem ci) (some cond))]
  if let some (head, unlessRev) := sl.splitFirstLow? " enters tapped unless you reveal " false then
    if isSelfObjectPhrase head then
      if let some ci := parseCostItem ("reveal " ++ unlessRev) then
        return some #[.replacement none (.entersTappedUnlessPay (CostSpec.ofItem ci))]
  if let some (head, unlessStr) := sl.splitFirstLow? " enters tapped unless " false then
    if isSelfObjectPhrase head then
      if let some cond := parseStaticCondition? unlessStr cardName then
        return some #[StaticAbility.entersTappedUnless cond]
  if let some head := sl.dropSuffixLow? " enters tapped and doesn't untap during your untap step" then
    if isSelfObjectPhrase head then
      return some #[StaticAbility.entersTapped, .ruleModifying none (.game (.doesntUntapDuringUntapStep .self none))]
  if let some head := sl.dropSuffixLow? " enters under the control of an opponent of your choice" then
    if isSelfObjectPhrase head then
      return some #[.replacement none .entersUnderChosenOpponentControl]
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (condStr, entRest) := splitFirstCI? ifRest ", " then
      if let some head := dropSuffixCI? entRest " enters tapped" then
        if isSelfObjectPhrase head then
          if let some cond := parseStaticCondition? condStr cardName then
            return some #[.replacement (some cond) (.entersTapped .self none)]
  if let some (head, ifStr) := sl.splitFirstLow? " enters tapped if " false then
    if isSelfObjectPhrase head then
      if let some cond := parseStaticCondition? ifStr cardName then
        return some #[.replacement (some cond) (.entersTapped .self none)]
  if let some head := sl.dropSuffixLow? " enters tapped" then
    if isSelfObjectPhrase head then
      return some #[StaticAbility.entersTapped]
  if let some afterMay := (sl.dropPrefixLow? "you may have this land enter tapped. if you do, you get ").orElse
      (fun _ => sl.dropPrefixLow? "you may have this permanent enter tapped. if you do, you get ") then
    if let some (k, .const n) := parseCounterSpec? afterMay then
      if n > 0 then
        return some #[.replacement none (.mayEnterTappedGetCounters k n.toNat)]
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (condStr, entRest) := splitFirstCI? ifRest ", " then
      if let some head :=
          (dropSuffixCI? entRest " enters the battlefield transformed").orElse fun _ =>
          (dropSuffixCI? entRest " enters the battlefield converted").orElse fun _ =>
          (dropSuffixCI? entRest " enters transformed").orElse fun _ =>
          dropSuffixCI? entRest " enters converted" then
        if isSelfObjectPhrase head then
          if let some cond := parseStaticCondition? condStr cardName then
            return some #[.replacement (some cond) (.entersBackFaceUp .self)]
  if let some (head, ifStr) :=
      (sl.splitFirstLow? " enters the battlefield transformed if " false).orElse fun _ =>
      (sl.splitFirstLow? " enters the battlefield converted if " false).orElse fun _ =>
      (sl.splitFirstLow? " enters transformed if " false).orElse fun _ =>
      sl.splitFirstLow? " enters converted if " false then
    if isSelfObjectPhrase head then
      if let some cond := parseStaticCondition? ifStr cardName then
        return some #[.replacement (some cond) (.entersBackFaceUp .self)]
  if let some head :=
      (sl.dropSuffixLow? " enters the battlefield transformed").orElse fun _ =>
      (sl.dropSuffixLow? " enters the battlefield converted").orElse fun _ =>
      (sl.dropSuffixLow? " enters transformed").orElse fun _ =>
      sl.dropSuffixLow? " enters converted" then
    if isSelfObjectPhrase head then
      return some #[StaticAbility.entersBackFaceUp]
  if let some head := sl.dropSuffixLow? " enters prepared" then
    if isSelfObjectPhrase head then
      return some #[StaticAbility.entersPrepared]
  if selfLow.contains "enters with a hope counter" && selfLow.contains "for each creature you control" then
    return some #[StaticAbility.entersWithHopePerCreature]
  if selfLow.contains "additional +1/+1 counters" && selfLow.contains "toughness" then
    return some #[StaticAbility.othersEnterWithPlusOneEqualToughness]
  if let some rest := sl.dropPrefixLow? "prevent all combat damage that would be dealt to and dealt by " then
    if isSelfObjectPhrase rest then
      return some #[.replacement none (.all #[
        .preventDamage .self none none true,
        .preventDamage (.matching { zones := .battlefield, pred := .anyObject }) none (some (.sameAs .this)) true,
        .preventDamageToPlayer .any none true (some (.sameAs .this))
      ])]
  if let some rest := sl.dropPrefixLow? "prevent all noncombat damage that would be dealt to " then
    if let some (subjStr, byStr) := splitFirstCI? rest " by " then
      let subj? : Option StaticSubject :=
        if isSelfObjectPhrase subjStr then some .self
        else (parseNounPhrase subjStr).map fun np => .matching np.filter
      if let (some subj, some np) := (subj?, parseNounPhrase byStr) then
        return some #[.replacement none (.preventDamage subj none (some np.filter.pred) false none none false false none true)]
    else
      if let some objStr := dropPrefixCI? rest "you and " then
        if let some np := parseNounPhrase objStr then
          return some #[.replacement none (.all #[
            .preventDamageToPlayer .you none false none none false none false false false true,
            .preventDamage (.matching np.filter) none none false none none false false none true
          ])]
      let subj? : Option StaticSubject :=
        if isSelfObjectPhrase rest then some .self
        else (parseNounPhrase rest).map fun np => .matching np.filter
      if let some subj := subj? then
        return some #[.replacement none (.preventDamage subj none none false none none false false none true)]
  if let some rest := sl.dropPrefixLow? "prevent all combat damage that would be dealt by " then
    if let some np := parseNounPhrase rest then
      return some #[.replacement none (.preventDamageFrom np.filter.pred true)]
  if let some rest := sl.dropPrefixLow? "prevent all damage that would be dealt by " then
    if let some np := parseNounPhrase rest then
      return some #[.replacement none (.preventDamageFrom np.filter.pred false)]
  if let some rest := sl.dropPrefixLow? "prevent all combat damage that would be dealt to " then
    if let some (subjStr, byStr) := splitFirstCI? rest " by " then
      let subj? : Option StaticSubject :=
        if isSelfObjectPhrase subjStr then some .self
        else (parseNounPhrase subjStr).map fun np => .matching np.filter
      if let (some subj, some np) := (subj?, parseNounPhrase byStr) then
        return some #[.replacement none (.preventDamage subj none (some np.filter.pred) true)]
    else
      let subj? : Option StaticSubject :=
        if isSelfObjectPhrase rest then some .self
        else (parseNounPhrase rest).map fun np => .matching np.filter
      if let some subj := subj? then
        return some #[.replacement none (.preventDamage subj none none true)]
  if let some rest := sl.dropPrefixLow? "you may look at an additional " then
    if let some nStr := (dropSuffixCI? rest " cards each time you surveil").orElse
        (fun _ => dropSuffixCI? rest " card each time you surveil") then
      if let some n := parseNatWord? nStr then
        return some #[.replacement none (.extraSurveil .you n)]
  if sl.startsWithLow "the first time you would create one or more tokens during each of your turns, you may instead choose " &&
      selfLow.contains " and create that many tokens that are copies of that creature" then
    if let some rest := sl.dropPrefixLow? "the first time you would create one or more tokens during each of your turns, you may instead choose " then
      if let some (chStr, _) := splitFirstCI? rest " and create that many tokens that are copies of that creature" then
        if (parseNounPhrase chStr).isSome then
          let exclSelf := (lower chStr).contains "other than"
          return some #[.replacement none (.replaceTokensWithChosenCreatureCopy .you exclSelf true true)]
  if let some rest0 := sl.dropPrefixLow? "prevent all damage that would be dealt to " then
    let (rest, cond?) : String × Option Condition :=
      match dropSuffixCI? rest0 " during your turn" with
      | some pre => (pre, some .isYourTurn)
      | none => (rest0, none)
    if let some (subjStr, byStr) := splitFirstCI? rest " by " then
      let subj? : Option StaticSubject :=
        if isSelfObjectPhrase subjStr then some .self
        else (parseNounPhrase subjStr).map fun np => .matching np.filter
      if let (some subj, some np) := (subj?, parseNounPhrase byStr) then
        return some #[.replacement cond? (.preventDamage subj none (some np.filter.pred))]
    else
      let subj? : Option StaticSubject :=
        if isSelfObjectPhrase rest then some .self
        else (parseNounPhrase rest).map fun np => .matching np.filter
      if let some subj := subj? then
        return some #[.replacement cond? (.preventDamage subj none none false)]
  return none

@[noinline] private partial def parseEtbCountersAndAsEntersStatic? (sl : LowerSlice) (cardName : String) :
    Option (Array StaticAbility) := Id.run do
  let selfLow := sl.low
  -- `Blue, Loyal Raptor`: `"For each kind of counter on <self>, each <scope> enters with a counter of that kind on it"`
  if let some afterFor := sl.dropPrefixLow? "for each kind of counter on " then
    if let some (selfPart, afterComma) := splitFirstCI? afterFor ", each " then
      if isSelfObjectPhrase selfPart then
        if let some scopeStr := dropSuffixCI? afterComma " enters with a counter of that kind on it" then
          if let some np := parseNounPhrase scopeStr then
            return some #[.replacement none (.entersWithEachCounterKindOf np.filter)]
  -- `Indominus Rex, Alpha`: `"As <self> enters, discard any number of <pred>. It enters with <a/an> <k0> counter on it if a card discarded this way has <k0>[. The same is true for <k1>, ..., and <kn>]"`
  if let some afterAs := sl.dropPrefixLow? "as " then
    if let some (head, afterDisc) := splitFirstCI? afterAs " enters, discard any number of " then
      if isSelfObjectPhrase head then
        if let some (cardPart, rest1) := splitFirstCI? afterDisc ". " then
          if let some np := parseNounPhrase cardPart then
            let (firstSent, extraPart?) : String × Option String :=
              match splitFirstCI? rest1 ". the same is true for " with
              | some (a, b) => (a, some b)
              | none => (rest1, none)
            let firstClean := cleanClause firstSent
            if let some afterWith := (dropPrefixCI? firstClean "it enters with ").orElse
                (fun _ => dropPrefixCI? firstClean "this permanent enters with ") then
              if let some (ctrPhrase, kw0Str) := splitFirstCI? afterWith " on it if a card discarded this way has " then
                let ws0 := (splitWords ctrPhrase).toList.map lower
                match CounterKind.matchPhrase ws0 with
                | some (1, k0, consumed) =>
                  if consumed == ws0.length && k0.grantedKeyword?.isSome &&
                      lower (cleanClause kw0Str) == k0.oracleName then
                    let lookupKwCtr (name : String) : Option CounterKind :=
                      let low := lower (cleanClause name)
                      (CounterKind.keywordCounters.find? (fun (k, _) => k.oracleName == low)).map Prod.fst
                    let extraKws? : Option (Array CounterKind) :=
                      match extraPart? with
                      | none => some #[]
                      | some extra =>
                        let parts := splitTopLevelList extra
                        let parsed := parts.filterMap lookupKwCtr
                        if parsed.size == parts.size && !parsed.isEmpty then some parsed else none
                    if let some extraKws := extraKws? then
                      let pred := match np.filter.pred with
                        | .all ps => if ps.contains (.isKind .card) then np.filter.pred else ObjectPred.andAll (rankObjectPreds (ps.push (.isKind .card)))
                        | p => if p == .isKind .card then p else ObjectPred.andAll (rankObjectPreds #[p, .isKind .card])
                      return some #[.replacement none (.asEntersDiscardForKeywordCounters pred (#[k0] ++ extraKws))]
                | _ => pure ()
  -- `Mimeoplasm, Revered One`: `"As <self> enters, exile up to X <pred> from your graveyard. It enters with <N> <k> counters on it for each <pred> exiled this way"`
  if let some afterAs := sl.dropPrefixLow? "as " then
    if let some (head, afterEnt) := splitFirstCI? afterAs " enters, exile up to " then
      if isSelfObjectPhrase head then
        if let some (exPart, afterDot) := splitFirstCI? afterEnt ". " then
          if let some preGy := dropSuffixCI? exPart " from your graveyard" then
            let ws := splitWordsRaw preGy
            if hws : ws.size >= 2 then
              if let some maxV := parseCountVal? ws[0] then
                let predStr := String.intercalate " " (ws.extract 1 ws.size).toList
                if let some np := parseNounPhrase predStr then
                  let afterDotClean := cleanClause afterDot
                  if let some afterWith := (dropPrefixCI? afterDotClean "it enters with ").orElse
                      (fun _ => dropPrefixCI? afterDotClean "this permanent enters with ") then
                    if let some (ctrPart, _) := splitFirstCI? afterWith " on it for each " then
                      if let some (.const n, some kind) := parseFlexCounterCount? ctrPart then
                        let pred := match np.filter.pred with
                          | .all ps => if ps.contains (.isKind .card) then np.filter.pred else ObjectPred.andAll (rankObjectPreds (ps.push (.isKind .card)))
                          | p => if p == .isKind .card then p else ObjectPred.andAll (rankObjectPreds #[p, .isKind .card])
                        return some #[.replacement none (.entersExilingCardsForCounters .yourGraveyard pred maxV kind n.toNat true)]
  -- `Thunderous Velocipede`: `"Each other Vehicle and creature you control enters with <c1> on it if its mana value is N or less. Otherwise, it enters with <c2> on it"`
  if let some (s1, s2) := sl.splitFirstLow? ". otherwise, it enters with " false then
    if let some (scopeAndCtr, mvCond) := splitFirstCI? s1 " on it if its mana value is " then
      if let some (scopeStr, ctr1Str0) := splitFirstCI? scopeAndCtr " enters with " then
        if let some nStr := dropSuffixCI? mvCond " or less" then
          if let some n := parseNatWord? nStr then
            let normAdd (raw : String) : Bool × String :=
              let r := (dropSuffixCI? raw " on it").getD raw
              let isAdd := (lower r).contains "additional "
              let cleaned := (dropPrefixCI? r "an additional ").map ("a " ++ ·)
                |>.orElse (fun _ =>
                  match splitFirstCI? r " additional " with
                  | some (ns, rest) => some (ns ++ " " ++ rest)
                  | none => none)
                |>.getD r
              (isAdd, cleaned)
            let (isAdd1, ctr1Str) := normAdd ctr1Str0
            let (isAdd2, ctr2Str) := normAdd s2
            let scopeStrNorm := scopeStr.replace "Vehicle and creature" "Vehicle or creature"
            match parseNounPhrase scopeStrNorm, parseFlexCounterCount? ctr1Str, parseFlexCounterCount? ctr2Str with
            | some np, some (v1, some k1), some (v2, some k2) =>
              let flat := match np.filter.pred with | .all ps => ps | p => #[p]
              let pLe := ObjectPred.andAll (rankObjectPreds (flat.push (.stat .manaValue .le (.const (Int.ofNat n)) false)))
              let pGe := ObjectPred.andAll (rankObjectPreds (flat.push (.stat .manaValue .ge (.const (Int.ofNat (n + 1))) false)))
              return some #[
                .replacement none (.entersWithCounters (.matching { np.filter with pred := pLe }) k1 v1 isAdd1),
                .replacement none (.entersWithCounters (.matching { np.filter with pred := pGe }) k2 v2 isAdd2)
              ]
            | _, _, _ => pure ()
  if selfLow == "each creature card you cast from exile enters with an additional +1/+1 counter on it" ||
      selfLow == "creatures you control that were cast from exile enter with an additional +1/+1 counter on them" ||
      selfLow == "creatures you control that was cast from exile enter with an additional +1/+1 counter on them" then
    let sc : ObjectFilter := { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you, .castFrom .exile] }
    return some #[.replacement none (.entersWithCounters (.matching sc) .plusOnePlusOne (.const 1) true)]
  -- `Rescuer Sphinx`: `"As this creature enters, you may return a <flt> to its owner's hand. If you do, this creature enters with <cnt> on it"`
  if let some afterAs := sl.dropPrefixLow? "as " then
    if let some (head, afterEnt) := splitFirstCI? afterAs " enters, you may return " then
      if isSelfObjectPhrase head then
        if let some (fltStr, afterHand) := splitFirstCI? afterEnt " to its owner's hand. if you do, " then
          if let some (head2, afterWith) := splitFirstCI? afterHand " enters with " then
            if isSelfObjectPhrase head2 || lower head2 == "it" then
              let ctrStr := (dropSuffixCI? afterWith " on it").getD afterWith
              match parseNounPhrase fltStr, parseFlexCounterCount? ctrStr with
              | some np, some (cntVal, some kind) =>
                return some #[.replacement none (.asEntersMayBounceForCounters np.filter kind cntVal)]
              | _, _ => pure ()
  -- `Master Biomancer` (Gatherer combined & canonical split forms):
  -- `"Each other creature you control enters with a number of additional +1/+1 counters on it equal to this creature's power and as a Mutant in addition to its other types"`
  -- `"Each other creature you control enters as a Mutant in addition to its other types"`
  if let some (scopeStr, asTail) := (sl.splitFirstLow? " enters as " false).orElse
      (fun _ => sl.splitFirstLow? " enter as " false) then
    if !isSelfObjectPhrase scopeStr then
      if let some subRaw0 := (dropSuffixCI? asTail " in addition to its other types").orElse
          (fun _ => dropSuffixCI? asTail " in addition to their other types") then
        let subRaw := ((dropPrefixCI? subRaw0 "an ").orElse fun _ => dropPrefixCI? subRaw0 "a ") |>.getD subRaw0
        let subWords := splitWordsRaw subRaw |>.filter (fun w => lower w != "and")
        let subs := subWords.filterMap CardSubtype.ofOracle?
        if !subs.isEmpty && subs.size == subWords.size then
          if let some np := parseNounPhrase scopeStr then
            return some #[.replacement none (.entersWithAddedSubtypes np.filter subs)]
  if let some (scopeStr, afterWith) := (sl.splitFirstLow? " enter with " false).orElse
      (fun _ => sl.splitFirstLow? " enters with " false) then
    if !isSelfObjectPhrase scopeStr then
      let (afterWithMain, addedSubs?) : String × Option (Array CardSubtype) :=
        match splitFirstCI? afterWith " and as " with
        | some (lhs, rhs) =>
          match (dropSuffixCI? rhs " in addition to its other types").orElse
              (fun _ => dropSuffixCI? rhs " in addition to their other types") with
          | some subRaw0 =>
            let subRaw := ((dropPrefixCI? subRaw0 "an ").orElse fun _ => dropPrefixCI? subRaw0 "a ") |>.getD subRaw0
            let subWords := splitWordsRaw subRaw |>.filter (fun w => lower w != "and")
            let subs := subWords.filterMap CardSubtype.ofOracle?
            if !subs.isEmpty && subs.size == subWords.size then (lhs, some subs)
            else (afterWith, none)
          | none => (afterWith, none)
        | none => (afterWith, none)
      let mkMasterResult (sc : ObjectFilter) (kind : CounterKind) (val : ValueExpr) (isAdd : Bool) : Array StaticAbility :=
        match addedSubs? with
        | some subs => #[.replacement none (.entersWithAddedSubtypes sc subs (some (kind, val, isAdd)))]
        | none => #[.replacement none (.entersWithCounters (.matching sc) kind val isAdd)]
      if let some numRest := dropPrefixCI? afterWithMain "a number of " then
        if let some (ctrHead, valStr) := splitFirstCI? numRest " equal to " then
          let ctrCore0 := ((dropSuffixCI? ctrHead " on it").orElse fun _ => dropSuffixCI? ctrHead " on them") |>.getD ctrHead
          let isAdd := (lower ctrCore0).contains "additional "
          let ctrCore := (dropPrefixCI? ctrCore0 "additional ").getD ctrCore0
          let kindCore := ((dropSuffixCI? ctrCore " counters").orElse fun _ => dropSuffixCI? ctrCore " counter") |>.getD ctrCore
          let kWords := (splitWordsRaw kindCore).toList.map lower
          match parseNounPhrase scopeStr, CounterKind.ofPrefix kWords, parseValueExpr valStr with
          | some np, some (kind, consumed), some v =>
            if consumed == kWords.length then
              return some (mkMasterResult np.filter kind v isAdd)
          | _, _, _ => pure ()
      let (afterWithNoWhere, whereX?) : String × Option ValueExpr :=
        match splitFirstCI? afterWithMain ", where x is " with
        | some (a, b) => (a, parseValueExpr b)
        | none => (afterWithMain, none)
      let hasUnparsedWhere := (lower afterWithMain).contains ", where x is " && whereX?.isNone
      if !hasUnparsedWhere then
        let (ctrBase0, perEach?) :=
          match splitFirstCI? afterWithNoWhere " for each " with
          | some (a, b) => (a, some b)
          | none => (afterWithNoWhere, none)
        let trimmed0 := (dropSuffixCI? ctrBase0 " on them").orElse
          (fun _ => dropSuffixCI? ctrBase0 " on it") |>.getD ctrBase0
        let isAdd := (lower trimmed0).contains "additional "
        let trimmed :=
          (match dropPrefixCI? trimmed0 "an additional " with
          | some r => some (if (lower r).startsWith "x " then r else "a " ++ r)
          | none => none)
          |>.orElse (fun _ =>
            match splitFirstCI? trimmed0 " additional " with
            | some (nStr, rest) => some (nStr ++ " " ++ rest)
            | none => none)
          |>.getD trimmed0
        match parseNounPhrase scopeStr, parseFlexCounterCount? trimmed, perEach? with
        | some np, some (.const n, some kind), some eachStr =>
          let eachLow := lower eachStr
          let val? : Option ValueExpr :=
            if eachLow == "mana from an artifact source spent to cast it" ||
                eachLow == "mana from an artifact source spent to cast them" then
              some (.manaSpent .candidate false true)
            else
              (parseValueExpr ("the number of " ++ eachStr)).orElse
                (fun _ => (parseValueExpr ("for each " ++ eachStr)).orElse
                  (fun _ => parseValueExpr eachStr))
          if let some v := val? then
            let total := if n == 1 then v else .binary .mul (.const n) v
            return some (mkMasterResult np.filter kind total isAdd)
        | some np, some (v0, some kind), none =>
          let v := match whereX?, v0 with | some wv, .chosenX => wv | _, x => x
          return some (mkMasterResult np.filter kind v isAdd)
        | _, _, _ => pure ()
  if let some ifRest := (sl.dropPrefixLow? "if ").orElse (fun _ => sl.dropPrefixLow? "as long as ") then
    if let some (condStr, entRest) := splitFirstCI? ifRest ", " then
      if let some (subjHead, afterWith0) := splitFirstCI? entRest " enters with " then
        let shLow := lower subjHead
        if isSelfObjectPhrase subjHead || shLow == "it" || shLow == "he" || shLow == "she" || shLow == "they" then
          if let some cond := parseStaticCondition? condStr cardName then
            -- Voidpouncer: `"If this creature was kicked, it enters with two +1/+1 counters and a trample counter on it and with haste."`
            if let some (ctrAll, kwTail) := splitFirstCI? afterWith0 " and with " then
              let ctrClean := (dropSuffixCI? ctrAll " on it").orElse
                (fun _ => (dropSuffixCI? ctrAll " on him").orElse
                  (fun _ => dropSuffixCI? ctrAll " on her")) |>.getD ctrAll
              let ctrSegs := (ctrClean.splitOn " and ").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
              let kwSegs := (kwTail.splitOn " and ").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
              let mut specs : Array StaticReplacementSpec := #[]
              let mut ok := !ctrSegs.isEmpty && !kwSegs.isEmpty
              for cs in ctrSegs do
                match parseFlexCounterCount? cs with
                | some (v, some k) => specs := specs.push (.entersWithCounters .self k v false)
                | _ => ok := false
              let mut kws : Array KeywordAbility := #[]
              for ks in kwSegs do
                match KeywordAbility.ofSimpleName? ks with
                | some kw => kws := kws.push kw
                | none => ok := false
              if ok && !kws.isEmpty then
                specs := specs.push (.entersWithKeywords kws)
                return some #[.replacement (some cond) (.all specs)]
            let (afterWith, whereX?) : String × Option ValueExpr :=
              match splitFirstCI? afterWith0 ", where x is " with
              | some (a, b) => (a, parseValueExpr b)
              | none => (afterWith0, none)
            let (afterWithBase, perEach?) :=
              match splitFirstCI? afterWith " for each " with
              | some (a, b) => (a, some b)
              | none => (afterWith, none)
            let trimmed := (dropSuffixCI? afterWithBase " on it").orElse
              (fun _ => (dropSuffixCI? afterWithBase " on him").orElse
                (fun _ => (dropSuffixCI? afterWithBase " on her").orElse
                  (fun _ => dropSuffixCI? afterWithBase " on them"))) |>.getD afterWithBase
            if let some (cntVal0, some kind) := parseFlexCounterCount? trimmed then
              let cntVal := match whereX?, cntVal0 with | some wv, .chosenX => wv | _, v => v
              match cntVal, perEach? with
              | .const n, some eachStr =>
                let val? := (parseValueExpr ("for each " ++ eachStr)).orElse
                  (fun _ => (parseValueExpr ("the number of " ++ eachStr)).orElse
                    (fun _ => parseValueExpr eachStr))
                if let some v := val? then
                  let total := if n == 1 then v else .binary .mul (.const n) v
                  return some #[.replacement (some cond) (.entersWithCounters .self kind total false)]
              | v, none =>
                return some #[.replacement (some cond) (.entersWithCounters .self kind v false)]
              | _, _ => pure ()
            -- Dust Animus: `"If <cond>, this creature enters with two +1/+1 counters and a lifelink counter on it."`
            if trimmed.contains " and " then
              let segs := (trimmed.splitOn " and ").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
              let mut specs : Array StaticReplacementSpec := #[]
              let mut ok : Bool := decide (segs.length >= 2)
              for seg in segs do
                match parseFlexCounterCount? seg with
                | some (v0, some k) =>
                  let v := match whereX?, v0 with | some wv, .chosenX => wv | _, x => x
                  specs := specs.push (.entersWithCounters .self k v false)
                | _ => ok := false
              if ok then
                return some #[.replacement (some cond) (.all specs)]
  -- CR 702.138c: `"[This permanent] enters with [counters] on it. It escapes with [counters] on it instead."`
  -- (e.g. Polukranos, Unchained)
  if let some (enterPart, escSent0) := (sl.splitFirstLow? ". it escapes with " false).orElse
      (fun _ => sl.splitFirstLow? ". this creature escapes with " false |>.orElse
        (fun _ => sl.splitFirstLow? ". this permanent escapes with " false)) then
    if let some (eHead, eRest) := splitFirstCI? enterPart " enters with " then
      if isSelfObjectPhrase eHead then
        let eTrim := ((dropSuffixCI? eRest " on it").orElse
          (fun _ => (dropSuffixCI? eRest " on him").orElse
            (fun _ => dropSuffixCI? eRest " on her"))).getD eRest
        let escNoInstead := (dropSuffixCI? (cleanClause escSent0) " instead").getD (cleanClause escSent0)
        let escTrim := ((dropSuffixCI? escNoInstead " on it").orElse
          (fun _ => (dropSuffixCI? escNoInstead " on him").orElse
            (fun _ => dropSuffixCI? escNoInstead " on her"))).getD escNoInstead
        match parseFlexCounterCount? eTrim, parseFlexCounterCount? escTrim with
        | some (v1, some k1), some (v2, some k2) =>
          return some #[
            .replacement (some (.not (.castPred (.escapePaid .this)))) (.entersWithCounters .self k1 v1 false),
            .replacement (some (.castPred (.escapePaid .this))) (.entersWithCounters .self k2 v2 false)
          ]
        | _, _ => pure ()
  if let some (head, afterEsc0) := sl.splitFirstLow? " escapes with " false then
    if isSelfObjectPhrase head then
      let afterEsc := (dropSuffixCI? (cleanClause afterEsc0) " instead").getD (cleanClause afterEsc0)
      let trimmed := ((dropSuffixCI? afterEsc " on it").orElse
        (fun _ => (dropSuffixCI? afterEsc " on him").orElse
          (fun _ => dropSuffixCI? afterEsc " on her"))).getD afterEsc
      -- CR 702.138c: `"your choice of a +1/+1 counter or a flying counter"` (Tizerus Charger)
      if let some choiceRest := dropPrefixCI? trimmed "your choice of " then
        let rawParts : Array String :=
          let p0 := splitTopLevelList choiceRest
          if p0.size ≥ 2 then p0
          else
            match splitFirstCI? choiceRest " or " with
            | some (a, b) => #[a, b]
            | none => #[]
        if rawParts.size ≥ 2 then
          let mut opts : Array (CounterKind × ValueExpr) := #[]
          let mut ok := true
          for seg0 in rawParts do
            let seg := (dropPrefixCI? (cleanClause seg0) "or ").getD (cleanClause seg0)
            match parseFlexCounterCount? seg with
            | some (v, some k) => opts := opts.push (k, v)
            | _ => ok := false
          if ok && opts.size ≥ 2 then
            return some #[.replacement (some (.castPred (.escapePaid .this))) (.entersWithChosenCounter opts)]
      if let some numRest := dropPrefixCI? trimmed "a number of " then
        if let some (ctrHead, valStr) := splitFirstCI? numRest " equal to " then
          let ctrCore := (dropSuffixCI? ctrHead " on it").getD ctrHead
          let kindCore := ((dropSuffixCI? ctrCore " counters").orElse fun _ => dropSuffixCI? ctrCore " counter") |>.getD ctrCore
          let kWords := (splitWordsRaw kindCore).toList.map lower
          match CounterKind.ofPrefix kWords, parseValueExpr valStr with
          | some (kind, consumed), some v =>
            if consumed == kWords.length then
              return some #[.replacement (some (.castPred (.escapePaid .this))) (.entersWithCounters .self kind v false)]
          | _, _ => pure ()
      if let some (cntVal, some kind) := parseFlexCounterCount? trimmed then
        return some #[.replacement (some (.castPred (.escapePaid .this))) (.entersWithCounters .self kind cntVal false)]
  if let some (head, afterTappedWith) := sl.splitFirstLow? " enters tapped with " false then
    if isSelfObjectPhrase head then
      let trimmed := (dropSuffixCI? afterTappedWith " on it").orElse
        (fun _ => (dropSuffixCI? afterTappedWith " on him").orElse
          (fun _ => dropSuffixCI? afterTappedWith " on her")) |>.getD afterTappedWith
      if let some (cntVal, some kind) := parseFlexCounterCount? trimmed then
        return some #[StaticAbility.entersTapped, StaticAbility.entersWithCounters kind cntVal]
  if let some (head, afterWith00) := sl.splitFirstLow? " enters with " false then
    if isSelfObjectPhrase head then
      let (afterWith0, extraTapped?, enterCond?) : String × Option StaticAbility × Option Condition :=
        match splitFirstCI? afterWith00 ". if " with
        | some (a, b) =>
          match splitFirstCI? b ", it enters tapped" with
          | some (condStr, _) =>
            match parseStaticCondition? condStr cardName with
            | some cond => (a, some (.replacement (some cond) (.entersTapped .self none)), none)
            | none => (afterWith00, none, none)
          | none => (afterWith00, none, none)
        | none =>
          match splitLastCI? afterWith00 " if " with
          | some (a, condStr) =>
            match parseStaticCondition? condStr cardName with
            | some cond => (a, none, some cond)
            | none => (afterWith00, none, none)
          | none =>
            match splitLastCI? afterWith00 " unless " with
            | some (a, condStr) =>
              match parseStaticCondition? condStr cardName with
              | some cond => (a, none, some (.not cond))
              | none => (afterWith00, none, none)
            | none => (afterWith00, none, none)
      let wrapWithCond (kind : CounterKind) (v : ValueExpr) : StaticAbility :=
        match enterCond? with
        | some cond => .replacement (some cond) (.entersWithCounters .self kind v false)
        | none => StaticAbility.entersWithCounters kind v
      let pushExtra (sa : StaticAbility) : Array StaticAbility :=
        match extraTapped? with | some e => #[sa, e] | none => #[sa]
      if let some numRest := dropPrefixCI? afterWith0 "a number of " then
        if let some (ctrHead, valStr) := splitFirstCI? numRest " equal to " then
          let ctrCore := (dropSuffixCI? ctrHead " on it").getD ctrHead
          let kindCore := ((dropSuffixCI? ctrCore " counters").orElse fun _ => dropSuffixCI? ctrCore " counter") |>.getD ctrCore
          let kWords := (splitWordsRaw kindCore).toList.map lower
          match CounterKind.ofPrefix kWords, parseValueExpr valStr with
          | some (kind, consumed), some v =>
            if consumed == kWords.length then
              return some (pushExtra (wrapWithCond kind v))
          | _, _ => pure ()
      -- Sheriff of Safe Passage: `"enters with a +1/+1 counter on it plus an additional +1/+1 counter on it for each other creature you control"`
      if let some (part1, part2) := splitFirstCI? afterWith0 " on it plus " then
        if let some (addCtrPart, eachStr) := splitFirstCI? part2 " on it for each " then
          let addNorm := (dropPrefixCI? addCtrPart "an additional ").map ("a " ++ ·)
            |>.orElse (fun _ =>
              match splitFirstCI? addCtrPart " additional " with
              | some (nStr, rest) => some (nStr ++ " " ++ rest)
              | none => none)
            |>.getD addCtrPart
          let val? := (parseValueExpr ("for each " ++ eachStr)).orElse
            (fun _ => (parseValueExpr ("the number of " ++ eachStr)).orElse
              (fun _ => parseValueExpr eachStr))
          match parseFlexCounterCount? part1, parseFlexCounterCount? addNorm, val? with
          | some (v1, some k1), some (v2, some k2), some eachV =>
            if k1 == k2 then
              let term2 := if v2 == .const 1 then eachV else .binary .mul v2 eachV
              return some (pushExtra (wrapWithCond k1 (.binary .add v1 term2)))
          | _, _, _ => pure ()
      let (afterWith, whereX?) : String × Option ValueExpr :=
        match splitFirstCI? afterWith0 ", where x is " with
        | some (a, b) => (a, parseValueExpr b)
        | none => (afterWith0, none)
      if (lower afterWith0).contains ", where x is " && whereX?.isNone then
        return none
      let (ctrBase0, perEach?) :=
        match splitFirstCI? afterWith " for each " with
        | some (a, b) => (a, some b)
        | none => (afterWith, none)
      let trimmed0 := (dropSuffixCI? ctrBase0 " on it").orElse
        (fun _ => (dropSuffixCI? ctrBase0 " on him").orElse
          (fun _ => dropSuffixCI? ctrBase0 " on her")) |>.getD ctrBase0
      let isAddSelf := (lower trimmed0).contains "additional "
      let trimmed := (dropPrefixCI? trimmed0 "an additional ").map ("a " ++ ·)
        |>.orElse (fun _ =>
          match splitFirstCI? trimmed0 " additional " with
          | some (nStr, rest) => some (nStr ++ " " ++ rest)
          | none => none)
        |>.getD trimmed0
      if let some (cntVal0, some kind) := parseFlexCounterCount? trimmed then
        let cntVal := match whereX?, cntVal0 with | some wv, .chosenX => wv | _, v => v
        let mkSelfRepl (v : ValueExpr) : StaticAbility :=
          match enterCond? with
          | some cond => .replacement (some cond) (.entersWithCounters .self kind v isAddSelf)
          | none => .replacement none (.entersWithCounters .self kind v isAddSelf)
        match cntVal, perEach? with
        | .const n, some eachStr =>
          let val? := (parseValueExpr eachStr).orElse
            (fun _ => (parseValueExpr ("for each " ++ eachStr)).orElse
              (fun _ => parseValueExpr ("the number of " ++ eachStr)))
          if let some v := val? then
            let total := if n == 1 then v else .binary .mul (.const n) v
            return some (pushExtra (mkSelfRepl total))
        | v, none => return some (pushExtra (mkSelfRepl v))
        | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "the first time you would draw a card each turn except the first card you draw during each of your draw steps, you draw " then
    if let some nStr := dropSuffixCI? rest " cards instead" then
      if let some n := parseNatWord? nStr then
        return some #[.replacement none (.extraDraw .you n true true)]
  if let some colStr := (sl.dropPrefixLow? "this land enters tapped. as it enters, choose a color other than ").orElse
      (fun _ => sl.dropPrefixLow? "this permanent enters tapped. as it enters, choose a color other than ") then
    if let some c := parseColorWord? colStr then
      return some #[.replacement none (.all #[.entersTapped .self none, .asEntersChoose (.colorExcept c)])]
  if (sl.startsWithLow "this artifact enters tapped. as " || sl.startsWithLow "this permanent enters tapped. as ") &&
      selfLow.contains " enters, choose a card type shared among two exiled cards used to craft " then
    return some #[.replacement none (.all #[.entersTapped .self none, .asEntersChoose .sharedCraftCardType])]
  if sl.startsWithLow "as " && selfLow.contains " enters, choose a card type shared among two exiled cards used to craft " then
    return some #[.replacement none (.asEntersChoose .sharedCraftCardType)]
  -- `Displaced Dinosaurs`: `"As a historic permanent you control enters, it becomes a 7/7 Dinosaur creature in addition to its other types."`
  if let some afterAs := sl.dropPrefixLow? "as " then
    if let some (scopeStr, becomeRest) := splitFirstCI? afterAs " enters, it becomes " then
      if let some body0 := (dropSuffixCI? becomeRest " in addition to its other types").orElse
          (fun _ => dropSuffixCI? becomeRest " in addition to their other types") then
        let body := ((dropPrefixCI? body0 "an ").orElse fun _ => dropPrefixCI? body0 "a ") |>.getD body0
        let ws := splitWordsRaw body
        let mut pt? : Option (Int × Int) := none
        let mut tys : Array CardType := #[]
        let mut subs : Array CardSubtype := #[]
        let mut ok := !ws.isEmpty
        for w in ws do
          if w.contains '/' then
            match w.splitOn "/" with
            | [pS, tS] =>
              match pS.toInt?, tS.toInt? with
              | some p, some t => pt? := some (p, t)
              | _, _ => ok := false
            | _ => ok := false
          else if let some ty := CardType.ofOracle? (lower w) then tys := tys.push ty
          else if let some sub := CardSubtype.ofOracle? w then subs := subs.push sub
          else ok := false
        if ok && (!subs.isEmpty || !tys.isEmpty) then
          if let some np := parseNounPhrase scopeStr then
            return some #[.replacement none (.entersWithAddedSubtypes np.filter subs none tys pt?)]
  if sl.startsWithLow "as " && selfLow.contains " becomes attached to a creature, choose a creature card name and a creature type" then
    return some #[.replacement none (.asAttachedChoose .creatureNameAndType)]
  if sl.startsWithLow "as " && selfLow.contains " becomes attached to a creature, choose " && selfLow.contains " used to craft " then
    if let some (_, afterCh) := sl.splitFirstLow? " becomes attached to a creature, choose " false then
      if let some (cardPart0, _) := splitFirstCI? afterCh " used to craft " then
        let cardPart := ((dropPrefixCI? cardPart0 "an exiled ").orElse fun _ =>
          (dropPrefixCI? cardPart0 "a exiled ").orElse fun _ =>
          (dropPrefixCI? cardPart0 "an ").orElse fun _ =>
          dropPrefixCI? cardPart0 "a ") |>.getD cardPart0
        let pred : ObjectPred :=
          match parseNounPhrase cardPart with
          | some np =>
            match np.filter.pred with
            | .isKind .card => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
            | other => other
          | none => .anyObject
        return some #[.replacement none (.asAttachedChooseCraftCard pred)]
  if sl.startsWithLow "as " && selfLow.contains " enters, look at an opponent's hand, then choose any card name" then
    return some #[.replacement none (.asEntersChoose (.anyCardName true))]
  if sl.startsWithLow "as " && selfLow.contains " enters, look at an opponent's hand, then choose a card type other than " then
    if let some (_, ctStr) := sl.splitFirstLow? "choose a card type other than " false then
      if let some ct := CardType.ofOracle? (lower ctStr) then
        return some #[.replacement none (.asEntersChoose (.cardTypeExcept ct true))]
  -- 2-sentence `"As <self> enters, choose a creature type. <self> enters with ..."` (`Banner of Kinship`)
  if sl.startsWithLow "as " && selfLow.contains " enters, choose a creature type. " then
    if let some (s1, s2) := sl.splitFirstLow? ". " false then
      let s1Sl := LowerSlice.of s1
      let s2Sl := LowerSlice.of s2
      if s1Sl.endsWithLow " enters, choose a creature type" then
        if let some sas2 := parseEtbCountersAndAsEntersStatic? s2Sl cardName then
          return some (#[StaticAbility.asEntersChooseCreatureType] ++ sas2)
  if sl.startsWithLow "as " &&
      (selfLow.contains " transforms into " || selfLow.contains " converts into ") &&
      sl.endsWithLow "choose an opponent" then
    return some #[.replacement none (.asTransformsChoose .opponent)]
  if sl.startsWithLow "as " && selfLow.contains " enters, remove all counters from any number of " then
    if let some (_, afterRem) := sl.splitFirstLow? " enters, remove all counters from any number of " false then
      if let some (scopeStr, afterDot) := splitFirstCI? afterRem "." then
        let scopeParts := splitTopLevelList scopeStr
        let scopePred? : Option ObjectPred :=
          if scopeParts.size >= 2 then
            let tys := scopeParts.filterMap fun p => CardType.ofOracle? (lower (cleanClause p))
            if tys.size == scopeParts.size then some (.any (tys.map ObjectPred.hasType))
            else (parseNounPhrase scopeStr).map (·.filter.pred)
          else (parseNounPhrase scopeStr).map (·.filter.pred)
        let adLow := lower afterDot
        if let some sp := scopePred? then
          let mult : Nat :=
            if adLow.contains "twice that many" || adLow.contains "twice the number" then 2
            else if adLow.contains "three times" then 3
            else 1
          let addKind : CounterKind :=
            if adLow.contains "+1/+1 counter" then .plusOnePlusOne
            else if adLow.contains "charge counter" then .charge
            else .plusOnePlusOne
          return some #[.replacement none (.entersRemovingAllCounters { zones := .battlefield, pred := sp } addKind mult)]
  if sl.startsWithLow "as " && sl.endsWithLow " enters, pay any amount of life" then
    return some #[.replacement none (.asEntersChoose .payAnyLife)]
  if sl.startsWithLow "as " && selfLow.contains " enters, choose " then
    if let some (_, colStr) := sl.splitFirstLow? "choose a color other than " false then
      if let some c := parseColorWord? colStr then
        return some #[.replacement none (.asEntersChoose (.colorExcept c))]
    if let some (_, ctStr) := sl.splitFirstLow? "choose a card type other than " false then
      if let some ct := CardType.ofOracle? (lower ctStr) then
        return some #[.replacement none (.asEntersChoose (.cardTypeExcept ct false))]
    if sl.endsWithLow "choose a basic land type" then
      return some #[.replacement none (.asEntersChoose .basicLandType)]
    if sl.endsWithLow "choose a planeswalker type" then
      return some #[.replacement none (.asEntersChoose .planeswalkerType)]
    if sl.endsWithLow "choose a creature type" then
      return some #[StaticAbility.asEntersChooseCreatureType]
    if sl.endsWithLow "choose odd or even" then
      return some #[StaticAbility.asEntersChooseOddEven]
    if sl.endsWithLow "choose a card type" then
      return some #[StaticAbility.asEntersChooseCardType]
    if sl.endsWithLow "choose a nonland card name" then
      return some #[StaticAbility.asEntersChooseNonlandCardName]
    if sl.endsWithLow "choose any card name" || sl.endsWithLow "choose a card name" then
      return some #[.replacement none (.asEntersChoose (.anyCardName false))]
    if sl.endsWithLow "choose an opponent" then
      return some #[.replacement none (.asEntersChoose .opponent)]
    if sl.endsWithLow "choose a player" then
      return some #[.replacement none (.asEntersChoose .player)]
    if sl.endsWithLow "choose two players" then
      return some #[.replacement none (.asEntersChoose .twoPlayers)]
    if sl.endsWithLow "choose two colors" then
      return some #[.replacement none (.asEntersChoose .twoColors)]
    if sl.endsWithLow "choose a color" then
      return some #[.replacement none (.asEntersChoose .color)]
    if sl.endsWithLow "choose a number" then
      return some #[.replacement none (.asEntersChoose .anyNumber)]
    if let some (_, rangeStr) := sl.splitFirstLow? "choose a number between " false then
      if let some (loStr, hiStr) := splitFirstCI? rangeStr " and " then
        match parseNatWord? loStr, parseNatWord? hiStr with
        | some lo, some hi =>
          return some #[.replacement none (.asEntersChoose (.numberRange lo hi))]
        | _, _ => pure ()
    if let some (_, listStr) := sl.splitFirstLow? " enters, choose " false then
      let parts := splitTopLevelList listStr
      if parts.size >= 2 then
        let cts := parts.filterMap fun p =>
          let pl := lower (cleanClause p)
          let pl' := if pl.startsWith "or " then (pl.drop 3).trimAscii.copy else pl
          CardType.ofOracle? pl'
        if cts.size == parts.size then
          return some #[.replacement none (.asEntersChoose (.cardType cts))]
        let subs := parts.filterMap fun p =>
          let pc := cleanClause p
          let pc' := (dropPrefixCI? pc "or ").getD pc
          CardSubtype.ofOracle? pc'
        if subs.size == parts.size then
          return some #[.replacement none (.asEntersChoose (.creatureTypeOf subs))]
  if sl.startsWithLow "as " && selfLow.contains " enters, it becomes your choice of " then
    if let some (_, optsStr) := sl.splitFirstLow? " enters, it becomes your choice of " false then
      let segs := splitTopLevelList optsStr
      if segs.size ≥ 2 then
        let mut opts : Array (Int × Int × KeywordAbility) := #[]
        let mut ok := true
        for seg0 in segs do
          let seg := (dropPrefixCI? (cleanClause seg0) "or ").getD (cleanClause seg0)
          let seg := ((dropPrefixCI? seg "a ").orElse fun _ => dropPrefixCI? seg "an ").getD seg
          match splitFirstCI? seg " creature with " with
          | some (ptStr, kwStr) =>
            match (ptStr.trimAscii.copy.replace " " "").splitOn "/", KeywordAbility.ofSimpleName? (cleanClause kwStr) with
            | [pS, tS], some kw =>
              match pS.toInt?, tS.toInt? with
              | some p, some t => opts := opts.push (p, t, kw)
              | _, _ => ok := false
            | _, _ => ok := false
          | none => ok := false
        if ok && opts.size ≥ 2 then
          return some #[.replacement none (.asEntersChoosePtAndKeyword opts)]
  if sl.startsWithLow "as " &&
      (selfLow.contains " enters, you may exile a creature card from your graveyard or hand" ||
       selfLow.contains " enters, you may exile a creature card from your graveyard or your hand") &&
      selfLow.contains "back face" then
    return some #[.replacement none (.asEntersExileAsBackFace #[.graveyard, .hand] (.hasType .creature) true true)]
  if sl.startsWithLow "as " && selfLow.contains " enters, you may have it become a copy of any creature on the battlefield until end of turn, except it has haste" then
    return some #[StaticAbility.asEntersMayCopyCreatureHasteUntilEot]
  if selfLow.contains "if you would create a food token" && selfLow.contains "treasure" then
    return some #[StaticAbility.foodAlsoCreatesTreasure]
  if let some extraRest := (sl.dropPrefixLow? "if one or more tokens would be created under your control, those tokens plus ").orElse
      (fun _ => sl.dropPrefixLow? "if you would create one or more tokens, instead create those tokens plus an additional ") then
    let tokStr := ((dropSuffixCI? extraRest " are created instead").orElse fun _ =>
      dropSuffixCI? extraRest " token are created instead") |>.getD extraRest
    let tokCore := ((dropPrefixCI? tokStr "an ").orElse fun _ => dropPrefixCI? tokStr "a ") |>.getD tokStr
    let tokCore := (dropSuffixCI? tokCore " token").getD tokCore
    if let some pt := PredefinedToken.ofOracle? tokCore then
      return some #[.replacement none (.extraTokenWith .you .anyObject (.predefined pt #[]) 1 (perEvent := true))]
  -- `some (who, none)` = no filter phrase (matches all tokens for `who`);
  -- `some (who, some p)` = recognized filter predicate `p` for `who`;
  -- `none` = unrecognized prefix, scope, or filter phrase (reject the ability).
  let extractTokRepl? : Option (PlayerFilter × Option ObjectPred) :=
    let pref? : Option (String × PlayerFilter) :=
      ((sl.dropPrefixLow? "if one or more ").map (·, .any)).orElse fun _ =>
      ((sl.dropPrefixLow? "if an effect would create one or more ").map (·, .any)).orElse fun _ =>
      ((sl.dropPrefixLow? "if you would create one or more ").map (·, .you))
    match pref? with
    | none => none
    | some (afterOne, baseWho) =>
      let aLow := lower afterOne
      if aLow.startsWith "tokens would be created under your control," ||
          aLow.startsWith "tokens under your control," then
        some (.you, none)
      else if aLow.startsWith "tokens would be created," || aLow.startsWith "tokens," then
        some (baseWho, none)
      else
        let splitRes? : Option (String × PlayerFilter) :=
          ((splitFirstCI? afterOne " tokens would be created under your control,").map fun (p, _) => (p, .you)).orElse fun _ =>
          ((splitFirstCI? afterOne " tokens would be created,").map fun (p, _) => (p, baseWho)).orElse fun _ =>
          ((splitFirstCI? afterOne " tokens under your control,").map fun (p, _) => (p, .you)).orElse fun _ =>
          ((splitFirstCI? afterOne " tokens,").map fun (p, _) => (p, baseWho))
        match splitRes? with
        | some (predRaw, who) =>
          let pClean := cleanClause predRaw
          if pClean.isEmpty then none
          else (parseTokenReplFromPred? pClean).map fun p => (who, some p)
        | none => none
  if selfLow.contains "twice that many of those tokens are created instead" ||
      selfLow.contains "creates twice that many of those tokens instead" then
    if let some (who, tokPred?) := extractTokRepl? then
      return some #[.replacement none (.multiplyTokens who 2 (tokenPred? := tokPred?))]
  if let some (beforeTimes, _) := (sl.splitFirstLow? " times that many of those tokens are created instead" false).orElse
      (fun _ => sl.splitFirstLow? " times that many of those tokens instead" false) then
    let factorTail := (beforeTimes.splitOn ",").getLastD beforeTimes |>.trimAscii.copy
    let factorWord := (dropPrefixCI? factorTail "it creates ").getD factorTail |>.trimAscii.copy
    if let some factor := parseNatWord? factorWord then
      if factor > 1 then
        if let some (who, tokPred?) := extractTokRepl? then
          return some #[.replacement none (.multiplyTokens who factor (tokenPred? := tokPred?))]
  if selfLow.contains "except the first one you draw in each of your draw steps" then
    return some #[StaticAbility.drawTwoExceptFirstDrawStep]
  return none

@[noinline] private def parseEtbReplStatic? (cleaned : String) (sl : LowerSlice) (cardName : String) :
    Option (Array StaticAbility) :=
  (parseIfReplacementStatic? sl).orElse fun _ =>
  (parseEtbTappedAndPreventStatic? cleaned sl cardName).orElse fun _ =>
  parseEtbCountersAndAsEntersStatic? sl cardName

private def parseCardContinuousStatic? (sl : LowerSlice) : Option (Array StaticAbility) := Id.run do
  let selfLow := sl.low
  -- 7. Continuous abilities previously stored as CardDef fields
  if selfLow == "all cards that aren't on the battlefield, spells, and permanents are the chosen color in addition to their other colors" then
    return some #[.continuous none { zones := .allZones, pred := .anyObject }
      (.modifyColors { colors := ColorSet.empty, mode := .add, useChosenColorOnSource := true })]
  if selfLow == "this permanent has all activated and triggered abilities of the exiled card and gets +x/+x, where x is the exiled card's mana value" ||
      selfLow == "this creature has all activated and triggered abilities of the exiled card and gets +x/+x, where x is the exiled card's mana value" ||
      selfLow == "this permanent has all activated and triggered abilities of the exiled card and gets +x/+x, where x is cards exiled with this permanent's mana value" then
    return some #[.continuous none StaticAbility.scopeSelf (.all #[
      .copyActivatedFrom { zones := .exile, pred := .isKind .exiledWithSource } true,
      .modifyPT (.objectStat .manaValue (.linkedExile .this)) (.objectStat .manaValue (.linkedExile .this))
    ])]
  if selfLow.contains "creatures you control have" && selfLow.contains "add one mana of any color" then
    return some #[StaticAbility.grantCreaturesTapAddAnyColor]
  if selfLow.contains "lands you control have" && selfLow.contains "add one mana of any color" then
    return some #[StaticAbility.grantLandsTapAnyColor]
  if selfLow.contains "lore counters among sagas you control" && selfLow.contains "hexproof and indestructible" then
    if let some (_, afterAre) := sl.splitFirstLow? "there are " false then
      let numWord := (afterAre.splitOn " ").headD ""
      if let some n := parseNatWord? numWord then
        return some #[StaticAbility.hexproofIndestructibleIfLore n]
  if selfLow.contains "for each mountain you control" && selfLow.contains "gets +" && selfLow.contains "/+0" &&
      !selfLow.startsWith "as long as " && !selfLow.startsWith "if " && !selfLow.startsWith "during " then
    if let some (_, afterPlus) := sl.splitFirstLow? "gets +" false then
      let digits := (afterPlus.takeWhile Char.isDigit).copy
      if let some n := digits.toNat? then
        return some #[StaticAbility.powerPerMountain n]
  if let some colTail := (sl.splitFirstLow? "gets +1/+1 for each unspent " false).map Prod.snd then
    if let some colStr := dropSuffixCI? colTail " mana you have" then
      if let some col := parseColorWord? colStr then
        let v := ValueExpr.playerMetric (.unspentManaOfColor col) .you
        return some #[.continuous none StaticAbility.scopeSelf (.modifyPT v v)]
  if selfLow.contains "gets +1/+1 for each unspent mana you have" then
    return some #[StaticAbility.powerPerUnspentMana]
  if selfLow.contains "creatures you control with toxic have lifelink" then
    return some #[StaticAbility.corruptedToxicLifelink]
  return none

/-- Parse board/combat/game/trigger rules, ETB/as-enters/replacement effects,
and card-level continuous abilities. -/
def parseStaticBoardReplRules (cleaned : String) (sl : LowerSlice) (cardName : String := "") :
    Option (Array StaticAbility) :=
  (parseBoardRuleStatic? cleaned sl).orElse fun _ =>
  (parseEtbReplStatic? cleaned sl cardName).orElse fun _ =>
    parseCardContinuousStatic? sl

end Mtg.Engine.Parser
