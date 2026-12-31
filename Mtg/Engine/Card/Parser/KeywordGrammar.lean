import Mtg.Engine.Card.Keywords
import Mtg.Engine.Card.Parser.CostGrammar

/-!
# Stage-4 Compositional Keyword Grammar (`KeywordGrammar`)
(CR 702)

Compositional lowering of `QualityFilter`, `ProtectionQuality`, and all
`KeywordAbility` forms (retaining multiplicity for cumulative keywords and
keeping `"can't be blocked"` out of `KeywordAbility`), compiling in parallel
with `ManaGrammar` and `StaticBoardReplRules` above `CostGrammar`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine

/-- Parse `"hexproof from <quality>"` quality filter (CR 702.11d). -/
def parseQualityFilter? (raw : String) : Option QualityFilter := Id.run do
  let s := stripTrailingPeriod (cleanClause raw)
  let lowS := lower s
  if lowS == "multicolored" then return some .multicolored
  if lowS == "each of its colors" then return some .eachOfItsColors
  if lowS == "each color" || lowS == "all colors" then return some .allColors
  if lowS == "activated and triggered abilities" || lowS == "activated or triggered abilities" then
    return some .activatedOrTriggeredAbilities
  if lowS == "the chosen color" then return some (.color .chosenOnSource)
  if let some col := parseColorWord? lowS then return some (.color (.literal col))
  if let some ct := CardType.ofOracle? lowS then return some (.cardType ct)
  if let some sub := CardSubtype.ofOracle? s then return some (.subtype (.literal sub))
  if let some np := parseNounPhrase s then
    return some (.objectPred np.filter.pred)
  return none

/-- Parse one `"protection from <quality>"` quality (CR 702.16). -/
def parseProtectionQuality? (raw : String) : Option ProtectionQuality := Id.run do
  let s := stripTrailingPeriod (cleanClause raw)
  let lowS := lower s
  if lowS == "everything" then return some .everything
  if lowS == "ring-bearers" || lowS == "ring-bearer" then
    return some (.quality (.hasDesignation .ringBearer))
  if lowS == "spells and from permanents that were cast this turn" ||
      lowS == "spells and permanents that were cast this turn" then
    return some .spellsAndPermanentsCastThisTurn
  if lowS == "each of your opponents" then return some .opponents
  if lowS == "all colors" || lowS == "each color" then return some .allColors
  if lowS == "each color that's not in your commander's color identity" ||
      lowS == "each color not in your commander's color identity" then
    return some .notInCommanderIdentity
  if lowS == "colorless" then return some .colorless
  if lowS == "the chosen card type" then return some .chosenCardType
  if lowS == "each of that creature's colors" || lowS == "each of that permanent's colors" ||
      lowS == "each of that object's colors" || lowS == "each of target's colors" then
    return some (.eachColorOf (.target 0))
  if lowS == "the chosen color or colorless" || lowS == "colorless or the chosen color" then
    return some (.colorOrColorlessFromStep ⟨0⟩)
  if lowS == "the chosen color" then return some (.color .chosenOnSource)
  if lowS == "the chosen type" then return some (.subtype .chosenOnSource)
  if let some mvRest := dropPrefixCI? s "mana value " then
    if let some nStr := dropSuffixCI? mvRest " or greater" then
      if let some n := parseNatWord? nStr then
        return some (.quality (.stat .manaValue .ge (.const (Int.ofNat n))))
    if let some nStr := dropSuffixCI? mvRest " or less" then
      if let some n := parseNatWord? nStr then
        return some (.quality (.stat .manaValue .le (.const (Int.ofNat n))))
    if let some n := parseNatWord? mvRest then
      return some (.quality (.stat .manaValue .eq (.const (Int.ofNat n))))
  if let some col := parseColorWord? lowS then return some (.color (.literal col))
  if let some ct := CardType.ofOracle? lowS then return some (.cardType ct)
  if let some sub := CardSubtype.ofOracle? s then return some (.subtype (.literal sub))
  if let some np := parseNounPhrase s then
    return some (.quality np.filter.pred)
  return none

/-- Helper for `<kw>—<cost>` / `<kw> - <cost>` / `<kw> <cost>` parameterized keywords. -/
private def dropKeywordCostPrefix? (sl : LowerSlice) (kw : String) : Option String :=
  (sl.dropPrefixLow? (kw ++ "—")).orElse fun _ =>
  (sl.dropPrefixLow? (kw ++ " - ")).orElse fun _ =>
  (sl.dropPrefixLow? (kw ++ "-")).orElse fun _ =>
  sl.dropPrefixLow? (kw ++ " ")

@[noinline] private def parseSimpleAndParamKeyword? (sl : LowerSlice) : Option KeywordAbility := Id.run do
  if let some qStr := sl.dropPrefixLow? "hexproof from " then
    if let some q := parseQualityFilter? qStr then
      return some (.hexproof (some q))

  if let some rest := dropKeywordCostPrefix? sl "ward" then
    if let some cost := parseCostSpec rest then
      return some (.ward cost)

  if let some qStr := sl.dropPrefixLow? "protection from " then
    let qLow := lower (stripTrailingPeriod (cleanClause qStr))
    if qLow == "spells and from permanents that were cast this turn" ||
        qLow == "spells and permanents that were cast this turn" then
      return some (.protection .spellsAndPermanentsCastThisTurn)
    if !((lower qStr).contains " and ") then
      if let some q := parseProtectionQuality? qStr then
        return some (.protection q)

  -- Partner—[label] (CR 702.124i) and Partner with [name] (CR 702.124j).
  if let some lbl := (sl.dropPrefixLow? "partner—").orElse (fun _ => sl.dropPrefixLow? "partner - ") then
    let lblClean := stripTrailingPeriod lbl
    if !lblClean.isEmpty then return some (.partnerLabel lblClean)
  if let some partnerName := sl.dropPrefixLow? "partner with " then
    let nmClean := stripTrailingPeriod partnerName
    if !nmClean.isEmpty then return some (.partnerWith nmClean)

  -- Companion — [restriction] (CR 702.139a).
  if let some compRest := (sl.dropPrefixLow? "companion — ").orElse
      (fun _ => (sl.dropPrefixLow? "companion—").orElse
        (fun _ => sl.dropPrefixLow? "companion - ")) then
    let cLow := lower (stripTrailingPeriod (cleanClause compRest))
    if cLow == "no card in your starting deck has more than one of the same mana symbol in its mana cost" then
      return some (.companion .noDuplicateManaSymbols)
    if let some mvRest := dropPrefixCI? cLow "your starting deck contains only cards with mana value " then
      if let some nStr := dropSuffixCI? mvRest " or greater and land cards" then
        if let some n := parseNatWord? nStr then
          return some (.companion (.mvAtLeastOrLand n))
    if let some exRest := dropPrefixCI? cLow "your starting deck contains at least " then
      if let some nStr := dropSuffixCI? exRest " cards more than the minimum deck size" then
        if let some n := parseNatWord? nStr then
          return some (.companion (.minExtraDeckCards n))
    if cLow == "your starting deck contains no cards with a silver, gold, orange, or purple expansion symbol" then
      return some (.companion .pauperExpansionSymbols)
    if cLow == "your starting deck contains only cards with even mana values" then
      return some (.companion .evenManaValues)
    if cLow == "your starting deck contains only cards with odd mana values and land cards" then
      return some (.companion .oddManaValuesOrLand)
    if cLow == "each nonland card in your starting deck has a different name" then
      return some (.companion .nonlandDistinctNames)
    if cLow == "each nonland card in your starting deck shares a card type" then
      return some (.companion .nonlandShareCardType)
    if cLow == "each permanent card in your starting deck has an activated ability" then
      return some (.companion .permanentsHaveActivatedAbility)
    if let some mvRest := dropPrefixCI? cLow "each permanent card in your starting deck has mana value " then
      if let some nStr := dropSuffixCI? mvRest " or less" then
        if let some n := parseNatWord? nStr then
          return some (.companion (.permanentMvAtMost n))
    if let some subRest := dropPrefixCI? cLow "each creature card in your starting deck is " then
      let subRest1 := ((dropPrefixCI? subRest "an ").orElse fun _ => dropPrefixCI? subRest "a ") |>.getD subRest
      if let some subListStr := dropSuffixCI? subRest1 " card" then
        let normList := (subListStr.replace ", or " ",").replace " or " ","
        let parts := (normList.splitOn ",").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
        let subs := parts.filterMap CardSubtype.ofOracle?
        if !subs.isEmpty && subs.length == parts.length then
          return some (.companion (.creaturesAreSubtypes subs.toArray))

  -- Zero-argument MBC/SPM keywords (`living weapon`, `assist`, `demonstrate`, `start your engines!`, bare `mayhem` on lands).
  if sl.low == "living weapon" then return some .livingWeapon
  if sl.low == "assist" then return some .assist
  if sl.low == "demonstrate" then return some .demonstrate
  if sl.low == "start your engines!" || sl.low == "start your engines" then return some .startYourEngines
  if sl.low == "mayhem" then return some (.mayhem {})

  -- Parameterized numeric keywords (`toxic N`, `crew N`, `teamwork N`, `firebending X, where X is <val>`, `mobilize X, where X is <val>`, and `CountedKeyword`).
  if sl.low == "firebending x" then
    return some (.firebendingX .chosenX)
  if sl.low == "mobilize x" then
    return some (.mobilizeX .chosenX)
  if let some fbRest := sl.dropPrefixLow? "firebending x, where x is " then
    if let some v := parseValueExpr fbRest then
      return some (.firebendingX v)
  if let some mobRest := sl.dropPrefixLow? "mobilize x, where x is " then
    if let some v := parseValueExpr mobRest then
      return some (.mobilizeX v)
  if let some annRest := sl.dropPrefixLow? "annihilator x, where x is " then
    if let some v := parseValueExpr annRest then
      return some (.annihilatorX v)
  if let some nStr := sl.dropPrefixLow? "toxic " then
    if let some n := parseNatWord? nStr then return some (.toxic n)
  if let some nStr := sl.dropPrefixLow? "crew " then
    if let some pre := dropSuffixCI? nStr ". activate only once each turn" then
      if let some n := parseNatWord? pre then return some (.crew n true)
    if let some n := parseNatWord? nStr then return some (.crew n)
  if let some nStr := sl.dropPrefixLow? "devour land " then
    if let some n := parseNatWord? nStr then return some (.counted .devourLand n)
  if let some nStr := sl.dropPrefixLow? "devour food " then
    if let some n := parseNatWord? nStr then return some (.counted .devourFood n)
  if let some nStr := sl.dropPrefixLow? "teamwork " then
    if let some n := parseNatWord? nStr then return some (.teamwork n)
  if let some nStr := sl.dropPrefixLow? "spaceship " then
    if let some n := parseNatWord? nStr then return some (.playtest (.spaceship n))
  if let some nStr := sl.dropPrefixLow? "land casualty " then
    if let some n := parseNatWord? nStr then return some (.playtest (.landCasualty n))
  if let [kwStr, nStr] := sl.low.splitOn " " then
    if let some ck := CountedKeyword.ofOracle? kwStr then
      if ck == .afterlife || ck == .bushido || ck == .poisonous || ck == .frenzy || ck == .afflict || ck == .rampage || ck == .soulshift || ck == .fading || ck == .fabricate || ck == .bloodthirst || ck == .absorb || ck == .renown || ck == .mobilize || ck == .amplify then
        if !nStr.isEmpty && nStr.all Char.isDigit then
          if let some n := nStr.toNat? then return some (.counted ck n)
      else
        if let some n := parseNatWord? nStr then return some (.counted ck n)

  -- Champion <quality> (CR 702.72).
  if let some rest := sl.dropPrefixLow? "champion " then
    let q := (dropPrefixCI? rest "an ").orElse (fun _ => dropPrefixCI? rest "a ") |>.getD rest
    if let some sub := CardSubtype.ofOracle? q then
      return some (.champion (.hasSubtype (.literal sub)))
    if let some ct := CardType.ofOracle? (lower q) then
      return some (.champion (.hasType ct))
    if let some np := parseNounPhrase rest then
      return some (.champion np.filter.pred)

  -- <Quality> offering (CR 702.48: e.g. `"Artifact offering"`, `"Goblin offering"`, `"Snake offering"`).
  if let some qualStr := sl.dropSuffixLow? " offering" then
    let q := stripTrailingPeriod (cleanClause qualStr)
    if !q.isEmpty then
      if let some ct := CardType.ofOracle? (lower q) then
        return some (.offering (.hasType ct))
      if let some sub := CardSubtype.ofOracle? q then
        return some (.offering (.hasSubtype (.literal sub)))
      if let some sup := Supertype.ofOracle? q then
        return some (.offering (.hasSupertype sup))
      if let some np := parseNounPhrase q then
        return some (.offering np.filter.pred)

  if let some forStr := sl.dropPrefixLow? "affinity for " then
    let cleanFor := stripTrailingPeriod forStr
    let lowFor := lower cleanFor
    if lowFor == "outlaws" || lowFor == "outlaw" then
      return some (.affinity { zones := .battlefield, pred := .all #[.isKind .outlaw, .controlledBy .you] })
    if let some ct := CardType.ofOracle? lowFor then
      return some (.affinity { zones := .battlefield, pred := .all #[.hasType ct, .controlledBy .you] })
    if let some sub := CardSubtype.ofOracle? cleanFor then
      return some (.affinity { zones := .battlefield, pred := .all #[.hasSubtype (.literal sub), .controlledBy .you] })
    if let some np := parseNounPhrase cleanFor then
      let pred :=
        match np.filter.pred with
        | .all ps =>
          if ps.any (fun | .controlledBy _ => true | _ => false) then np.filter.pred
          else .all (ps.push (.controlledBy .you))
        | other => .all #[other, .controlledBy .you]
      return some (.affinity { zones := .battlefield, pred })

  if let some giftStr := sl.dropPrefixLow? "gift " then
    if let some kind := GiftKind.ofOracle? giftStr then
      return some (.gift kind)
  return none

/-- Parse the `[quality]` phrase in `Emerge from [quality] [cost]` (CR 702.119b). -/
def parseEmergeQuality? (raw : String) : Option ObjectPred := Id.run do
  let q := stripTrailingPeriod (cleanClause raw)
  if q.isEmpty then return none
  let ql := lower q
  let ws := splitWords ql
  if h0 : 0 < ws.size then
    let w0 := ws[0]
    if w0 == "a" || w0 == "an" || w0 == "the" || w0 == "each" || w0 == "all" ||
        w0 == "target" || w0 == "any" || w0 == "your" || w0 == "their" || w0 == "its" ||
        w0.startsWith "{" then
      return none
  if ql == "permanent" then return some .anyObject
  if let some ct := CardType.ofOracle? ql then
    if ql == lower ct.englishName || ql == "tribal" then return some (.hasType ct)
    else return none
  if let some sub := CardSubtype.ofOracle? q then
    if ql == lower sub.englishName then return some (.hasSubtype (.literal sub))
    else return none
  if let some sup := Supertype.ofOracle? ql then
    if ql == lower sup.englishName then return some (.hasSupertype sup)
    else return none
  if let some col := parseColorWord? ql then return some (.hasColor (.literal col))
  if let some np := parseNounPhrase q then
    if !np.isTarget && np.quantifier == .singular then
      return some np.filter.pred
  if let some np := parseNounPhrase (q ++ " permanent") then
    if !np.isTarget && np.quantifier == .singular then
      return some np.filter.pred
  return none

@[noinline] private def parseCostCyclingEquipKeyword? (sl : LowerSlice) : Option KeywordAbility := Id.run do
  -- `Emerge from [quality] [cost]` / `Emerge from [quality]—[cost]` (CR 702.119b).
  if let some rest := sl.dropPrefixLow? "emerge from " then
    let qualAndCost? : Option (String × String) :=
      match (splitFirstCI? rest "—").orElse (fun _ => splitFirstCI? rest " - ") with
      | some (q, c) => some (q, c)
      | none =>
        let ws := splitWords rest
        if ws.size ≥ 2 then Id.run do
          let mut splitAt? : Option Nat := none
          for i in [1 : ws.size] do
            if hi : i < ws.size then
              if ws[i].startsWith "{" then
                splitAt? := some i
                break
          match splitAt? with
          | some idx =>
            let q := String.intercalate " " (ws.extract 0 idx).toList
            let c := String.intercalate " " (ws.extract idx ws.size).toList
            return some (q, c)
          | none => return none
        else none
    if let some (qualStr, costStr) := qualAndCost? then
      if let some qual := parseEmergeQuality? qualStr then
        if let some cost := parseCostSpec costStr then
          return some (.emerge cost (some qual))

  -- `Kicker <cost>. X can't be 0` (CR 702.33, e.g. Thieving Skydiver).
  if let some preX := sl.dropSuffixLow? ". x can't be 0" then
    let preSl := LowerSlice.of preX
    if let some rest := dropKeywordCostPrefix? preSl "kicker" then
      if let some cost := parseCostSpec rest then
        return some (.kicker cost true)

  -- Parameterized cost keywords (`kicker`, `flashback`, `morph`, `sneak`, `beam me up`, `squad`, `multikicker`, `replicate`, `evoke`, `escape`, `overload`, `web-slinging`).
  for (kwName, ctor) in #[
      ("kicker", fun c => KeywordAbility.kicker c false),
      ("flashback", KeywordAbility.flashback),
      ("harmonize", KeywordAbility.harmonize),
      ("morph", KeywordAbility.morph),
      ("megamorph", KeywordAbility.megamorph),
      ("disguise", KeywordAbility.disguise),
      ("sneak", KeywordAbility.sneak),
      ("beam me up", KeywordAbility.beamMeUp),
      ("squad", KeywordAbility.squad),
      ("offspring", KeywordAbility.offspring),
      ("multikicker", KeywordAbility.multikicker),
      ("replicate", KeywordAbility.replicate),
      ("evoke", KeywordAbility.evoke),
      ("escape", KeywordAbility.escape),
      ("overload", KeywordAbility.overload),
      ("cleave", KeywordAbility.cleave),
      ("web-slinging", KeywordAbility.webSlinging),
      ("enweb", KeywordAbility.webSlinging),
      ("mayhem", KeywordAbility.mayhem),
      ("unearth", KeywordAbility.unearth),
      ("miracle", KeywordAbility.miracle),
      ("escalate", KeywordAbility.escalate),
      ("entwine", KeywordAbility.entwine),
      ("buyback", KeywordAbility.buyback),
      ("echo", KeywordAbility.echo),
      ("cumulative upkeep", KeywordAbility.cumulativeUpkeep),
      ("encore", KeywordAbility.encore),
      ("eternalize", KeywordAbility.eternalize),
      ("embalm", KeywordAbility.embalm),
      ("bestow", KeywordAbility.bestow),
      ("foretell", KeywordAbility.foretell),
      ("plot", KeywordAbility.plot),
      ("outlast", KeywordAbility.outlast),
      ("warp", KeywordAbility.warp),
      ("commander ninjutsu", KeywordAbility.commanderNinjutsu),
      ("ninjutsu", KeywordAbility.ninjutsu),
      ("blitz", KeywordAbility.blitz),
      ("dash", KeywordAbility.dash),
      ("spectacle", KeywordAbility.spectacle),
      ("freerunning", KeywordAbility.freerunning),
      ("surge", KeywordAbility.surge),
      ("prowl", KeywordAbility.prowl),
      ("transfigure", KeywordAbility.transfigure),
      ("transmute", KeywordAbility.transmute),
      ("scavenge", KeywordAbility.scavenge),
      ("madness", KeywordAbility.madness),
      ("emerge", fun c => KeywordAbility.emerge c none),
      ("disturb", KeywordAbility.disturb),
      ("more than meets the eye", KeywordAbility.moreThanMeetsTheEye),
      ("level up", KeywordAbility.levelUp),
      ("reconfigure", KeywordAbility.reconfigure),
      ("recover", KeywordAbility.recover),
      ("fortify", KeywordAbility.fortify),
      ("aura swap", KeywordAbility.auraSwap),
      ("mutate", KeywordAbility.mutate),
      ("equipment swap", fun c => KeywordAbility.playtest (.equipmentSwap c)),
      ("shackle", fun c => KeywordAbility.playtest (.shackle c)),
      ("library ninjutsu", fun c => KeywordAbility.playtest (.libraryNinjutsu c)),
      ("multicleave", fun c => KeywordAbility.playtest (.multicleave c)),
      ("splice onto instant or sorcery", fun c => KeywordAbility.playtest (.spliceInstantOrSorcery c)),
      ("assist kicker", fun c => KeywordAbility.playtest (.assistKicker c)),
      ("flashforward", fun c => KeywordAbility.playtest (.flashforward c)),
      ("host", fun c => KeywordAbility.playtest (.host c)),
      ("teach", fun c => KeywordAbility.playtest (.teach c)),
      ("negamorph", fun c => KeywordAbility.playtest (.negamorph c))
    ] do
    if let some rest := dropKeywordCostPrefix? sl kwName then
      if let some cost := parseCostSpec rest then
        return some (ctor cost)

  -- `Prototype <manaCost> — <P>/<T>` (CR 702.160 / 719, e.g. Frogmyr Enforcer).
  if let some rest := sl.dropPrefixLow? "prototype " then
    let split? :=
      (splitFirstCI? rest " — ").orElse fun _ =>
      (splitFirstCI? rest "—").orElse fun _ =>
      splitFirstCI? rest " - "
    if let some (mcStr, ptStr) := split? then
      if let some mc := parseManaCost? mcStr.trimAscii.copy then
        let ptClean := ptStr.trimAscii.copy.replace " " ""
        match ptClean.splitOn "/" with
        | [pS, tS] =>
          match pS.toInt?, tS.toInt? with
          | some p, some t => return some (.prototype mc p t)
          | _, _ => pure ()
        | _ => pure ()

  -- `Splice onto <Subtype> [cost]` / `Splice onto <Subtype>—[cost]` (CR 702.47a).
  if let some rest := sl.dropPrefixLow? "splice onto " then
    let split? : Option (String × String) :=
      (splitFirstCI? rest "—").orElse fun _ =>
      (splitFirstCI? rest " - ").orElse fun _ =>
      let ws := splitWords rest
      if h : ws.size ≥ 2 then
        some (ws[0], String.intercalate " " (ws.extract 1 ws.size).toList)
      else none
    if let some (subStr, costStr) := split? then
      if let some sub := CardSubtype.ofOracle? subStr.trimAscii.copy then
        if let some cost := parseCostSpec costStr then
          return some (.splice sub cost)

  -- `Impending N—[cost]` and `Suspend N—[cost]`.
  for (kwName, ctor) in #[("impending ", KeywordAbility.impending), ("suspend ", KeywordAbility.suspend)] do
    if let some rest := sl.dropPrefixLow? kwName then
      let split? :=
        (splitFirstCI? rest "—").orElse fun _ =>
        (splitFirstCI? rest " - ").orElse fun _ =>
        splitFirstCI? rest "-"
      if let some (nStr, costStr) := split? then
        if let some n := parseNatWord? nStr then
          if let some cost := parseCostSpec costStr then
            return some (ctor n cost)

  -- `Reinforce N—[cost]` and `Reinforce X—[cost]` (CR 702.77a; strict ASCII digit-only `N` or `X`).
  if let some rest := sl.dropPrefixLow? "reinforce " then
    let split? :=
      (splitFirstCI? rest "—").orElse fun _ =>
      (splitFirstCI? rest " - ").orElse fun _ =>
      splitFirstCI? rest "-"
    if let some (nStr, costStr) := split? then
      let nClean := nStr.trimAscii.copy
      let count?? : Option (Option Nat) :=
        if nClean.map Char.toLower == "x" then some none
        else if !nClean.isEmpty && nClean.all Char.isDigit then
          nClean.toNat?.map some
        else none
      if let some count? := count?? then
        if let some cost := parseCostSpec costStr then
          return some (.reinforce count? cost)

  -- Cycling / [Type]cycling [cost] (CR 702.29).
  if let some rest := dropKeywordCostPrefix? sl "cycling" then
    if let some cost := parseCostSpec rest then
      return some (.cycling none cost)
  if let some (lhs, rhs) := sl.splitFirstLow? "cycling " false then
    let qual := lhs.trimAscii.copy
    if !qual.isEmpty then
      if let some cost := parseCostSpec rhs then
        let filter? : Option ObjectPred :=
          if lower qual == "basic land" then
            some (.all #[.hasSupertype .basic, .hasType .land])
          else if let some sub := CardSubtype.ofOracle? qual then
            some (.hasSubtype (.literal sub))
          else if let some sup := Supertype.ofOracle? (lower qual) then
            some (.hasSupertype sup)
          else if let some ct := CardType.ofOracle? (lower qual) then
            some (.hasType ct)
          else none
        if let some f := filter? then
          return some (.cycling (some f) cost)

  -- Equip [quality] [cost] (CR 702.6).
  if let some rest := (sl.dropPrefixLow? "equip—").orElse (fun _ => sl.dropPrefixLow? "equip - ") then
    if let some cost := parseCostSpec rest then
      return some (.equip (.all #[.hasType .creature, .controlledBy .you]) cost)
  if let some rest := sl.dropPrefixLow? "equip " then
    if let some cost := parseCostSpec rest then
      return some (.equip (.all #[.hasType .creature, .controlledBy .you]) cost)
    let qualAndCost? : Option (String × String) :=
      match (splitFirstCI? rest "—").orElse (fun _ => splitFirstCI? rest " - ") with
      | some (q, c) => some (q, c)
      | none =>
        let ws := splitWords rest
        if ws.size ≥ 2 then Id.run do
          let mut splitAt? : Option Nat := none
          for i in [1 : ws.size] do
            if hi : i < ws.size then
              if ws[i].startsWith "{" then
                splitAt? := some i
                break
          match splitAt? with
          | some idx =>
            let q := String.intercalate " " (ws.extract 0 idx).toList
            let c := String.intercalate " " (ws.extract idx ws.size).toList
            return some (q, c)
          | none => return none
        else none
    if let some (qualStr, costStr) := qualAndCost? then
      if let some cost := parseCostSpec costStr then
        if lower qualStr == "worthy" then
          return some (.equip ObjectPred.worthy cost)
        if lower qualStr == "commander" then
          return some (.equip (.all #[.hasType .creature, .isCommander, .controlledBy .you]) cost)
        if let some sub := CardSubtype.ofOracle? qualStr then
          return some (.equip (.all #[.hasType .creature, .hasSubtype (.literal sub), .controlledBy .you]) cost)
        if let some np := parseNounPhrase qualStr then
          let pred :=
            match np.filter.pred with
            | .all ps =>
              if ps.any (fun | .controlledBy _ => true | _ => false) then np.filter.pred
              else .all (ps.push (.controlledBy .you))
            | other => .all #[other, .controlledBy .you]
          return some (.equip pred cost)

  -- Craft with <materials> <cost> (CR 702.167).
  if let some rest := sl.dropPrefixLow? "craft with " then
    let matAndCost? : Option (String × String) :=
      match (splitFirstCI? rest "—").orElse (fun _ => splitFirstCI? rest " - ") with
      | some (m, c) => some (m, c)
      | none =>
        let ws := splitWords rest
        if ws.size ≥ 2 then Id.run do
          let mut splitAt? : Option Nat := none
          for i in [1 : ws.size] do
            if hi : i < ws.size then
              if ws[i].startsWith "{" then
                splitAt? := some i
                break
          match splitAt? with
          | some idx =>
            return some (String.intercalate " " (ws.extract 0 idx).toList,
                         String.intercalate " " (ws.extract idx ws.size).toList)
          | none => return none
        else none
    if let some (matStr0, costStr) := matAndCost? then
      if let some cost := parseCostSpec costStr then
        let matSl := LowerSlice.ofClean matStr0
        if let some preShare := matSl.dropSuffixLow? " that share a card type" then
          if let some n := parseNatWord? preShare then
            return some (.craft .anyObject (.countSharingCardType n) cost false)
        if matSl.low == "one or more" then
          return some (.craft .anyObject .oneOrMore cost false)
        if matSl.low.contains ", and " then
          let normItems := (matSl.orig.replace ", and " ", ").splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
          if normItems.length ≥ 2 && normItems.all (fun it =>
              let il := lower it
              il.startsWith "a " || il.startsWith "an ") then
            let mut preds : Array ObjectPred := #[]
            let mut allOk := true
            for it in normItems do
              match parseNounPhrase it with
              | some np =>
                let cleanP := match np.filter.pred with
                  | .isKind .card => .anyObject
                  | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
                  | other => other
                preds := preds.push cleanP
              | none => allOk := false
            if allOk && preds.size ≥ 2 then
              return some (.craft .anyObject (.oneOfEach preds) cost false)
        let (cnt?, nounStr0) : Option CostCountSpec × String :=
          if let some r := matSl.dropPrefixLow? "one or more " then (some .oneOrMore, r)
          else if let some r := matSl.dropPrefixLow? "an " then (some (.exact 1), r)
          else if let some r := matSl.dropPrefixLow? "a " then (some (.exact 1), r)
          else if let some (nPart, r) := matSl.splitFirstLow? " or more " false then
            match parseNatWord? nPart with
            | some 1 => (some .oneOrMore, r)
            | some n => (some (.atLeast n), r)
            | none => (none, matSl.orig)
          else
            let ws := splitWords matSl.orig
            if hws : ws.size ≥ 2 then
              match parseNatWord? ws[0] with
              | some n => (some (.exact n), String.intercalate " " (ws.extract 1 ws.size).toList)
              | none => (none, matSl.orig)
            else if ws.size == 1 then
              (some (.exact 1), matSl.orig)
            else (none, matSl.orig)
        if let some cnt := cnt? then
          let nSl := LowerSlice.ofClean nounStr0
          let gyOnly : Bool := nSl.endsWithLow " cards" || nSl.endsWithLow " card"
          let nounNorm := nounStr0.replace " and/or " " or " |>.replace " AND/OR " " or "
          if let some np := parseNounPhrase nounNorm then
            let cleanPred :=
              match np.filter.pred with
              | .isKind .card => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
              | other => other
            return some (.craft cleanPred cnt cost gyOnly)

  return none

/-- Parse a single keyword ability phrase into `KeywordAbility` (CR 702).
Never accepts `"can't be blocked"` (CR 509.1b — a static ability, not a keyword). -/
def parseKeywordAbility (raw : String) : Option KeywordAbility :=
  let s := stripTrailingPeriod (stripReminderText raw)
  if s.isEmpty then none
  else
    (KeywordAbility.ofSimpleName? s).orElse fun _ =>
      let sl := LowerSlice.of s
      (parseSimpleAndParamKeyword? sl).orElse fun _ =>
        parseCostCyclingEquipKeyword? sl

/-- Parse a single keyword line (e.g., `"Flying, vigilance"`, `"Prowess, prowess"`,
`"Flying, protection from white and from black"`, `"Ward—Discard a card or pay {2}."`)
into an array of `KeywordAbility`s, retaining multiplicity for cumulative keywords.
Returns `none` if any clause on the line is not a keyword ability. -/
def parseKeywordLine (raw : String) : Option (Array KeywordAbility) := Id.run do
  let s := stripTrailingPeriod (stripReminderText raw)
  if s.isEmpty then return none

  if let some kw := parseKeywordAbility s then
    return some #[kw]

  -- Dual kicker (`"Kicker {G} and/or {1}{U}"`, CR 702.33b, e.g. Wastescape Battlemage).
  if let some kickRest := dropPrefixCI? s "kicker " then
    if let some (c1Str, c2Str) := splitFirstCI? kickRest " and/or " then
      match parseCostSpec c1Str, parseCostSpec c2Str with
      | some c1, some c2 => return some #[.kicker c1, .kicker c2]
      | _, _ => pure ()

  let semiParts := (s.splitOn ";").map (fun p => p.trimAscii.copy) |>.filter (!·.isEmpty)
  let mut out : Array KeywordAbility := #[]
  for semi in semiParts do
    if let some kw := parseKeywordAbility semi then
      out := out.push kw
    else
      let commaParts := (semi.splitOn ",").map (fun p => p.trimAscii.copy) |>.filter (!·.isEmpty)
      for part in commaParts do
        if let some kw := parseKeywordAbility part then
          out := out.push kw
        else if let some qRest := dropPrefixCI? part "protection from " then
          let pieces := (qRest.replace " and from " " and ").splitOn " and "
          let mut parsedAny := false
          for piece in pieces do
            match parseProtectionQuality? piece with
            | some q =>
              out := out.push (.protection q)
              parsedAny := true
            | none => return none
          if !parsedAny then return none
        else
          return none
  if out.isEmpty then return none else return some out

/-- Parse a comma/`and`-separated list of inline granted keywords (`"flying, trample, and haste"`),
sorted by canonical `KeywordAbility.displayOrder`. -/
def parseKeywordList? (raw : String) : Option (Array KeywordAbility) := Id.run do
  if let some k := parseKeywordAbility raw then
    return some #[k]
  let parts := splitTopLevelList ((cleanClause raw).replace " and from " ", protection from ")
  if parts.isEmpty then return none
  let mut out : Array KeywordAbility := #[]
  for p in parts do
    match parseKeywordAbility p with
    | some k => out := out.push k
    | none => return none
  return some (out.qsort (fun a b => a.displayOrder < b.displayOrder))

end Mtg.Engine.Parser
