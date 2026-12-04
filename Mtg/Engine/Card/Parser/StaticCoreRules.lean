import Mtg.Engine.Card.Parser.StaticTables
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.CostKeywordGrammar

/-!
# Stage-4c-ii Core Unconditional Static Rules (`StaticCoreRules`)

Compositional parser for core unconditional static rules (`parseCoreStaticRules`:
Enchant restrictions, cost modifiers, play/player/combat/game/trigger rules, and
ETB/replacement effects), compiling in parallel with `RefObjDest`,
`TokenEmblemGrammar`, and `ContinuousModGrammar`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### Core Unconditional Static Rules (Enchant, Cost Modifiers, Play/Game Rules, ETB/Replacements) -/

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

def parseCoreStaticRules (raw : String) (cardName : String := "") :
    Option (Array StaticAbility) := Id.run do
  let cleaned := cleanClause (stripReminderText raw)
  if cleaned.isEmpty then return none
  let cleanSl := LowerSlice.of cleaned
  -- Do not intercept triggered abilities (`When`/`Whenever`/`At the beginning`) or activated abilities (`:`)
  -- unless the colon is inside quotes (`Creatures you control have "{T}: Add ..."`).
  if cleanSl.startsWithLow "when " || cleanSl.startsWithLow "whenever " || cleanSl.startsWithLow "at the beginning" then
    return none
  let beforeQuote := (cleaned.splitOn "\"").headD cleaned
  if beforeQuote.contains ':' then
    return none

  let selfNorm := cleanClause (replaceCardNameOutsideQuotes cleaned cardName "this permanent")
  let sl := LowerSlice.of selfNorm
  let selfLow := sl.low

  -- 0. O(1) exact-match unconditional rules
  if let some sas := exactCoreStaticMap.get? selfLow then
    return some sas

  -- 1. Aura Enchant restrictions (CR 303.4a) — skip plain `"Enchant creature"` (default Aura target)
  if let some rest := cleanSl.dropPrefixLow? "enchant " then
    let rLow := lower rest
    if rLow == "creature" then return none
    if rLow == "artifact or non-aura enchantment" then
      return some #[StaticAbility.enchantArtifactOrNonAuraEnchantment]
    if rLow == "creature you control" then
      return some #[StaticAbility.enchantCreatureYouControl]
    if let some slot := parseTargetSlot ("target " ++ rest) then
      return some #[.enchantRestriction { slot with count := .exact 1 }]
    return none

  -- 2. Self spell cost reductions / free casts (CR 601.2f)
  if let some rest := sl.dropPrefixLow? "this spell costs {x} less to cast, where x is " then
    let rLow := lower rest
    if rLow == "the total power of creatures you control with flying" then
      return some #[StaticAbility.costReductionEqualFlyingPower]
    if rLow == "the greatest number of artifacts an opponent controls" then
      return some #[StaticAbility.costReductionEqualOppArtifacts]
    if rLow == "the greatest power among creatures you control" then
      return some #[StaticAbility.costReductionGreatestPower]
    if rLow == "the greatest toughness among creatures you control" then
      return some #[StaticAbility.costReductionGreatestToughness]
    if let some v := parseValueExpr rest then
      return some #[.costModifier none .thisSpell (.reduceGeneric v)]
    return none

  if sl.startsWithLow "this spell costs " && selfLow.contains " less to cast" then
    let some k := firstGenericBraceNat? cleaned | return none
    if selfLow.contains "dealt damage this turn" then
      return some #[StaticAbility.costReductionIfTargetDamaged k]
    if selfLow.contains "tapped creature" then
      return some #[StaticAbility.costReductionIfTargetTapped k]
    if selfLow.contains "attacking nontoken" then
      return some #[StaticAbility.costReductionIfTargetAttackingNontoken k]
    if selfLow.contains "attacking creature" then
      return some #[StaticAbility.costReductionIfTargetAttacking k]
    if selfLow.contains "if a creature died this turn" then
      return some #[StaticAbility.costReductionIfCreatureDied k]
    if selfLow.contains "if you've cast a noncreature spell this turn" then
      return some #[StaticAbility.costsLessIfCastNoncreature k]
    if let some (_, eachStr) := splitFirstCI? cleaned " less to cast for each " then
      if let some v := parseValueExpr ("for each " ++ eachStr) then
        let amt := if k == 1 then v else ValueExpr.binary .mul (.const (Int.ofNat k)) v
        return some #[.costModifier none .thisSpell (.reduceGeneric amt)]
      if let some np := parseNounPhrase eachStr then
        let cnt := ValueExpr.aggregate .count .one np.filter.toExpr
        let amt := if k == 1 then cnt else ValueExpr.binary .mul (.const (Int.ofNat k)) cnt
        return some #[.costModifier none .thisSpell (.reduceGeneric amt)]
      return none
    if let some (_, condStr) := splitFirstCI? cleaned " less to cast if " then
      if let some cond := parseStaticCondition? condStr cardName then
        return some #[.costModifier (some cond) .thisSpell (.reduceGeneric (.const k))]
      return none
    if sl.endsWithLow " less to cast" then
      return some #[.costModifier none .thisSpell (.reduceGeneric (.const k))]
    return none

  if selfLow.contains "without paying its mana cost" && selfLow.contains "commander" then
    return some #[StaticAbility.freeCastIfControlCommander]

  -- 3. Multi-spell / Eminence / first-creature / not-from-hand cost modifiers & flash
  if sl.startsWithLow "the first creature spell you cast each turn costs " then
    let some k := firstGenericBraceNat? cleaned | return none
    if selfLow.contains "as though it had flash" then
      return some #[StaticAbility.firstCreatureCostsLess k, StaticAbility.firstCreatureHasFlash]
    else
      return some #[StaticAbility.firstCreatureCostsLess k]
  if selfLow.contains "from anywhere other than your hand cost" then
    let some k := firstGenericBraceNat? cleaned | return none
    return some #[StaticAbility.costReductionNotFromHand k]
  if selfLow.contains " spells you cast cost " &&
      (selfLow.contains "command zone" || sl.startsWithLow "eminence") then
    let some k := firstGenericBraceNat? cleaned | return none
    let afterSubAnchor? :=
      (splitFirstCI? cleaned "other ").map Prod.snd
      |>.orElse fun _ => (splitFirstCI? cleaned "on the battlefield, ").map Prod.snd
    if let some afterAnchor := afterSubAnchor? then
      if let some (subStr, _) := splitFirstCI? afterAnchor " spells you cast" then
        if let some sub := CardSubtype.ofOracle? subStr then
          return some #[StaticAbility.eminenceSubtypeSpellsCostLess sub k]

  -- 4. Play rules (flashIf, castExiled, graveyard restriction, finality-graveyard, once-each-turn, beam-me-up, commander)
  if let some (_, condStr) := splitFirstCI? cleaned "you may cast this spell as though it had flash if " then
    if let some cond := parseStaticCondition? condStr cardName then
      return some #[.ruleModifying (some cond) (.play (.castAsThoughFlash .you .anyObject true none))]
  if let some rest := sl.dropPrefixLow? "as long as there are " then
    if let some (numStr, tail) :=
        splitFirstCI? rest " or more cards in your graveyard, you may cast the exiled card" then
      if let some n := parseNatWord? numStr then
        if n == 7 then
          return some #[StaticAbility.castExiledWithSevenInGraveyard]
        else
          return some #[.ruleModifying (some (StaticAbility.condGraveyardAtLeast n))
            (.play (.mayPlayFrom .you .exile .anyObject (linkedExile := true)
              (castAnyColorMana := (lower tail).contains "mana of any type")))]
  if let some condStr := sl.dropPrefixLow? "you can't cast this spell unless " then
    if let some cond := parseStaticCondition? condStr cardName then
      let cond :=
        match cond with
        | .cmp .ge (.playerMetric .graveyardSize .you) (.const n) =>
          StaticAbility.condOtherCardsInGraveyardAtLeast n.toNat
        | other => other
      return some #[.ruleModifying none (.play (.castRestriction cond))]
  if sl.startsWithLow "you may cast this card from your graveyard." ||
      sl.startsWithLow "you may cast this permanent from your graveyard." then
    if selfLow.contains "enters with a finality counter on it" then
      return some #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false (enterCounter? := some .finality)))]
  if let some onceRest := sl.dropPrefixLow? "once during each of your turns, you may " then
    let oSl := LowerSlice.of onceRest
    let (landsAllowed, playRest?) : Bool × Option String :=
      if let some r := oSl.dropPrefixLow? "play " then (true, some r)
      else if let some r := oSl.dropPrefixLow? "cast " then (false, some r)
      else (false, none)
    if let some playRest := playRest? then
      let enterCtr? : Option CounterKind :=
        if oSl.low.contains "enters with a finality counter on it" then some .finality
        else none
      let firstSent := (playRest.splitOn ".").headD playRest |>.trimAscii.copy
      let parsePlayZone (zStr : String) : Option ZoneKind :=
        match lower zStr with
        | "the top of your library" | "top of your library" => some .library
        | "your graveyard" => some .graveyard
        | "exile" => some .exile
        | "outside the game" => some .outside
        | _ => none
      let stripSpellCard (p : ObjectPred) : ObjectPred :=
        match p with
        | .isKind .spell | .isKind .card => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (fun x => x != .isKind .spell && x != .isKind .card))
        | other => other
      if let some (objPart, zonesPart) := splitFirstCI? firstSent " from " then
        let (z1Str, z2Str?) :=
          match splitFirstCI? zonesPart " or from " with
          | some (a, b) => (a, some b)
          | none => (zonesPart, none)
        match parsePlayZone z1Str, parseNounPhrase objPart with
        | some z1, some np =>
          let z2? := z2Str?.bind parsePlayZone
          return some #[.ruleModifying none (.play (.mayPlayFrom .you z1 (stripSpellCard np.filter.pred) landsAllowed
            (onceEachTurn := true) (secondZone? := z2?) (enterCounter? := enterCtr?)))]
        | _, _ => pure ()
  if sl.startsWithLow "during your main phase, each card in your graveyard has beam me up" then
    let mainCond : Condition := .all #[.isYourTurn, .any #[.duringPhase .precombatMain, .duringPhase .postcombatMain]]
    let exclSelf := selfLow.contains "can't be beamed up"
    return some #[.ruleModifying (some mainCond)
      (.play (.mayPlayFrom .you .graveyard .anyObject false (asBeamMeUp := true) (cantReturnSource := exclSelf)))]
  if sl.endsWithLow " can be your commander" then
    return some #[StaticAbility.canBeCommander]

  -- 5. Player / Combat / Game / Trigger rules
  if let some rest := sl.dropPrefixLow? "you can't sacrifice " then
    if let some np := parseNounPhrase rest then
      return some #[.ruleModifying none (.player (.cantSacrifice .you np.filter.pred))]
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
  if let some (subjStr, rest) := sl.splitFirstLow? " can't be the target of " false then
    let rSl := LowerSlice.of rest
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
      let subj? : Option StaticSubject :=
        if isSelfObjectPhrase subjStr then some .self
        else (parseNounPhrase subjStr).map fun np => .matching np.filter
      if let (some subj, some sp) := (subj?, srcPred?) then
        return some #[.ruleModifying none (.game (.cantBeTargetedBy subj sp ctrl abOnly))]
  if sl.startsWithLow "if you gaining life causes a triggered ability of " &&
      sl.endsWithLow " to trigger, that ability triggers an additional time" then
    if let some rest := sl.dropPrefixLow? "if you gaining life causes a triggered ability of " then
      if let some scStr := dropSuffixCI? rest " to trigger, that ability triggers an additional time" then
        if let some np := parseNounPhrase scStr then
          return some #[.ruleModifying none (.trigger (.extraTrigger np.filter 1 (some (.gainedLife 1))))]
  if sl.startsWithLow "if " && selfLow.contains " entering causes a triggered ability of " &&
      sl.endsWithLow " to trigger, that ability triggers an additional time" then
    if let some rest := sl.dropPrefixLow? "if " then
      if let some (entStr, afterEnt) := splitFirstCI? rest " entering causes a triggered ability of " then
        if let some scStr := dropSuffixCI? afterEnt " to trigger, that ability triggers an additional time" then
          match parseNounPhrase entStr, parseNounPhrase scStr with
          | some entNp, some scNp =>
            return some #[.ruleModifying none (.trigger (.extraTrigger scNp.filter 1 (some (.permanentEntered entNp.filter.pred))))]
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

  -- 6. ETB / As-enters / Replacement effects (CR 614 / 615)
  if let some rest := sl.dropPrefixLow? "if you would gain life, you gain " then
    if let some multStr := dropSuffixCI? rest " times that much life instead" then
      if let some m := parseNatWord? multStr then
        return some #[.replacement none (.modifyLifeGain .you 0 m)]
    if let some addStr := dropPrefixCI? rest "that much life plus " then
      if let some nStr := dropSuffixCI? addStr " instead" then
        if let some n := parseNatWord? nStr then
          return some #[.replacement none (.modifyLifeGain .you n 1)]
  if sl.startsWithLow "if you would draw a card, you " &&
      selfLow.contains "choose land or nonland and reveal cards from the top of your library until you reveal a card of the chosen kind" then
    let opt := selfLow.contains "may instead"
    return some #[.replacement none (.replaceDrawWithRevealUntil .you opt)]
  if let some scopeStr := sl.dropSuffixLow? " enter untapped" then
    if let some np := parseNounPhrase scopeStr then
      return some #[.replacement none (.entersUntapped np.filter)]
  if let some rest := sl.dropPrefixLow? "if " then
    if let some (scopeStr, condTail) := splitFirstCI? rest " would enter while " then
      if let some condStr := dropSuffixCI? condTail ", instead it enters tapped and attacking" then
        match parseNounPhrase scopeStr, parseCondition condStr with
        | some np, some c =>
          return some #[.replacement (some c) (.entersTappedAndAttacking np.filter)]
        | _, _ => pure ()
    if let some (scopeStr, tail) := splitFirstCI? rest " would be destroyed, instead remove all " then
      if let some (kindStr, _) := splitFirstCI? tail " counters from it" then
        let kWords := (splitWordsRaw kindStr).toList.map lower
        match parseNounPhrase scopeStr, CounterKind.ofPrefix kWords with
        | some np, some (k, consumed) =>
          if consumed == kWords.length then
            return some #[.replacement none (.saveFromDestroyRemoveCounters np.filter k)]
        | _, _ => pure ()
    if let some (preOn, afterOn) := splitFirstCI? rest " counters on " then
      let preLow := lower preOn
      let afterLow := lower afterOn
      let isYouWould := preLow.startsWith "you would put one or more"
      if isYouWould && afterLow.contains "twice that many" then
        if let some (scopeStr, _) := splitFirstCI? afterOn ", put twice that many" then
          let kindStr := ((dropPrefixCI? preOn "you would put one or more ").orElse fun _ =>
            dropPrefixCI? preOn "you would put one or more") |>.getD "" |>.trimAscii.copy
          let kOpt? : Option (Option CounterKind) :=
            if kindStr.isEmpty then some none
            else
              let kWords := (splitWordsRaw kindStr).toList.map lower
              match CounterKind.ofPrefix kWords with
              | some (k, consumed) => if consumed == kWords.length then some (some k) else none
              | none => none
          match parseNounPhrase scopeStr, kOpt? with
          | some np, some k? =>
            return some #[.replacement none (.modifyCountersPut np.filter k? (some .you) 0 2)]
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
        if let some (scopeStr, rhsStr) := splitFirstCI? afterPut ", " then
          let rLow := lower rhsStr
          match parseNounPhrase scopeStr, kOpt? with
          | some np, some k? =>
            if rLow.contains "twice that many" then
              return some #[.replacement none (.modifyCountersPut np.filter k? none 0 2)]
            else if rLow.contains "that many plus one" then
              return some #[.replacement none (.modifyCountersPut np.filter k? none 1 1)]
          | _, _ => pure ()
  if selfLow.contains "enters tapped" && selfLow.contains " life" &&
      (selfLow.contains "you may pay " || selfLow.contains "unless you pay ") then
    let afterPay? :=
      (splitFirstCI? selfLow "you may pay ").map Prod.snd
      |>.orElse fun _ => (splitFirstCI? selfLow "unless you pay ").map Prod.snd
    if let some afterPay := afterPay? then
      let digits := (afterPay.takeWhile Char.isDigit).copy
      if !digits.isEmpty then
        return some #[StaticAbility.entersTappedUnlessPayLife digits.toNat!]
  if selfLow.contains "you may behold " && selfLow.contains "if you don't" && selfLow.contains "enters tapped" then
    if let some (_, afterBehold) := splitFirstCI? cleaned "you may behold " then
      let head := (afterBehold.splitOn ".").headD afterBehold |>.trimAscii.copy
      let word := (dropPrefixCI? head "an ").orElse (fun _ => dropPrefixCI? head "a ") |>.getD head
      if let some sub := CardSubtype.ofOracle? word then
        return some #[StaticAbility.entersTappedUnlessBehold sub]
  if selfLow.contains "you may reveal " && selfLow.contains "from your hand" &&
      selfLow.contains "if you don't" && selfLow.contains "enters tapped" then
    if let some (_, afterRev) := splitFirstCI? cleaned "you may reveal " then
      let head := (afterRev.splitOn ".").headD afterRev |>.trimAscii.copy
      if let some ci := parseCostItem ("reveal " ++ head) then
        return some #[.replacement none (.entersTappedUnlessPay (CostSpec.ofItem ci))]
  if let some (head, unlessRev) := sl.splitFirstLow? " enters tapped unless you reveal " false then
    if isSelfObjectPhrase head then
      if let some ci := parseCostItem ("reveal " ++ unlessRev) then
        return some #[.replacement none (.entersTappedUnlessPay (CostSpec.ofItem ci))]
  if let some (head, unlessStr) := sl.splitFirstLow? " enters tapped unless " false then
    if isSelfObjectPhrase head then
      if let some cond := parseStaticCondition? unlessStr cardName then
        return some #[StaticAbility.entersTappedUnless cond]
  if let some head := sl.dropSuffixLow? " enters tapped" then
    if isSelfObjectPhrase head then
      return some #[StaticAbility.entersTapped]
  if let some head := sl.dropSuffixLow? " enters prepared" then
    if isSelfObjectPhrase head then
      return some #[StaticAbility.entersPrepared]
  if selfLow.contains "enters with a hope counter" && selfLow.contains "for each creature you control" then
    return some #[StaticAbility.entersWithHopePerCreature]
  if selfLow.contains "additional +1/+1 counters" && selfLow.contains "toughness" then
    return some #[StaticAbility.othersEnterWithPlusOneEqualToughness]
  if let some (scopeStr, afterWith) := sl.splitFirstLow? " enter with " false then
    if !isSelfObjectPhrase scopeStr then
      let (ctrBase0, perEach?) :=
        match splitFirstCI? afterWith " for each " with
        | some (a, b) => (a, some b)
        | none => (afterWith, none)
      let trimmed0 := (dropSuffixCI? ctrBase0 " on them").orElse
        (fun _ => dropSuffixCI? ctrBase0 " on it") |>.getD ctrBase0
      let isAdd := (lower trimmed0).contains "additional "
      let trimmed := (dropPrefixCI? trimmed0 "an additional ").map ("a " ++ ·)
        |>.orElse (fun _ =>
          match splitFirstCI? trimmed0 " additional " with
          | some (nStr, rest) => some (nStr ++ " " ++ rest)
          | none => none)
        |>.getD trimmed0
      match parseNounPhrase scopeStr, parseFlexCounterCount? trimmed, perEach? with
      | some np, some (.const n, some kind), some eachStr =>
        let val? := (parseValueExpr ("the number of " ++ eachStr)).orElse
          (fun _ => (parseValueExpr ("for each " ++ eachStr)).orElse
            (fun _ => parseValueExpr eachStr))
        if let some v := val? then
          let total := if n == 1 then v else .binary .mul (.const n) v
          return some #[.replacement none (.entersWithCounters (.matching np.filter) kind total isAdd)]
      | some np, some (v, some kind), none =>
        return some #[.replacement none (.entersWithCounters (.matching np.filter) kind v isAdd)]
      | _, _, _ => pure ()
  if let some (head, afterWith) := sl.splitFirstLow? " enters with " false then
    if isSelfObjectPhrase head then
      let (ctrBase0, perEach?) :=
        match splitFirstCI? afterWith " for each " with
        | some (a, b) => (a, some b)
        | none => (afterWith, none)
      let trimmed := (dropSuffixCI? ctrBase0 " on it").orElse
        (fun _ => (dropSuffixCI? ctrBase0 " on him").orElse
          (fun _ => dropSuffixCI? ctrBase0 " on her")) |>.getD ctrBase0
      if let some (cntVal, some kind) := parseFlexCounterCount? trimmed then
        match cntVal, perEach? with
        | .const n, some eachStr =>
          let val? := (parseValueExpr eachStr).orElse
            (fun _ => (parseValueExpr ("for each " ++ eachStr)).orElse
              (fun _ => parseValueExpr ("the number of " ++ eachStr)))
          if let some v := val? then
            let total := if n == 1 then v else .binary .mul (.const n) v
            return some #[StaticAbility.entersWithCounters kind total]
        | v, none => return some #[StaticAbility.entersWithCounters kind v]
        | _, _ => pure ()
  if sl.startsWithLow "as " && selfLow.contains " enters, choose " then
    if sl.endsWithLow "choose a creature type" then
      return some #[StaticAbility.asEntersChooseCreatureType]
    if sl.endsWithLow "choose odd or even" then
      return some #[StaticAbility.asEntersChooseOddEven]
    if sl.endsWithLow "choose a card type" then
      return some #[StaticAbility.asEntersChooseCardType]
    if sl.endsWithLow "choose a nonland card name" then
      return some #[StaticAbility.asEntersChooseNonlandCardName]
    if sl.endsWithLow "choose a color" then
      return some #[.replacement none (.asEntersChoose .color)]
    if let some (_, rangeStr) := sl.splitFirstLow? "choose a number between " false then
      if let some (loStr, hiStr) := splitFirstCI? rangeStr " and " then
        match parseNatWord? loStr, parseNatWord? hiStr with
        | some lo, some hi =>
          return some #[.replacement none (.asEntersChoose (.numberRange lo hi))]
        | _, _ => pure ()
  if sl.startsWithLow "as " && selfLow.contains " enters, you may have it become a copy of any creature on the battlefield until end of turn, except it has haste" then
    return some #[StaticAbility.asEntersMayCopyCreatureHasteUntilEot]
  if selfLow.contains "if you would create a food token" && selfLow.contains "treasure" then
    return some #[StaticAbility.foodAlsoCreatesTreasure]
  if selfLow.contains "twice that many of those tokens are created instead" then
    return some #[StaticAbility.tokenDoubling]
  if let some (beforeTimes, _) := sl.splitFirstLow? " times that many of those tokens are created instead" false then
    let factorWord := (beforeTimes.splitOn ",").getLastD beforeTimes |>.trimAscii.copy
    if let some factor := parseNatWord? factorWord then
      if factor > 1 then
        return some #[.replacement none (.multiplyTokens .you factor)]
  if selfLow.contains "except the first one you draw in each of your draw steps" then
    return some #[StaticAbility.drawTwoExceptFirstDrawStep]

  -- 7. Continuous abilities previously stored as CardDef fields
  if selfLow.contains "creatures you control have" && selfLow.contains "add one mana of any color" then
    return some #[StaticAbility.grantCreaturesTapAddAnyColor]
  if selfLow.contains "lands you control have" && selfLow.contains "add one mana of any color" then
    return some #[StaticAbility.grantLandsTapAnyColor]
  if selfLow.contains "lore counters among sagas you control" && selfLow.contains "hexproof and indestructible" then
    if let some (_, afterAre) := sl.splitFirstLow? "there are " false then
      let numWord := (afterAre.splitOn " ").headD ""
      if let some n := parseNatWord? numWord then
        return some #[StaticAbility.hexproofIndestructibleIfLore n]
  if selfLow.contains "for each mountain you control" && selfLow.contains "gets +" then
    if let some (_, afterPlus) := sl.splitFirstLow? "gets +" false then
      let digits := (afterPlus.takeWhile Char.isDigit).copy
      if !digits.isEmpty then
        return some #[StaticAbility.powerPerMountain digits.toNat!]
  if selfLow.contains "gets +1/+1 for each unspent mana you have" then
    return some #[StaticAbility.powerPerUnspentMana]
  if selfLow.contains "creatures you control with toxic have lifelink" then
    return some #[StaticAbility.corruptedToxicLifelink]

  return none


end Mtg.Engine.Parser
