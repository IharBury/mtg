import Std.Data.HashMap
import Mtg.Engine.Card.StaticAbility
import Mtg.Engine.Card.Keywords
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprGrammar
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.CostKeywordGrammar
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.TokenEmblemGrammar
import Mtg.Engine.Card.Parser.RefObjGrammar
import Mtg.Engine.Card.Parser.ContinuousModGrammar

/-!
# Stage-4c Unified Static Ability Grammar (`StaticGrammar`)
(CR 113.3d / 604 / 613 / 614–616 / 722.2)

Consolidates all static-ability parsing (previously split across
`SubGrammars.parseStaticAbilityLine`, `SubGrammars.parseNovelStaticAbilityLine`,
and `AbilityGrammar.parseStaticAbilityComp`) into a single `Std.HashMap` +
`LowerSlice`-dispatched grammar:
- `parseStaticAbilityWith (qp : QuotedAbilityParsers)` — handles CR 722.2 Station
  striations, recursive quoted `"..."` granted abilities, Enchant restrictions,
  spell/ability cost modifiers, play/player/combat/game/trigger rules, ETB &
  replacement effects, CDAs, scaling buffs, and general `<scope> <ContinuousMod>`.
- `parseStaticAbilityLine` / `parseNovelStaticAbilityLine` — thin standalone
  entry points passing `QuotedAbilityParsers.empty`.
- `parseStaticOrInstrCond?` — shared condition helper for static & activated
  ability restrictions.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### Static Scope & Condition Helpers -/

private def exactStaticScopeMap : Std.HashMap String ObjectFilter :=
  Std.HashMap.ofList [
    ("equipped creature", ObjectFilter.equippedCreature),
    ("enchanted creature", ObjectFilter.enchantedCreature),
    ("enchanted permanent", ObjectFilter.enchantedPermanent),
    ("creatures you control", StaticAbility.scopeCreaturesYouControl),
    ("other creatures you control", StaticAbility.scopeOtherCreaturesYouControl),
    ("creatures your opponents control", StaticAbility.scopeOpponentsCreatures),
    ("lands you control", StaticAbility.scopeLandsYouControl),
    ("planeswalkers you control", StaticAbility.scopePlaneswalkersYouControl),
    ("artifacts and creatures you control",
      { zones := .battlefield, pred := .all #[.any #[.hasType .artifact, .hasType .creature], .controlledBy .you] }),
    ("creatures you control that are equipped",
      { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you, .hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }] }),
    ("each creature you control that you've put one or more +1/+1 counters on this turn",
      { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you, .history (.receivedCounterThisTurn (some .plusOnePlusOne) (some .you))] }),
    ("other heroes you control",
      { zones := .battlefield, pred := .all #[.otherThan .this, .hasSubtype (.literal .hero), .controlledBy .you] })
  ]

/-- Parse the target/affected `ObjectFilter` scope of a static ability. -/
def parseStaticScope? (raw : String) (cardName : String) : Option ObjectFilter :=
  let s := cleanClause (replaceCardNameOutsideQuotes raw cardName "this permanent")
  let sl := LowerSlice.of s
  let l := sl.low
  if DiscourseCtx.isSelfPhrase l || l == "this" || l == "it" then
    some StaticAbility.scopeSelf
  else if let some sc := exactStaticScopeMap.get? l then
    some sc
  else
    let multiSub? : Option ObjectFilter :=
      match sl.dropPrefixLow? "other " >>= fun r => dropSuffixCI? r " you control" with
      | some mid =>
        match splitFirstUnquotedCI? mid " and " with
        | some (a, b) =>
          match CardSubtype.ofOracle? a, CardSubtype.ofOracle? b with
          | some sa, some sb => some (StaticAbility.scopeOtherCreaturesOfSubtypesYouControl #[sa, sb])
          | _, _ => none
        | none => none
      | none => none
    match multiSub? with
    | some f => some f
    | none =>
      match parseNounPhrase s with
      | some np =>
        match np.filter.zones.zones.toList, np.filter.pred with
        | [.battlefield], .all #[.otherThan .this, subPred@(.hasSubtype (.literal _)), .hasType .creature, .controlledBy .you] =>
          some { zones := .battlefield, pred := .all #[.otherThan .this, .hasType .creature, subPred, .controlledBy .you] }
        | [.battlefield], .all #[.otherThan .this, subPred@(.any _), .hasType .creature, .controlledBy .you] =>
          some { zones := .battlefield, pred := .all #[.otherThan .this, .hasType .creature, subPred, .controlledBy .you] }
        | _, _ => some np.filter
      | none => none

/-- Parse a static-ability or activated-restriction condition by trying unified
`ExprGrammar.parseStaticCondition?` first and falling back to discourse-aware
`RefObjGrammar.parseInstrCondition?`. -/
def parseStaticOrInstrCond? (raw cardName : String) : Option Condition :=
  (parseStaticCondition? raw cardName).orElse fun _ => parseInstrCondition? raw cardName

/-- Peel a leading (`"During your turn, ..."`, `"As long as <cond>, ..."`) or trailing
(`"... as long as <cond>"`, `"... if <cond>"`) condition from a static ability clause. -/
private def peelStaticCond (raw cardName : String) : Option Condition × String :=
  let sl := LowerSlice.ofClean raw
  if let some r := sl.dropPrefixLow? "during your turn, " then
    (some .isYourTurn, r)
  else if let some r := sl.dropPrefixLow? "as long as " then
    match splitFirstUnquotedCI? r ", " with
    | some (cStr, rest) =>
      match parseStaticOrInstrCond? cStr cardName with
      | some c => (some c, rest)
      | none => (none, sl.orig)
    | none => (none, sl.orig)
  else if let some (body, cStr) := sl.splitLastLow? " as long as " then
    match parseStaticOrInstrCond? cStr cardName with
    | some c => (some c, body)
    | none => (none, sl.orig)
  else if let some (body, cStr) := sl.splitLastLow? " if " then
    if !(lower body).startsWith "if " && lower cStr != "able" then
      match parseStaticOrInstrCond? cStr cardName with
      | some c => (some c, body)
      | none => (none, sl.orig)
    else (none, sl.orig)
  else (none, sl.orig)

/-! ### `Std.HashMap` Exact Static Rule Tables -/

private def exactCoreStaticMap : Std.HashMap String (Array StaticAbility) :=
  Std.HashMap.ofList [
    ("the first creature spell you cast each turn can be cast as though it had flash",
      #[StaticAbility.firstCreatureHasFlash]),
    ("this spell can't be countered",
      #[StaticAbility.spellCantBeCountered]),
    ("you may look at the top card of your library any time",
      #[StaticAbility.mayLookAtTopAnytime]),
    ("play with the top card of your library revealed",
      #[.ruleModifying none (.play (.lookAtTopOfLibrary .you true))]),
    ("you may play lands and cast creature spells from the top of your library",
      #[StaticAbility.mayPlayLandsFromTop, StaticAbility.mayCastCreaturesFromTop]),
    ("you may cast creature spells from the top of your library",
      #[StaticAbility.mayCastCreaturesFromTop]),
    ("you may play lands from the top of your library",
      #[StaticAbility.mayPlayLandsFromTop]),
    ("you may play lands from your graveyard",
      #[StaticAbility.mayPlayLandsFromGraveyard]),
    ("you may cast this card from exile",
      #[.ruleModifying none (.play (.mayPlayFrom .you .exile (.sameAs .this) false))]),
    ("you may cast this permanent from exile",
      #[.ruleModifying none (.play (.mayPlayFrom .you .exile (.sameAs .this) false))]),
    ("you may cast this card from your graveyard",
      #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false))]),
    ("you may cast this permanent from your graveyard",
      #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false))]),
    ("your opponents can't gain life",
      #[StaticAbility.opponentsCantGainLife]),
    ("you don't lose the game for having 0 or less life",
      #[.ruleModifying none (.player (.dontLoseForZeroLife .you))]),
    ("players can't activate planeswalkers' loyalty abilities",
      #[.ruleModifying none (.player (.forbidAbilityActivation .any .loyalty))]),
    ("players can't activate loyalty abilities",
      #[.ruleModifying none (.player (.forbidAbilityActivation .any .loyalty))]),
    ("this creature can't attack alone",
      #[.ruleModifying none (.combat (.cantAttackAlone .self))]),
    ("this permanent can't attack alone",
      #[.ruleModifying none (.combat (.cantAttackAlone .self))]),
    ("permanents can't phase in",
      #[.ruleModifying none (.game (.cantPhaseIn { zones := .battlefield, pred := .anyObject }))]),
    ("you can't lose the game",
      #[.ruleModifying none (.player (.cantLoseGame .you))]),
    ("your opponents can't win the game",
      #[.ruleModifying none (.player (.cantWinGame .opponent))]),
    ("during combat, players can't cast spells or activate abilities that aren't mana abilities",
      #[StaticAbility.noSpellsOrAbilitiesDuringCombat]),
    ("spells with the chosen name can't be cast",
      #[StaticAbility.chosenNameSpellsCantBeCast]),
    ("if you would draw a card, draw two cards instead",
      #[.replacement none (.extraDraw .you 2 false)]),
    ("if you would gain life, you gain twice that much life instead",
      #[.replacement none (.modifyLifeGain .you 0 2)]),
    ("this land enters tapped. as it enters, choose a color",
      #[StaticAbility.entersTappedChooseColor]),
    ("if you would lose unspent mana, that mana becomes colorless instead",
      #[StaticAbility.unspentManaBecomesColorless]),
    ("you and creatures you control have protection from the chosen card type",
      #[StaticAbility.protectionFromChosenCardType]),
    ("if a creature an opponent controls would die, exile it instead",
      #[StaticAbility.exileOpponentsDyingCreatures])
  ]

private def exactCondStaticMap : Std.HashMap String (Option Condition → Array StaticAbility) :=
  Std.HashMap.ofList [
    ("you may look at the top card of your library any time",
      fun c => #[.ruleModifying c (.play (.lookAtTopOfLibrary .you))]),
    ("you may cast creature spells from the top of your library",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .library (.hasType .creature) false))]),
    ("you may play lands from the top of your library",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .library (.hasType .land) true))]),
    ("you may play lands and cast creature spells from the top of your library",
      fun c => #[
        .ruleModifying c (.play (.mayPlayFrom .you .library (.hasType .land) true)),
        .ruleModifying c (.play (.mayPlayFrom .you .library (.hasType .creature) false))
      ]),
    ("each creature you control with toughness greater than its power assigns combat damage equal to its toughness rather than its power",
      fun c => #[.ruleModifying c (.combat (.assignCombatDamageByToughness StaticAbility.scopeCreaturesYouControl true))]),
    ("creatures you control assign combat damage equal to toughness if greater",
      fun c => #[.ruleModifying c (.combat (.assignCombatDamageByToughness StaticAbility.scopeCreaturesYouControl true))]),
    ("you have no maximum hand size",
      fun c => #[.ruleModifying c (.player (.maxHandSize .you none))]),
    ("you have hexproof",
      fun c => #[.ruleModifying c (.player (.hexproof .you none))]),
    ("your opponents can't cast spells during your turn",
      fun _ => #[StaticAbility.opponentsCantCastOnYourTurn]),
    ("if this card is in your opening hand, you may begin the game with it on the battlefield",
      fun _ => #[StaticAbility.mayBeginOnBattlefield]),
    ("if this permanent is in your opening hand, you may begin the game with it on the battlefield",
      fun _ => #[StaticAbility.mayBeginOnBattlefield]),
    ("planeswalkers you control aren't put into their owners' graveyards for having 0 loyalty",
      fun _ => #[StaticAbility.planeswalkersSurviveZeroLoyalty]),
    ("during combat phase, players can't cast spells or activate abilities that aren't mana abilities",
      fun _ => #[StaticAbility.noSpellsOrAbilitiesDuringCombat]),
    ("during combat, players can't cast spells or activate abilities that aren't mana abilities",
      fun _ => #[StaticAbility.noSpellsOrAbilitiesDuringCombat]),
    ("you may activate abilities of creatures you control as though those creatures had haste",
      fun _ => #[StaticAbility.activateCreaturesAsThoughHaste]),
    ("each power-up ability of permanents you control can be activated an additional time",
      fun _ => #[StaticAbility.extraPowerUpActivation]),
    ("you may cast spells as though they had flash",
      fun c => #[.ruleModifying c (.play (.castAsThoughFlash .you .anyObject false none))]),
    ("you may cast spells with mana value less than or equal to the number of creatures you control from your hand without paying their mana costs",
      fun _ => #[StaticAbility.castFromHandFreeUpToCreatures]),
    ("artifacts and creatures entering the battlefield don't cause abilities to trigger",
      fun _ => #[StaticAbility.enteringArtifactsCreaturesDontTrigger]),
    ("noncreature spells you cast have improvise",
      fun _ => #[StaticAbility.noncreatureSpellsHaveImprovise]),
    ("instant and sorcery spells you control have split second",
      fun _ => #[StaticAbility.instantSorcerySplitSecond]),
    ("creatures with flying can't attack you or block creatures you control",
      fun c => #[.ruleModifying c (.all #[
        .combat (.cantAttackPlayer (.all #[.hasType .creature, .hasKeyword (.simple .flying)]) .you none),
        .combat (.cantBlockMatching (.all #[.hasType .creature, .hasKeyword (.simple .flying)]) (.all #[.hasType .creature, .controlledBy .you]))
      ])]),
    ("you may pay {0} rather than pay the equip cost of the first equip ability you activate each turn",
      fun _ => #[StaticAbility.firstEquipFreeIfEnduringStory]),
    ("instant and sorcery spells you cast cost {x} less to cast, where x is equipped creature's power",
      fun _ => #[StaticAbility.instantSorceryCostReductionEqualEquippedPower]),
    ("instant and sorcery spells you cast with mana value 4 or greater cost {x} less to cast, where x is this permanent's power",
      fun _ => #[StaticAbility.instantSorceryCostLessEqualPower]),
    ("instant and sorcery spells you cast with mana value 4 or greater cost {x} less to cast, where x is this creature's power",
      fun _ => #[StaticAbility.instantSorceryCostLessEqualPower]),
    ("prevent all damage that would be dealt to this",
      fun _ => #[StaticAbility.preventAllDamageToThis]),
    ("prevent all damage that would be dealt to this permanent",
      fun _ => #[StaticAbility.preventAllDamageToThis]),
    ("double all damage equipped creature would deal",
      fun _ => #[StaticAbility.equippedDealsDoubleDamage]),
    ("if one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead",
      fun _ => #[StaticAbility.extraPlusOneCounter]),
    ("if you would put one or more counters on a permanent you control, put that many plus one of each of those kinds of counters on that permanent instead",
      fun _ => #[StaticAbility.extraCounterOnPermanents]),
    ("if a creature you control would connive, instead you draw a card, then that creature connives",
      fun _ => #[StaticAbility.extraDrawOnConnive]),
    ("this permanent gets +2/+0 for every seven cards in your graveyard",
      fun _ => #[StaticAbility.powerPerSevenInGraveyard]),
    ("this creature gets +2/+0 for every seven cards in your graveyard",
      fun _ => #[StaticAbility.powerPerSevenInGraveyard]),
    ("this permanent gets +2/+0 for each graveyard with seven or more cards in it",
      fun _ => #[StaticAbility.powerPerFatGraveyard 2]),
    ("this creature gets +2/+0 for each graveyard with seven or more cards in it",
      fun _ => #[StaticAbility.powerPerFatGraveyard 2]),
    ("this permanent gets +1/+0 for each creature and planeswalker card in your graveyard",
      fun _ => #[StaticAbility.powerPerCreatureAndPlaneswalkerCard]),
    ("this creature gets +1/+0 for each creature and planeswalker card in your graveyard",
      fun _ => #[StaticAbility.powerPerCreatureAndPlaneswalkerCard]),
    ("equipped creature has first strike and gets +1/+0 for each instant and sorcery card in your graveyard",
      fun c => #[.continuous c ObjectFilter.equippedCreature (.all #[
        .grantKeywords #[Keyword.firstStrike],
        .modifyPT (.aggregate .count .one (.inZones .yourGraveyard (.any #[.hasType .instant, .hasType .sorcery]))) (.const 0)
      ])]),
    ("equipped creature has first strike and gets +1/+0 for the number of instant or sorcery cards in your graveyard",
      fun c => #[.continuous c ObjectFilter.equippedCreature (.all #[
        .grantKeywords #[Keyword.firstStrike],
        .modifyPT (.aggregate .count .one (.inZones .yourGraveyard (.any #[.hasType .instant, .hasType .sorcery]))) (.const 0)
      ])])
  ]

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

private def parseCoreStaticRules (raw : String) (cardName : String := "") :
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

/-! ### Novel Fallback Rules (Spell Cost Modifiers, Additional Lands, Lord Buffs) -/

private def parseNovelStaticFallback (cond? : Option Condition) (body : String) (cardName : String) :
    Option (Array StaticAbility) := Id.run do
  let bSl := LowerSlice.of body

  -- Additional lands: `"you may play N additional land(s) on each of your turns"`
  if let some rest := bSl.dropPrefixLow? "you may play " then
    let beforeAdd := (dropSuffixCI? rest " on each of your turns").getD rest
    let baLow := lower beforeAdd
    if baLow == "an additional land" then
      return some #[.ruleModifying cond? (.player (.additionalLands .you 1))]
    if let some nStr := dropSuffixCI? beforeAdd " additional lands" then
      if let some n := parseNatWord? nStr then
        return some #[.ruleModifying cond? (.player (.additionalLands .you n))]

  -- Player protection: `"you have protection from <quality>"`
  if let some qStr := bSl.dropPrefixLow? "you have protection from " then
    if let some (.protection q) := parseKeywordAbility s!"protection from {qStr}" then
      return some #[.ruleModifying cond? (.player (.protectionFrom .you q))]

  -- Spell cost modifiers: `"<pred> spells you cast / your opponents cast cost {N} less/more to cast"`
  if let some (subjPart, costPart) := (bSl.splitFirstLow? " cost " false).orElse
      (fun _ => bSl.splitFirstLow? " costs " false) then
    let cLow := lower costPart
    let isLess := cLow.contains " less to cast"
    let isMore := cLow.contains " more to cast"
    if isLess || isMore then
      if let some n := firstGenericBraceNat? costPart then
        let cm : CostModification :=
          if isLess then .reduceGeneric (.const n) else .increaseGeneric (.const n)
        let (subjMain, extraChosenType) : String × Bool :=
          match dropSuffixCI? subjPart " of the chosen type" with
          | some pre => (pre, true)
          | none => (subjPart, false)
        let sSl := LowerSlice.of subjMain
        let (caster?, predStr?) : Option PlayerFilter × Option String :=
          if sSl.low == "spells you cast" then (some .you, some "")
          else if sSl.low == "spells your opponents cast" then (some .opponent, some "")
          else
            match sSl.dropSuffixLow? " spells you cast" with
            | some p => (some .you, some p)
            | none =>
              match sSl.dropSuffixLow? " spells your opponents cast" with
              | some p => (some .opponent, some p)
              | none => (none, none)
        if let (some caster, some predStr0) := (caster?, predStr?) then
          let (predStr, extraChosenType2) : String × Bool :=
            match dropSuffixCI? predStr0 " of the chosen type" with
            | some pre => (pre, true)
            | none => (predStr0, false)
          let extraChosenType := extraChosenType || extraChosenType2
          let pLow := lower predStr
          let parseOneSpellPred (w : String) : Option ObjectPred :=
            let wl := lower (cleanClause w)
            let wl := (dropSuffixCI? wl " spells").getD ((dropSuffixCI? wl " spell").getD wl)
            if wl == "noncreature" then some (.not (.hasType .creature))
            else if let some ty := CardType.ofOracle? wl then some (.hasType ty)
            else if let some sup := Supertype.ofOracle? wl then some (.hasSupertype sup)
            else if let some sub := CardSubtype.ofOracle? (cleanClause ((dropSuffixCI? w " spells").getD ((dropSuffixCI? w " spell").getD w))) then
              some (.hasSubtype (.literal sub))
            else none
          let basePred? : Option ObjectPred :=
            if pLow.isEmpty then some .anyObject
            else if let some p := parseOneSpellPred predStr then some p
            else if let some (a, b) := splitFirstCI? predStr " and " then
              match parseOneSpellPred a, parseOneSpellPred b with
              | some pa, some pb => some (.any #[pa, pb])
              | _, _ => none
            else if let some np := parseNounPhrase (predStr ++ " spells") then
              let sp := match np.filter.pred with
                | .isKind .spell => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                | other => other
              some sp
            else none
          if let some sp0 := basePred? then
            let sp :=
              if extraChosenType then
                if sp0 == .anyObject then .hasSubtype .chosenOnSource
                else ObjectPred.andAll #[sp0, .hasSubtype .chosenOnSource]
              else sp0
            return some #[.costModifier cond? (.spells caster sp) cm]

  -- Grant keyword to spells (`"Artifact spells you cast have replicate {2}{U}"`)
  if let some (subjStr, kwStr) := bSl.splitFirstLow? " have " false then
    if !kwStr.contains '"' then
      let sSl := LowerSlice.of subjStr
      let casterPred? : Option (PlayerFilter × ObjectPred) :=
        if sSl.low == "spells you cast" then some (.you, .anyObject)
        else if let some pStr := sSl.dropSuffixLow? " spells you cast" then
          (parseNounPhrase (pStr ++ " spells")).map fun np =>
            let sp := match np.filter.pred with
              | .isKind .spell => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
              | other => other
            (.you, sp)
        else none
      if let some (caster, sp) := casterPred? then
        if let some kw := parseKeywordAbility kwStr then
          return some #[.ruleModifying cond? (.play (.grantKeywordToSpells caster sp kw false))]

  -- Continuous `<scope> get(s) +P/+T [and are goaded | for each <val> | and have/has <kws>]`
  let splitGets? := (bSl.splitFirstLow? " get " false).orElse (fun _ => bSl.splitFirstLow? " gets " false)
  if let some (subjStr, afterGets) := splitGets? then
    if let some sc := parseStaticScope? subjStr cardName then
      if let some ptStr := dropSuffixCI? afterGets " and are goaded" then
        if let some (p, t) := parsePTBonus? ptStr then
          return some #[
            .continuous cond? sc (.modifyPT (.const p) (.const t)),
            .ruleModifying cond? (.combat (.goaded (.matching sc)))
          ]
      if let some (ptStr, eachStr) := splitFirstCI? afterGets " for each " then
        if let some (p, t) := parsePTBonus? ptStr then
          let val? := (parseValueExpr ("the number of " ++ eachStr)).orElse
            (fun _ => parseValueExpr ("for each " ++ eachStr))
          if let some v := val? then
            let scale (k : Int) : ValueExpr :=
              if k == 0 then .const 0
              else if k == 1 then v
              else .binary .mul (.const k) v
            return some #[.continuous cond? sc (.modifyPT (scale p) (scale t))]
      let splitAndHas? := (splitFirstCI? afterGets " and have ").orElse
        (fun _ => splitFirstCI? afterGets " and has ")
      match splitAndHas? with
      | some (ptStr, kwStr) =>
        if let (some (p, t), some kws) := (parsePTBonus? ptStr, parseKeywordList? kwStr) then
          return some #[.continuous cond? sc (.all #[.modifyPT (.const p) (.const t), .grantKeywords kws])]
      | none =>
        if let some (p, t) := parsePTBonus? afterGets then
          return some #[.continuous cond? sc (.modifyPT (.const p) (.const t))]

  -- `"<scope> are/is goaded"`
  if let some subjStr := (bSl.dropSuffixLow? " are goaded").orElse
      (fun _ => bSl.dropSuffixLow? " is goaded") then
    if isSelfObjectPhrase subjStr then
      return some #[.ruleModifying cond? (.combat (.goaded .self))]
    else if let some sc := parseStaticScope? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.goaded (.matching sc)))]

  -- `"<self> and <scope> have <kws>"` / `"<scope> have/has <kws>"`
  let splitHas? := (bSl.splitFirstLow? " have " false).orElse (fun _ => bSl.splitFirstLow? " has " false)
  if let some (subjStr, kwStr) := splitHas? then
    if !kwStr.contains '"' then
      if let some (s1, s2) := splitFirstCI? subjStr " and " then
        if isSelfObjectPhrase s1 then
          if let (some sc2, some kws) := (parseStaticScope? s2 cardName, parseKeywordList? kwStr) then
            return some #[
              .continuous cond? StaticAbility.scopeSelf (.grantKeywords kws),
              .continuous cond? sc2 (.grantKeywords kws)
            ]
      if let (some sc, some kws) := (parseStaticScope? subjStr cardName, parseKeywordList? kwStr) then
        return some #[.continuous cond? sc (.grantKeywords kws)]

  return none

/-! ### Unified `StaticAbility` Entry Point -/

private def normStaticCm : ContinuousModification → ContinuousModification
  | .applyRule (.combat (.cantBeBlocked .self)) => .grantStatic #[StaticAbility.cantBeBlocked]
  | .all ms => .all (ms.attach.map fun ⟨m, _⟩ => normStaticCm m)
  | other => other

/-- Unified Stage-4c compositional parser for `StaticAbility` lines
(CR 113.3d / 604 / 613 / 614–616 / 722.2), accepting `QuotedAbilityParsers` for
recursive quoted `"..."` granted abilities and CR 722.2 Station striations. -/
partial def parseStaticAbilityWith (qp : QuotedAbilityParsers) (raw : String)
    (cardName : String := "") : Option (Array StaticAbility) := Id.run do
  -- 0. CR 722.2 Station striation (`N+ | [P/T] <abilities>[\n<more abilities>]`)
  let rawTrim := raw.trimAscii.copy
  let digits := (rawTrim.takeWhile Char.isDigit).copy
  if !digits.isEmpty && ((rawTrim.drop digits.length).copy.startsWith "+ |") then
    let n := digits.toNat!
    if n > 0 then
      let afterBar := ((rawTrim.drop (digits.length + 3)).copy).trimAscii.copy
      let rawLines := afterBar.splitOn "\n" |>.map (fun l => (preprocessOracleLine l).trimAscii.copy) |>.filter (!·.isEmpty)
      let mut mods : Array ContinuousModification := #[]
      let mut abLines : List String := rawLines
      -- Optional `[P/T]` header on the first line (CR 722.2c: becomes an artifact creature with base P/T)
      match rawLines with
      | first :: rest =>
        if first.startsWith "[" then
          match first.splitOn "]" with
          | ptInner :: tailParts =>
            let ptStr := (ptInner.drop 1).copy.trimAscii.copy
            let tailStr := (String.intercalate "]" tailParts).trimAscii.copy
            match ptStr.splitOn "/" with
            | [pStr, tStr] =>
              match parseNatWord? pStr.trimAscii.copy, parseNatWord? tStr.trimAscii.copy with
              | some pv, some tv =>
                mods := mods.push (.modifyTypes { mode := .add, types := #[.creature] })
                mods := mods.push (.setBasePT (some (.const (Int.ofNat pv))) (some (.const (Int.ofNat tv))))
                abLines := if tailStr.isEmpty then rest else tailStr :: rest
              | _, _ => return none
            | _ => return none
          | _ => return none
      | [] => pure ()
      for abLine in abLines do
        let (_, abBody) := extractLeadingLabel abLine
        let abLow := lower abBody
        if !hasTopLevelColon abBody && !abBody.contains '"' then
          if let some kws := parseKeywordLine abBody then
            if !kws.isEmpty then
              mods := mods.push (.grantKeywords kws)
              continue
        if hasTopLevelColon abBody then
          match qp.parseActivated abLine cardName with
          | some ab => mods := mods.push (.grantActivated #[ab]); continue
          | none => return none
        if abLow.startsWith "when " || abLow.startsWith "whenever " || abLow.startsWith "at " then
          match qp.parseTriggeredMany abLine cardName with
          | some trs => mods := mods.push (.grantTriggered trs); continue
          | none => return none
        match parseStaticAbilityWith qp abLine cardName with
        | some sas => mods := mods.push (.grantStatic sas); continue
        | none => return none
      if !mods.isEmpty then
        let combined := if mods.size == 1 then mods[0]! else .all mods
        let cond : Condition := .cmp .ge (.counterCount (some .charge) .this) (.const (Int.ofNat n))
        return some #[.continuous (some cond) StaticAbility.scopeSelf combined]
      return none

  let pre := (preprocessOracleLine raw).trimAscii.copy
  if pre.isEmpty then return none
  let (lbl?, body0) := extractLeadingLabel pre
  if let some (.anchor name) := lbl? then
    let anchorCond : Condition := .exists (.filter .this (.chosenAnchorIs name))
    let conjoinC : Option Condition → Option Condition
      | none => some anchorCond
      | some c => some (.all #[anchorCond, c])
    let wrapAnchor : StaticAbility → StaticAbility
      | .continuous c? sc m => .continuous (conjoinC c?) sc m
      | .ruleModifying c? r => .ruleModifying (conjoinC c?) r
      | .costModifier c? t m => .costModifier (conjoinC c?) t m
      | .replacement c? s => .replacement (conjoinC c?) s
      | other => other
    return (parseStaticAbilityWith qp body0 cardName).map (·.map wrapAnchor)

  -- Guard against triggered/activated lines (colon before first quote)
  let b0Low := lower body0
  if b0Low.startsWith "when " || b0Low.startsWith "whenever " || b0Low.startsWith "at the beginning" then
    return none
  let beforeQuote := (body0.splitOn "\"").headD body0
  if beforeQuote.contains ':' then
    return none

  -- 1. Quoted `"..."` granted abilities (`<scope> have "..."` or
  -- `Equipped/Enchanted creature gets ... and has "..."`), parsed recursively via `qp`!
  if body0.contains '"' then
    let (cond?, body1) := peelStaticCond body0 cardName
    let b1Sl := LowerSlice.of body1
    for (sepLow, verbW) in #[(" have ", "have"), (" has ", "has"), (" gets ", "gets"), (" get ", "get")] do
      if let some (scopeStr, modRest) := b1Sl.splitFirstLow? sepLow then
        if let some scope := parseStaticScope? scopeStr cardName then
          if let some (cm, _) := parseContinuousMod? qp { cardName } (verbW ++ " " ++ modRest) then
            return some #[.continuous cond? scope cm]

  -- 2. Core unconditional rules (Enchant, cost modifiers, rules, ETB, scaling buffs)
  if let some sas := parseCoreStaticRules pre cardName then
    if !sas.isEmpty then return some sas
  if body0 != pre then
    if let some sas := parseCoreStaticRules body0 cardName then
      if !sas.isEmpty then return some sas

  -- 3. Conditional & extended compositional static forms:
  let norm := cleanClause (replaceCardNameOutsideQuotes body0 cardName "this permanent")
  let normSl := LowerSlice.of norm
  let low := normSl.low
  let (cond?, body1) := peelStaticCond norm cardName
  let b1Sl := LowerSlice.of body1
  let bLow := b1Sl.low

  -- 3a. O(1) exact conditional/fixed rules
  if let some mk := exactCondStaticMap.get? bLow then
    return some (mk cond?)

  -- 3b. CDAs (`This power is equal to ...`, `power and toughness are each equal to ...`, Tarmogoyf CDA)
  if let some valStr := (b1Sl.dropPrefixLow? "this permanent's power and toughness are each equal to ").orElse
      (fun _ => b1Sl.dropPrefixLow? "this creature's power and toughness are each equal to ") then
    if let some v := parseValueExpr valStr then
      return some #[.characteristicDefining (.setPT (some v) (some v))]
  if let some valStr := (b1Sl.dropPrefixLow? "this power is equal to ").orElse fun _ =>
      (b1Sl.dropPrefixLow? "this permanent's power is equal to ").orElse fun _ =>
      (b1Sl.dropPrefixLow? "this creature's power is equal to ").orElse fun _ =>
      (b1Sl.dropPrefixLow? "this permanent's base power is equal to ").orElse fun _ =>
      b1Sl.dropPrefixLow? "this creature's base power is equal to " then
    if !valStr.contains " and its toughness is equal to " then
      if let some v := parseValueExpr valStr then
        return some #[.characteristicDefining (.setPT (some v) none)]
  if b1Sl.startsWithLow "this creature's power is equal to " || b1Sl.startsWithLow "this permanent's power is equal to " then
    if let some (pPart, tPart) := b1Sl.splitFirstLow? " and its toughness is equal to " then
      let pValStr := ((dropPrefixCI? pPart "this creature's power is equal to ").orElse fun _ =>
        dropPrefixCI? pPart "this permanent's power is equal to ") |>.getD pPart
      if lower tPart == "that number plus 1" then
        if let some pv := parseValueExpr pValStr then
          return some #[.characteristicDefining (.setPT (some pv) (some (.binary .add pv (.const 1))))]
      else if let some pv := parseValueExpr pValStr then
        if let some tv := parseValueExpr tPart then
          return some #[.characteristicDefining (.setPT (some pv) (some tv))]

  -- 3c. Cast restriction, max hand size, extra triggers
  if let some uStr := b1Sl.dropPrefixLow? "you can't cast this spell unless " then
    if let some uCond := parseStaticOrInstrCond? uStr cardName then
      return some #[.ruleModifying cond? (.play (.castRestriction uCond))]
  if let some nStr := b1Sl.dropPrefixLow? "your maximum hand size is " then
    if let some n := parseNatWord? nStr then
      return some #[.ruleModifying cond? (.player (.maxHandSize .you (some n)))]
  if let some r := b1Sl.dropPrefixLow? "if a triggered ability of " then
    if let some (scopeStr, _) := splitFirstUnquotedCI? r " triggers, that ability triggers an additional time" then
      if let some scope := parseStaticScope? scopeStr cardName then
        return some #[.ruleModifying cond? (.trigger (.extraTrigger scope 1))]

  -- 3d. Combat & untap rules
  if let some r := b1Sl.dropPrefixLow? "creatures can't attack you unless their controller pays " then
    let costStr := (splitFirstUnquotedCI? r " for each").map Prod.fst |>.getD r
    if let some cs := parseCostSpec costStr then
      return some #[.ruleModifying cond? (.combat (.attackTax (.hasType .creature) .you cs))]
  if let some rest := b1Sl.dropPrefixLow? "no more than " then
    if let some (nPart, tail) := (splitFirstUnquotedCI? rest " creatures can attack ").orElse
        (fun _ => splitFirstUnquotedCI? rest " creature can attack ") then
      if let some n := parseNatWord? nPart then
        let subjStr := (dropSuffixCI? tail " each combat").getD tail
        let subj : StaticSubject :=
          if DiscourseCtx.isSelfPhrase subjStr then .self
          else match parseNounPhrase subjStr with | some np => .matching np.filter | none => .self
        return some #[.ruleModifying cond? (.combat (.maxAttackersPerPermanent subj n))]
  let parseRuleSubject? (subjStr : String) : Option StaticSubject :=
    if DiscourseCtx.isSelfPhrase subjStr then some .self
    else (parseStaticScope? subjStr cardName).map .matching
  if let some subjStr := b1Sl.dropSuffixLow? " attacks each combat if able" then
    if let some subj := parseRuleSubject? subjStr then
      return some #[.ruleModifying cond? (.combat (.attacksEachCombatIfAble subj))]
  if let some subjStr := (b1Sl.dropSuffixLow? " can attack as though it didn't have defender").orElse
      (fun _ => b1Sl.dropSuffixLow? " can attack as though they didn't have defender") then
    if let some subj := parseRuleSubject? subjStr then
      return some #[.ruleModifying cond? (.combat (.attackDespiteDefender subj))]
  if let some subjStr := b1Sl.dropSuffixLow? " can't be blocked" then
    if let some subj := parseRuleSubject? subjStr then
      return some #[.ruleModifying cond? (.combat (.cantBeBlocked subj))]
  if let some (subjStr, byStr) := b1Sl.splitFirstLow? " can't be blocked by " then
    if let some subj := parseRuleSubject? subjStr then
      if let some np := parseNounPhrase byStr then
        return some #[.ruleModifying cond? (.combat (.cantBeBlockedBy subj np.filter.pred))]
  if let some (subjStr, excStr) := b1Sl.splitFirstLow? " can't be blocked except by " then
    if let some subj := parseRuleSubject? subjStr then
      let nWord := (splitWordsRaw excStr).getD 0 ""
      if let some n := parseNatWord? nWord then
        return some #[.ruleModifying cond? (.combat (.minBlockers subj n))]
  if let some (subjStr, uStr) := b1Sl.splitFirstLow? " can't attack unless " then
    if let some subj := parseRuleSubject? subjStr then
      if let some uCond := parseStaticOrInstrCond? uStr cardName then
        return some #[.ruleModifying cond? (.combat (.cantAttackUnless subj uCond))]
  if let some (subjStr, uStr) := b1Sl.splitFirstLow? " can't block unless " then
    if let some subj := parseRuleSubject? subjStr then
      if let some uCond := parseStaticOrInstrCond? uStr cardName then
        return some #[.ruleModifying cond? (.combat (.cantBlock subj (some uCond)))]
  if let some subjStr := b1Sl.dropSuffixLow? " can't block" then
    if let some subj := parseRuleSubject? subjStr then
      return some #[.ruleModifying cond? (.combat (.cantBlock subj none))]
  if let some (subjStr, tail) := b1Sl.splitFirstLow? " doesn't untap during " then
    if let some subj := parseRuleSubject? subjStr then
      let hasNoBeam := (lower tail).contains " and can't be beamed up"
      let tailClean := (splitFirstUnquotedCI? tail " and can't be beamed up").map Prod.fst |>.getD tail
      let uCond? : Option Condition :=
        match splitFirstUnquotedCI? tailClean " unless " with
        | some (_, cStr) => parseStaticOrInstrCond? cStr cardName
        | none => none
      let untapRule : RuleModification := .game (.doesntUntapDuringUntapStep subj uCond?)
      if hasNoBeam then
        return some #[.ruleModifying cond? (.all #[untapRule, .game (.cantBeBeamedUp subj)])]
      else
        return some #[.ruleModifying cond? untapRule]

  -- 3e. Ability cost modifiers (`Equip abilities ...`, `Power-up abilities ...`)
  if let some r := b1Sl.dropPrefixLow? "equip abilities you activate that target " then
    if let some (subjStr, rest) := splitFirstUnquotedCI? r " cost " then
      if let some amtStr := dropSuffixCI? rest " less to activate" then
        if let some mc := parseManaCost? amtStr then
          if DiscourseCtx.isSelfPhrase subjStr then
            return some #[StaticAbility.equipAbilitiesTargetingThisCostLess mc.genericCount]
  if let some r := b1Sl.dropPrefixLow? "power-up abilities of " then
    if let some (scopeStr, rest) := splitFirstUnquotedCI? r " cost " then
      if let some amtStr := dropSuffixCI? rest " less to activate" then
        if let some mc := parseManaCost? amtStr then
          if let some scope := parseStaticScope? scopeStr cardName then
            return some #[.costModifier cond? (.abilities .you (some .powerUp) scope none none) (.reduceGeneric (.const (Int.ofNat mc.genericCount)))]

  -- 3f. Replacements (damage mods, exert, as-enters copy, die-exile, token replacements)
  if bLow.contains "would deal noncombat damage to an opponent or a permanent an opponent controls" then
    if bLow.contains "plus x" && bLow.contains "power" then
      return some #[StaticAbility.noncombatDamagePlusSourcePower]
    else if bLow.contains "plus 1" then
      return some #[StaticAbility.noncombatDamagePlusOne]
  if bLow.contains "all other damage already dealt to it is healed" then
    return some #[StaticAbility.healOtherDamageWhenDealt]
  if b1Sl.startsWithLow "as " && bLow.contains " enters, choose mardu or jeskai" then
    return some #[StaticAbility.asEntersChooseNamedAnchors #["Mardu", "Jeskai"]]
  if b1Sl.startsWithLow "if " && bLow.contains " hasn't been exerted this turn, you may exert it as it attacks" then
    if let some rest := b1Sl.dropPrefixLow? "if " then
      if let some (subjStr, _) := splitFirstUnquotedCI? rest " hasn't been exerted this turn" then
        if let some subj := parseRuleSubject? subjStr then
          return some #[.ruleModifying cond? (.combat (.mayExertAsItAttacks subj true))]
  if let some rest := b1Sl.dropPrefixLow? "you may exert " then
    if let some subjStr := dropSuffixCI? rest " as it attacks" then
      if let some subj := parseRuleSubject? subjStr then
        return some #[.ruleModifying cond? (.combat (.mayExertAsItAttacks subj false))]
  if (normSl.startsWithLow "as " && low.contains " enters, you may have it become a copy of ") ||
      (normSl.startsWithLow "you may have this " && low.contains " enter as a copy of ") then
    let afterCopy0? :=
      (normSl.splitFirstLow? " become a copy of ").map Prod.snd
      |>.orElse fun _ => (normSl.splitFirstLow? " enter as a copy of ").map Prod.snd
    if let some afterCopy0 := afterCopy0? then
      let copyCtrs := (lower afterCopy0).contains "same number and kinds of counters"
      let afterCopy := (splitTopLevelSentences afterCopy0).getD 0 afterCopy0 |>.trimAscii.copy
      let (refAndDur, excStr?) :=
        match splitFirstUnquotedCI? afterCopy ", except " with
        | some (a, b) => (a, some b)
        | none => (afterCopy, none)
      let (filterStr, dur?) :=
        if let some b := dropSuffixCI? refAndDur " until end of turn" then (b, some DurationExpr.untilEndOfTurn)
        else (refAndDur, none)
      let fClean := ((dropPrefixCI? filterStr "any ").orElse fun _ =>
        (dropPrefixCI? filterStr "a ").orElse fun _ => dropPrefixCI? filterStr "an ") |>.getD filterStr
      if let some np := parseNounPhrase fClean then
        let copyMods? :=
          match excStr? with
          | none => some #[]
          | some ex => parseCopyModifications? qp ex cardName
        if let some copyMods := copyMods? then
          return some #[.replacement none (.asEntersMayCopy np.filter (dur?.getD .indefinite) copyMods copyCtrs)]
  if let some ifRest := normSl.dropPrefixLow? "if " then
    if let some (scopeStr, afterDie) := splitFirstUnquotedCI? ifRest " would die, exile it instead" then
      if let some np := parseNounPhrase scopeStr then
        let bonusTok? : Option TokenSpec :=
          match splitFirstUnquotedCI? afterDie "create " with
          | some (_, tokRest) =>
            let ws := splitWordsRaw tokRest
            if ws.size >= 2 then
              let desc := String.intercalate " " (ws.extract 1 ws.size).toList
              (parseTokenDesc? qp { cardName } desc parseObjWithCtx).map Prod.fst
            else none
          | none => none
        return some #[.replacement none (.exileInsteadOfDying np.filter bonusTok?)]
  if let some ifRest := normSl.dropPrefixLow? "if one or more " then
    if let some afterCtrl := dropPrefixCI? ifRest "tokens would be created under your control, that many " then
      if let some replStr := dropSuffixCI? afterCtrl " are created instead" then
        if let some (tok, _, _) := parseTokenDesc? qp { cardName } replStr parseObjWithCtx then
          return some #[.replacement none (.replaceTokens .you .anyObject tok)]
    if let some (fromStr, afterCtrl) := splitFirstUnquotedCI? ifRest " tokens would be created under your control, that many " then
      if let some replStr := dropSuffixCI? afterCtrl " are created instead" then
        if let some np := parseNounPhrase fromStr then
          if let some (tok, _, _) := parseTokenDesc? qp { cardName } replStr parseObjWithCtx then
            return some #[.replacement none (.replaceTokens .you np.filter.pred tok)]
  if let some ifRest := normSl.dropPrefixLow? "if you would create " then
    if let some (fromStr, afterCreate) := splitFirstUnquotedCI? ifRest ", create " then
      if let some tokPart := dropSuffixCI? afterCreate " in addition" then
        let fClean := ((dropPrefixCI? fromStr "a ").orElse fun _ => dropPrefixCI? fromStr "an ") |>.getD fromStr
        let fPred :=
          match parsePredefinedTokenWord? ((dropSuffixCI? fClean " token").getD fClean) with
          | some .food => ObjectPred.hasSubtype (.literal .food)
          | some .treasure => ObjectPred.hasSubtype (.literal .treasure)
          | some .clue => ObjectPred.hasSubtype (.literal .clue)
          | _ => (parseNounPhrase fClean).map (·.filter.pred) |>.getD .anyObject
        let tws := splitWordsRaw tokPart
        if tws.size >= 2 then
          let cnt := (parseNatWord? tws[0]!).getD 1
          let desc := String.intercalate " " (tws.extract 1 tws.size).toList
          if let some (tok, _, _) := parseTokenDesc? qp { cardName } desc parseObjWithCtx then
            return some #[.replacement none (.extraTokenWith .you fPred tok cnt)]

  -- 3g. `"You and <scope> have hexproof"` (`Captain America`)
  if let some r := b1Sl.dropPrefixLow? "you and " then
    if let some scopeStr := dropSuffixCI? r " have hexproof" then
      if let some scope := parseStaticScope? scopeStr cardName then
        return some #[
          .ruleModifying cond? (.player (.hexproof .you none)),
          .continuous cond? scope (.grantKeywords #[Keyword.hexproof])
        ]

  -- 3h. `"<This> has all activated abilities of all <filter>."` (`Thranduil, the Elvenking`)
  if let some (subjStr, srcStr) := normSl.splitFirstLow? " has all activated abilities of " then
    if let some scope := parseStaticScope? subjStr cardName then
      let srcClean := (dropPrefixCI? srcStr "all ").getD srcStr
      if let some np := parseNounPhrase srcClean then
        return some #[.continuous none scope (.copyActivatedFrom np.filter)]

  -- 3i. General `cond?` + `<scope> <ContinuousMod>` fallback (with optional `", where x is <val>"`)
  let (bodyMain, staticBoundX?) : String × Option ValueExpr :=
    match b1Sl.splitLastLow? ", where x is " with
    | some (mainPart, valStr) =>
      match parseValueExpr valStr with
      | some v => (mainPart, some v)
      | none => (body1, none)
    | none => (body1, none)
  let bmSl := LowerSlice.of bodyMain
  for (sepLow, verbW) in #[
    (" gets ", "gets"), (" get ", "get"), (" has ", "has"), (" have ", "have"),
    (" loses ", "loses"), (" lose ", "lose"), (" is ", "is"), (" are ", "are")
  ] do
    if let some (scopeStr, modRest) := bmSl.splitFirstLow? sepLow then
      if let some scope := parseStaticScope? scopeStr cardName then
        if let some (cm0, _) := parseContinuousMod? qp { cardName, boundX? := staticBoundX? } (verbW ++ " " ++ modRest) then
          let cm := match staticBoundX? with
            | some v => substXContinuousMod v cm0
            | none => cm0
          return some #[.continuous cond? scope (normStaticCm cm)]

  -- 4. Novel fallback rules (spell cost modifiers, additional lands, player protection, compound lord buffs)
  if let some sas := parseNovelStaticFallback cond? body1 cardName then
    if !sas.isEmpty then return some sas

  return none

/-- Standalone static-ability line parser using `QuotedAbilityParsers.empty`. -/
def parseStaticAbilityLine (raw : String) (cardName : String := "") : Option (Array StaticAbility) :=
  parseStaticAbilityWith QuotedAbilityParsers.empty raw cardName

/-- Standalone compositional static-ability parser (alias of `parseStaticAbilityLine`). -/
def parseNovelStaticAbilityLine (raw : String) (cardName : String := "") : Option (Array StaticAbility) :=
  parseStaticAbilityWith QuotedAbilityParsers.empty raw cardName

end Mtg.Engine.Parser
