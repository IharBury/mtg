import Std.Data.HashMap
import Mtg.Engine.Card.StaticAbility
import Mtg.Engine.Card.Keywords
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprCondition
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.RefObjValue

/-!
# Stage-4c-i Exact Static Rule Tables & Scope/Condition Helpers (`StaticTables`)

`Std.HashMap` exact static-scope and static-rule tables (`exactStaticScopeMap`,
`exactCoreStaticMap`, `exactCondStaticMap`) plus `parseStaticScope?`,
`parseStaticOrInstrCond?`, and `peelStaticCond`, compiling in parallel with
`RefObjDest`, `TokenEmblemGrammar`, and `ContinuousModGrammar`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### Static Scope & Condition Helpers -/

private def exactStaticScopeMap : Std.HashMap String ObjectFilter :=
  Std.HashMap.ofList [
    ("equipped creature", ObjectFilter.equippedCreature),
    ("fortified land", ObjectFilter.fortifiedLand),
    ("enchanted creature", ObjectFilter.enchantedCreature),
    ("enchanted permanent", ObjectFilter.enchantedPermanent),
    ("enchanted land", ObjectFilter.enchantedPermanent),
    ("enchanted forest", ObjectFilter.enchantedPermanent),
    ("enchanted island", ObjectFilter.enchantedPermanent),
    ("enchanted swamp", ObjectFilter.enchantedPermanent),
    ("enchanted mountain", ObjectFilter.enchantedPermanent),
    ("enchanted plains", ObjectFilter.enchantedPermanent),
    ("enchanted artifact", ObjectFilter.enchantedPermanent),
    ("enchanted enchantment", ObjectFilter.enchantedPermanent),
    ("enchanted planeswalker", ObjectFilter.enchantedPermanent),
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
      { zones := .battlefield, pred := .all #[.otherThan .this, .hasSubtype (.literal .hero), .controlledBy .you] }),
    ("vehicle creatures you control",
      { zones := .battlefield, pred := .all #[.hasType .creature, .hasSubtype (.literal .vehicle), .controlledBy .you] }),
    ("each other creature you control of the chosen type",
      { zones := .battlefield, pred := .all #[.otherThan .this, .hasType .creature, .hasSubtype .chosenOnSource, .controlledBy .you] }),
    ("sources with the chosen name",
      { zones := ZoneSetSpec.allZones, pred := .named .chosenOnSource }),
    ("adjacent creatures to the left and right of this permanent",
      { zones := .battlefield, pred := .all #[.hasType .creature, .adjacentTo .this] }),
    ("adjacent creatures to the left and right of this creature",
      { zones := .battlefield, pred := .all #[.hasType .creature, .adjacentTo .this] }),
    ("creatures adjacent to this permanent",
      { zones := .battlefield, pred := .all #[.hasType .creature, .adjacentTo .this] }),
    ("hosted creatures",
      { zones := .battlefield, pred := .all #[.hasType .creature, .hostedAt .this] }),
    ("creatures hosted at this permanent",
      { zones := .battlefield, pred := .all #[.hasType .creature, .hostedAt .this] }),
    ("enchanted card",
      { zones := .yourHand, pred := .attachedTo .this })
  ]

/-- Parse the target/affected `ObjectFilter` scope of a static ability. -/
def parseStaticScope? (raw : String) (cardName : String) : Option ObjectFilter :=
  let s := cleanClause (replaceCardNameOutsideQuotes raw cardName "this permanent")
  let sl := LowerSlice.of s
  let l := sl.low
  if l == "permanent spells you control" then
    some { zones := .stack, pred := .all #[.isKind .permanentCard, .controlledBy .you] }
  else if DiscourseCtx.isSelfPhrase l || l == "this" || l == "it" then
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
          | some sa, some sb =>
            if sa.isNoncreature || sb.isNoncreature then
              some { zones := .battlefield, pred := .all #[.otherThan .this, .any #[.hasSubtype (.literal sa), .hasSubtype (.literal sb)], .controlledBy .you] }
            else
              some (StaticAbility.scopeOtherCreaturesOfSubtypesYouControl #[sa, sb])
          | _, _ => none
        | none => none
      | none => none
    match multiSub? with
    | some f => some f
    | none =>
      match (splitFirstUnquotedCI? s " and other ").orElse (fun _ => splitFirstUnquotedCI? s " or other ") with
      | some (lhsS, rhsS) =>
        match parseNounPhrase lhsS, parseNounPhrase ("other " ++ rhsS) with
        | some np1, some np2 =>
          some { zones := .battlefield, pred := .any #[np1.filter.pred, np2.filter.pred] }
        | _, _ => none
      | none =>
      let tryCompoundScope (_ : Unit) : Option ObjectFilter :=
        let sNoEach := (dropPrefixCI? s "each ").getD s
        let splitPair? : Option (String × String × String) :=
          match splitFirstUnquotedCI? sNoEach " you control" with
          | some (headPart, tailPart) =>
            match (splitFirstUnquotedCI? headPart " and ").orElse (fun _ => splitFirstUnquotedCI? headPart " or ") with
            | some (p1, p2) =>
              let tailFull := if tailPart.isEmpty then "you control" else "you control " ++ tailPart
              some (p1, p2, tailFull)
            | none => none
          | none => none
        match splitPair? with
        | some (p1, p2, tail) =>
          let np1? := (parseNounPhrase p1).orElse fun _ => parseNounPhrase ("a " ++ p1)
          let np2? := (parseNounPhrase (p2 ++ " " ++ tail)).orElse fun _ => parseNounPhrase ("a " ++ p2 ++ " " ++ tail)
          let np2Head? := (parseNounPhrase p2).orElse fun _ => parseNounPhrase ("a " ++ p2)
          match np1?, np2? with
          | some np1, some np2 =>
            let tailPreds : Array ObjectPred :=
              match np2Head? with
              | some np2Head =>
                let headAtoms := match np2Head.filter.pred with | .all ps => ps | p => #[p]
                let fullAtoms := match np2.filter.pred with | .all ps => ps | p => #[p]
                fullAtoms.filter fun a => !headAtoms.contains a
              | none => #[]
            let p2Base := np2Head?.map (·.filter.pred) |>.getD np2.filter.pred
            if !tailPreds.isEmpty then
              some { zones := np2.filter.zones, pred := ObjectPred.andAll (#[.any #[np1.filter.pred, p2Base]] ++ tailPreds) }
            else none
          | _, _ => none
        | none => none
      let preferCompound := l.contains "non-" && (l.contains " and " || l.contains " or ") && l.contains " you control"
      match (if preferCompound then tryCompoundScope () else none) with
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
      | none => tryCompoundScope ()

/-- Parse a static-ability or activated-restriction condition by trying unified
`ExprGrammar.parseStaticCondition?` first and falling back to discourse-aware
`RefObjGrammar.parseInstrCondition?`. -/
def parseStaticOrInstrCond? (raw cardName : String) : Option Condition :=
  (parseStaticCondition? raw cardName).orElse fun _ => parseInstrCondition? raw cardName

/-- Peel a leading (`"During your turn, ..."`, `"As long as <cond>, ..."`) or trailing
(`"... as long as <cond>"`, `"... if <cond>"`) condition from a static ability clause. -/
def peelStaticCond (raw cardName : String) : Option Condition × String :=
  let sl := LowerSlice.ofClean raw
  if let some r := sl.dropPrefixLow? "during your turn, " then
    if let some r2 := (dropPrefixCI? r "as long as ").orElse (fun _ => dropPrefixCI? r "if ") then
      match splitFirstUnquotedCI? r2 ", " with
      | some (cStr, rest) =>
        match parseStaticOrInstrCond? cStr cardName with
        | some c => (some (.all #[.isYourTurn, c]), rest)
        | none => (some .isYourTurn, r)
      | none => (some .isYourTurn, r)
    else
      (some .isYourTurn, r)
  else if let some r := sl.dropPrefixLow? "during turns other than yours, " then
    (some (.not .isYourTurn), r)
  else if let some r := sl.dropPrefixLow? "during your end step, " then
    (some (.all #[.isYourTurn, .duringStep .end]), r)
  else if let some r := (sl.dropPrefixLow? "during each opponent's end step, ").orElse
      (fun _ => sl.dropPrefixLow? "during an opponent's end step, ") then
    (some (.all #[.not .isYourTurn, .duringStep .end]), r)
  else if let some r := sl.dropPrefixLow? "as long as " then
    match splitFirstUnquotedCI? r ", " with
    | some (cStr, rest) =>
      match parseStaticOrInstrCond? cStr cardName with
      | some c => (some c, rest)
      | none => (none, sl.orig)
    | none => (none, sl.orig)
  else if let some (body, cStr0) := sl.splitLastLow? " as long as " then
    let bLow := lower body
    let cStr :=
      if bLow.startsWith "equipped creature" || bLow.startsWith "fortified land" ||
          bLow.startsWith "enchanted creature" || bLow.startsWith "enchanted permanent" then
        let hostPfx :=
          if bLow.startsWith "equipped creature" then "equipped creature"
          else if bLow.startsWith "fortified land" then "fortified land"
          else if bLow.startsWith "enchanted creature" then "enchanted creature"
          else "enchanted permanent"
        if let some r := dropPrefixCI? cStr0 "its " then s!"{hostPfx}'s {r}"
        else if let some r := dropPrefixCI? cStr0 "it's " then s!"{hostPfx} is {r}"
        else if let some r := dropPrefixCI? cStr0 "it " then s!"{hostPfx} {r}"
        else cStr0
      else cStr0
    match parseStaticOrInstrCond? cStr cardName with
    | some c => (some c, body)
    | none => (none, sl.orig)
  else if let some (body, cStr) := sl.splitLastLow? " if " then
    if !(lower body).startsWith "if " && lower cStr != "able" then
      match parseStaticOrInstrCond? cStr cardName with
      | some c => (some c, body)
      | none => (none, sl.orig)
    else (none, sl.orig)
  else if let some body := sl.dropSuffixLow? " during your turn" then
    (some .isYourTurn, body)
  else (none, sl.orig)

/-! ### `Std.HashMap` Exact Static Rule Tables -/

def exactCoreStaticMap : Std.HashMap String (Array StaticAbility) :=
  Std.HashMap.ofList [
    ("the first creature spell you cast each turn can be cast as though it had flash",
      #[StaticAbility.firstCreatureHasFlash]),
    ("this spell can't be countered",
      #[StaticAbility.spellCantBeCountered]),
    ("spells can't be countered",
      #[.ruleModifying none (.play (.spellCantBeCountered (some .anyObject) false))]),
    ("you may look at the top card of your library any time",
      #[StaticAbility.mayLookAtTopAnytime]),
    ("play with the top card of your library revealed",
      #[.ruleModifying none (.play (.lookAtTopOfLibrary .you true))]),
    ("you may play lands and cast creature spells from the top of your library",
      #[StaticAbility.mayPlayLandsFromTop, StaticAbility.mayCastCreaturesFromTop]),
    ("you may cast creature spells from the top of your library",
      #[StaticAbility.mayCastCreaturesFromTop]),
    ("you may cast creature spells of the chosen type from the top of your library",
      #[.ruleModifying none (.play (.mayPlayFrom .you .library (.all #[.hasType .creature, .hasSubtype .chosenOnSource]) false))]),
    ("during each of your turns, you may play a land and cast a permanent spell of each permanent type from your graveyard",
      #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard .anyObject true (perPermanentTypeEachTurn := true)))]),
    ("during each of your turns, you may play a land and cast a spell from among cards in graveyards that were put there from libraries this turn",
      #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.history .putIntoGraveyardFromLibraryThisTurn)
        (landsAllowed := true) (zoneOwner? := some .any) (duringYourTurnOnly := true)
        (onceLandAndOnceSpellEachTurn := true)))]),
    ("damage can't be prevented",
      #[.ruleModifying none (.game .damageCantBePrevented)]),
    ("combat damage can't be prevented",
      #[.ruleModifying none (.game (.damageCantBePrevented true))]),
    ("all damage is dealt as though its source had wither",
      #[.ruleModifying none (.game .allDamageDealtAsWither)]),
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
    ("you may cast this card from your graveyard using its warp ability",
      #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false (thisCardOnly := true) (asWarp := true)))]),
    ("you may cast this permanent from your graveyard using its warp ability",
      #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false (thisCardOnly := true) (asWarp := true)))]),
    ("you may cast this card from your graveyard using its blitz ability",
      #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false (thisCardOnly := true) (asBlitz := true)))]),
    ("you may cast this permanent from your graveyard using its blitz ability",
      #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false (thisCardOnly := true) (asBlitz := true)))]),
    ("you may cast this card from your graveyard using its bestow ability",
      #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false (thisCardOnly := true) (asBestow := true)))]),
    ("you may cast this permanent from your graveyard using its bestow ability",
      #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false (thisCardOnly := true) (asBestow := true)))]),
    ("you may reveal this card from your opening hand. if you do, at the beginning of your first upkeep, look at the top four cards of your library. you may put one of those cards back on top of your library. exile the rest",
      #[.ruleModifying none (.play (.mayRevealOpeningHandUpkeepLook 4 1))]),
    ("you can't gain life",
      #[.ruleModifying none (.player (.cantGainLife .you))]),
    ("your opponents can't gain life",
      #[StaticAbility.opponentsCantGainLife]),
    ("players can't gain life",
      #[.ruleModifying none (.player (.cantGainLife .any))]),
    ("enchanted player can't gain life",
      #[.ruleModifying none (.player (.cantGainLife (.ofExpr .enchantedPlayer)))]),
    ("you can't lose life",
      #[.ruleModifying none (.player (.cantLoseLife .you))]),
    ("your opponents can't lose life",
      #[.ruleModifying none (.player (.cantLoseLife .opponent))]),
    ("players can't lose life",
      #[.ruleModifying none (.player (.cantLoseLife .any))]),
    ("your life total can't change",
      #[.ruleModifying none (.player (.lifeTotalCantChange .you))]),
    ("players' life totals can't change",
      #[.ruleModifying none (.player (.lifeTotalCantChange .any))]),
    ("players can't draw cards",
      #[.ruleModifying none (.player (.cantDrawCards .any))]),
    ("your opponents can't draw cards",
      #[.ruleModifying none (.player (.cantDrawCards .opponent))]),
    ("players can't draw cards or gain life",
      #[.ruleModifying none (.player (.cantDrawCards .any)),
        .ruleModifying none (.player (.cantGainLife .any))]),
    ("as long as equipped creature's toughness is greater than its power, it assigns combat damage equal to its toughness rather than its power",
      #[.ruleModifying none (.combat (.assignCombatDamageByToughness ObjectFilter.equippedCreature true))]),
    ("you don't lose the game for having 0 or less life",
      #[.ruleModifying none (.player (.dontLoseForZeroLife .you))]),
    ("you gain life rather than lose life from radiation",
      #[.ruleModifying none (.player (.gainLifeFromRadiation .you))]),
    ("players can't activate planeswalkers' loyalty abilities",
      #[.ruleModifying none (.player (.forbidAbilityActivation .any .loyalty))]),
    ("players can't activate loyalty abilities",
      #[.ruleModifying none (.player (.forbidAbilityActivation .any .loyalty))]),
    ("this creature can't attack alone",
      #[.ruleModifying none (.combat (.cantAttackAlone .self))]),
    ("this permanent can't attack alone",
      #[.ruleModifying none (.combat (.cantAttackAlone .self))]),
    ("this creature can't block alone",
      #[.ruleModifying none (.combat (.cantBlockAlone .self))]),
    ("this permanent can't block alone",
      #[.ruleModifying none (.combat (.cantBlockAlone .self))]),
    ("this creature can't attack or block alone",
      #[.ruleModifying none (.all #[.combat (.cantAttackAlone .self), .combat (.cantBlockAlone .self)])]),
    ("this permanent can't attack or block alone",
      #[.ruleModifying none (.all #[.combat (.cantAttackAlone .self), .combat (.cantBlockAlone .self)])]),
    ("all creatures able to block this creature do so",
      #[.ruleModifying none (.combat (.mustBeBlockedByAll .self))]),
    ("all creatures able to block this permanent do so",
      #[.ruleModifying none (.combat (.mustBeBlockedByAll .self))]),
    ("as you cascade, you may put a land card from among the exiled cards onto the battlefield tapped",
      #[.ruleModifying none (.play (.cascadeMayPutLandTapped .you))]),
    ("permanents can't phase in",
      #[.ruleModifying none (.game (.cantPhaseIn { zones := .battlefield, pred := .anyObject }))]),
    ("you can't lose the game",
      #[.ruleModifying none (.player (.cantLoseGame .you))]),
    ("you can't win the game and your opponents can't lose the game",
      #[.ruleModifying none (.all #[.player (.cantWinGame .you), .player (.cantLoseGame .opponent)])]),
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
      #[StaticAbility.exileOpponentsDyingCreatures]),
    ("the first time you flip one or more coins each turn, those coins come up heads and you win those flips",
      #[.ruleModifying none (.game (.firstCoinFlipsComeUpHeads .you))]),
    ("you can't spend mana to cast this spell",
      #[.ruleModifying none (.play .cantSpendManaToCast)]),
    ("any time you could mulligan and this card is in your hand, you may exile all the cards from your hand, then draw that many cards",
      #[.ruleModifying none (.play (.mulliganAction .exileHandAndDraw))]),
    ("any time you could mulligan and this permanent is in your hand, you may exile all the cards from your hand, then draw that many cards",
      #[.ruleModifying none (.play (.mulliganAction .exileHandAndDraw))]),
    ("any time you could mulligan and this permanent is in your hand, you may reveal this permanent. if you do, look at the top two cards of your library",
      #[.ruleModifying none (.play (.mulliganAction (.revealAndLookTop 2)))]),
    ("any time you could mulligan and this card is in your hand, you may reveal this card and look at the top two cards of your library",
      #[.ruleModifying none (.play (.mulliganAction (.revealAndLookTop 2)))]),
    ("your opponents play with their hands revealed",
      #[.ruleModifying none (.player (.playWithHandRevealed .opponent))]),
    ("an opponent plays with their hand revealed",
      #[.ruleModifying none (.player (.playWithHandRevealed .opponent))]),
    ("each player who has cast a nonartifact spell this turn can't cast additional nonartifact spells",
      #[.ruleModifying none (.player (.maxSpellsPerTurn .any 1 (.not (.hasType .artifact))))]),
    ("each opponent can't cast noncreature spells with mana value greater than the number of lands that player controls",
      #[.ruleModifying none (.player (.cantCastSpells .opponent (.all #[.not (.hasType .creature), .stat .manaValue .gt (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .land, .controlledBy .thatPlayer])))])))]),
    ("your opponents can't cast noncreature permanents with mana value greater than the number of lands that player controls",
      #[.ruleModifying none (.player (.cantCastSpells .opponent (.all #[.not (.hasType .creature), .stat .manaValue .gt (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .land, .controlledBy .thatPlayer])))])))]),
    ("creatures entering don't cause abilities to trigger",
      #[.ruleModifying none (.trigger (.suppressEnteringTriggers { zones := .battlefield, pred := .hasType .creature }))]),
    ("creatures entering the battlefield don't cause abilities to trigger",
      #[.ruleModifying none (.trigger (.suppressEnteringTriggers { zones := .battlefield, pred := .hasType .creature }))]),
    ("artifacts and creatures entering don't cause abilities to trigger",
      #[.ruleModifying none (.trigger (.suppressEnteringTriggers { zones := .battlefield, pred := .any #[.hasType .artifact, .hasType .creature] }))]),
    ("artifacts and creatures entering the battlefield don't cause abilities to trigger",
      #[.ruleModifying none (.trigger (.suppressEnteringTriggers { zones := .battlefield, pred := .any #[.hasType .artifact, .hasType .creature] }))]),
    ("permanents entering don't cause abilities of permanents your opponents control to trigger",
      #[.ruleModifying none (.trigger (.suppressEnteringTriggers { zones := .battlefield, pred := .anyObject } (some { zones := .battlefield, pred := .controlledBy .opponent })))]),
    ("permanents entering the battlefield don't cause abilities of permanents your opponents control to trigger",
      #[.ruleModifying none (.trigger (.suppressEnteringTriggers { zones := .battlefield, pred := .anyObject } (some { zones := .battlefield, pred := .controlledBy .opponent })))]),
    ("permanents entering the battlefield don't cause abilities of permanents an opponent controls to trigger",
      #[.ruleModifying none (.trigger (.suppressEnteringTriggers { zones := .battlefield, pred := .anyObject } (some { zones := .battlefield, pred := .controlledBy .opponent })))]),
    ("if you control a creature, damage that would reduce your life total to less than 1 reduces it to 1 instead",
      #[.ruleModifying (some (.exists (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])))) (.player (.damageReducesLifeToAtLeastOne .you))]),
    ("this permanent has all card names",
      #[.characteristicDefining .allCardNames]),
    ("this creature has all card names",
      #[.characteristicDefining .allCardNames]),
    ("this card has every card name",
      #[.characteristicDefining .allCardNames]),
    ("this permanent has every card name",
      #[.characteristicDefining .allCardNames]),
    ("this land is every nonbasic land type",
      #[.characteristicDefining .allNonbasicLandTypes]),
    ("this permanent is every nonbasic land type",
      #[.characteristicDefining .allNonbasicLandTypes]),
    ("this card is all colors",
      #[.characteristicDefining (.setColors (ColorSet.ofList Color.all))]),
    ("this spell is all colors",
      #[.characteristicDefining (.setColors (ColorSet.ofList Color.all))]),
    ("this permanent is all colors",
      #[.characteristicDefining (.setColors (ColorSet.ofList Color.all))]),
    ("this creature is all colors",
      #[.characteristicDefining (.setColors (ColorSet.ofList Color.all))]),
    ("as you search your library for one or more cards, you may choose this permanent as one of those cards",
      #[.ruleModifying none (.playtest .mayFindWhileSearching)]),
    ("as you search your library for one or more cards, you may choose this card as one of them",
      #[.ruleModifying none (.playtest .mayFindWhileSearching)]),
    ("all creatures are tokens",
      #[.ruleModifying none (.playtest .allCreaturesAreTokens)]),
    ("you may draw cards from anywhere in your library",
      #[.ruleModifying none (.playtest (.drawFromAnywhereInLibrary .you))]),
    ("the player who wins this game also wins the match",
      #[.ruleModifying none (.playtest .winnerWinsMatch)]),
    ("instead of taking turns as normal, players take their phases sequentially",
      #[.ruleModifying none (.playtest .sequentialPhases)]),
    ("you may ignore the words \"activate only as a sorcery\" while activating abilities",
      #[.ruleModifying none (.player (.ignoreSorceryActivationTiming .you))]),
    ("you may activate abilities as though they didn't have \"activate only as a sorcery\"",
      #[.ruleModifying none (.player (.ignoreSorceryActivationTiming .you))]),
    ("this permanent can't be chosen",
      #[.ruleModifying none (.playtest (.cantBeChosen .self))]),
    ("this creature can't be chosen",
      #[.ruleModifying none (.playtest (.cantBeChosen .self))]),
    ("this card's name can't be chosen",
      #[.ruleModifying none (.playtest .nameCantBeChosen)]),
    ("the name this permanent can't be chosen",
      #[.ruleModifying none (.playtest .nameCantBeChosen)]),
    ("the name this creature can't be chosen",
      #[.ruleModifying none (.playtest .nameCantBeChosen)]),
    ("you may cast spells from your graveyard. only mana produced by abilities that caused you to lose life may be spent to cast spells this way",
      #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard .anyObject false (onlyLifeLossMana := true)))]),
    ("you may cast spells from your graveyard. spend only mana produced by abilities that require you to lose life to cast spells this way",
      #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard .anyObject false (onlyLifeLossMana := true)))]),
    ("you may cast creature cards from your hand as though they were the card colossal dreadmaw",
      #[.ruleModifying none (.playtest (.castAsNamedCard .you (.hasType .creature) .hand .colossalDreadmaw))]),
    ("you make all choices for spuzzems you control",
      #[.ruleModifying none (.playtest (.makeAllChoicesFor { zones := .battlefield, pred := .all #[.hasSubtype (.literal .spuzzem), .controlledBy .you] }))]),
    ("other noncreature artifacts are mono and continuous",
      #[.ruleModifying none (.playtest (.monoAndContinuousArtifacts { zones := .battlefield, pred := .all #[.otherThan .this, .not (.hasType .creature), .hasType .artifact] }))]),
    ("other noncreature artifacts are mono artifacts and continuous artifacts",
      #[.ruleModifying none (.playtest (.monoAndContinuousArtifacts { zones := .battlefield, pred := .all #[.otherThan .this, .not (.hasType .creature), .hasType .artifact] }))]),
    ("once on each of your odd-numbered production phases, you may spend two additional sheep when constructing a building. if you do, you may activate the lesser production ability of any building of prestige 5 or lower you control. exceptions: apiary, cobbler, wainwright",
      #[.ruleModifying none (.playtest .eurogameProductionRule)]),
    ("once on each of your odd-numbered (beige) production phases, you may spend two additional sheep when constructing a building. if you do, you may activate the lesser production ability of any building of prestige 5 or lower you control. exceptions: apiary, cobbler (but not shoemaker), wainwright",
      #[.ruleModifying none (.playtest .eurogameProductionRule)]),
    ("during each player's production step, each land produces a resource token",
      #[.ruleModifying none (.playtest .eurogameProductionRule)])
  ]

def exactCondStaticMap : Std.HashMap String (Option Condition → Array StaticAbility) :=
  Std.HashMap.ofList [
    ("this permanent enters tapped",
      fun c => #[.replacement c (.entersTapped .self)]),
    ("this creature enters tapped",
      fun c => #[.replacement c (.entersTapped .self)]),
    ("this land enters tapped",
      fun c => #[.replacement c (.entersTapped .self)]),
    ("this creature can't attack alone",
      fun c => #[.ruleModifying c (.combat (.cantAttackAlone .self))]),
    ("this permanent can't attack alone",
      fun c => #[.ruleModifying c (.combat (.cantAttackAlone .self))]),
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
    ("you may play lands and cast spells from the top of your library",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .library .anyObject true))]),
    ("you may play historic lands and cast historic spells from the top of your library",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .library ObjectPred.historic true))]),
    ("you may play snow lands and cast snow spells from the top of your library",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .library (.hasSupertype .snow) true))]),
    ("you may play historic cards from the top of your library",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .library ObjectPred.historic true))]),
    ("you may play cards from the top of your library",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .library .anyObject true))]),
    ("you may play the top card of your library",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .library .anyObject true))]),
    ("you may play cards from your graveyard",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .graveyard .anyObject true))]),
    ("you may activate equip abilities any time you could cast an instant",
      fun c => #[.ruleModifying c (.play (.activateEquipAsInstant .you))]),
    ("you may cast this card from your graveyard",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false))]),
    ("you may cast this permanent from your graveyard",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false))]),
    ("you may cast this card from your graveyard or from exile",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false (secondZone? := some .exile)))]),
    ("you may cast this permanent from your graveyard or from exile",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false (secondZone? := some .exile)))]),
    ("you may play cards exiled with this permanent",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .exile .anyObject true true))]),
    ("you may play cards exiled with this enchantment",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .exile .anyObject true true))]),
    ("you may play cards exiled with this artifact",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .exile .anyObject true true))]),
    ("you may play cards exiled with this creature",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .exile .anyObject true true))]),
    ("you may look at the top card of your library any time and you may play lands and cast spells from the top of your library",
      fun c => #[.ruleModifying c (.all #[
        .play (.lookAtTopOfLibrary .you false),
        .play (.mayPlayFrom .you .library .anyObject true)
      ])]),
    ("you may look at the top card of your library any time, and you may play lands and cast creature and enchantment spells from the top of your library",
      fun c => #[
        .ruleModifying c (.play (.lookAtTopOfLibrary .you false)),
        .ruleModifying c (.play (.mayPlayFrom .you .library (.any #[.hasType .land, .hasType .creature, .hasType .enchantment]) true))
      ]),
    ("you may look at the top card of your library any time, and you may play lands and cast creature or enchantment spells from the top of your library",
      fun c => #[
        .ruleModifying c (.play (.lookAtTopOfLibrary .you false)),
        .ruleModifying c (.play (.mayPlayFrom .you .library (.any #[.hasType .land, .hasType .creature, .hasType .enchantment]) true))
      ]),
    ("you may play lands and cast creature and enchantment spells from the top of your library",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .library (.any #[.hasType .land, .hasType .creature, .hasType .enchantment]) true))]),
    ("you may play lands and cast creature or enchantment spells from the top of your library",
      fun c => #[.ruleModifying c (.play (.mayPlayFrom .you .library (.any #[.hasType .land, .hasType .creature, .hasType .enchantment]) true))]),
    ("each creature you control with toughness greater than its power assigns combat damage equal to its toughness rather than its power",
      fun c => #[.ruleModifying c (.combat (.assignCombatDamageByToughness StaticAbility.scopeCreaturesYouControl true))]),
    ("each creature you control with toughness greater than its power stations permanents using its toughness rather than its power",
      fun c => #[.ruleModifying c (.game (.stationByToughness StaticAbility.scopeCreaturesYouControl true))]),
    ("you control enchanted permanent",
      fun c => #[.continuous c ObjectFilter.enchantedPermanent (.gainControl .you)]),
    ("enchanted permanent is controlled by you",
      fun c => #[.continuous c ObjectFilter.enchantedPermanent (.gainControl .you)]),
    ("you control enchanted creature",
      fun c => #[.continuous c ObjectFilter.enchantedCreature (.gainControl .you)]),
    ("enchanted creature is controlled by you",
      fun c => #[.continuous c ObjectFilter.enchantedCreature (.gainControl .you)]),
    ("the monarch controls enchanted creature",
      fun c => #[.continuous c ObjectFilter.enchantedCreature (.gainControl .monarch)]),
    ("enchanted creature is controlled by the monarch",
      fun c => #[.continuous c ObjectFilter.enchantedCreature (.gainControl .monarch)]),
    ("enchanted creature attacks each combat if able and can't attack you",
      fun c => #[.ruleModifying c (.all #[
        .combat (.attacksEachCombatIfAble (.matching ObjectFilter.enchantedCreature)),
        .combat (.cantAttackPlayer ObjectFilter.enchantedCreature.pred .you none true)
      ])]),
    ("if you would draw one or more cards, you draw that many cards plus one instead",
      fun c => #[.replacement c (.extraDraw .you 1 false false 1)]),
    ("if you would draw one or more cards, you draw that many cards plus 1 instead",
      fun c => #[.replacement c (.extraDraw .you 1 false false 1)]),
    ("equipped creature with toughness greater than its power assigns combat damage equal to its toughness rather than its power",
      fun c => #[.ruleModifying c (.combat (.assignCombatDamageByToughness ObjectFilter.equippedCreature true))]),
    ("creatures you control assign combat damage equal to toughness if greater",
      fun c => #[.ruleModifying c (.combat (.assignCombatDamageByToughness StaticAbility.scopeCreaturesYouControl true))]),
    ("you have no maximum hand size",
      fun c => #[.ruleModifying c (.player (.maxHandSize .you none))]),
    ("you have hexproof",
      fun c => #[.ruleModifying c (.player (.hexproof .you none))]),
    ("your opponents can't cast spells",
      fun c? => #[.ruleModifying c? (.player (.cantCastSpells .opponent .anyObject))]),
    ("your opponents can't cast spells during your turn",
      fun c? =>
        let fullCond : Condition :=
          match c? with
          | none => .isYourTurn
          | some c => .all #[c, .isYourTurn]
        #[.ruleModifying (some fullCond) (.player (.cantCastSpells .opponent .anyObject))]),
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
    ("you may activate exhaust abilities as though they haven't been activated",
      fun c => #[.ruleModifying c (.player (.mayActivateExhaustAsUnused .you))]),
    ("each power-up ability of permanents you control can be activated an additional time",
      fun _ => #[StaticAbility.extraPowerUpActivation]),
    ("you may cast spells as though they had flash",
      fun c => #[.ruleModifying c (.play (.castAsThoughFlash .you .anyObject false none))]),
    ("this spell can't be countered",
      fun c => #[.ruleModifying c (.play (.spellCantBeCountered none false))]),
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
      fun c => #[.replacement c (.preventDamage .self none)]),
    ("prevent all damage that would be dealt to this permanent",
      fun c => #[.replacement c (.preventDamage .self none)]),
    ("prevent all damage that would be dealt to this creature",
      fun c => #[.replacement c (.preventDamage .self none)]),
    ("if this creature would deal combat damage to a player, prevent that damage. this creature's controller and that player each draw half that many cards, rounded down",
      fun c => #[.replacement c (.preventCombatDamageToPlayerDrawHalf .self)]),
    ("if this permanent would deal combat damage to a player, prevent that damage. this permanent's controller and that player each draw half that many cards, rounded down",
      fun c => #[.replacement c (.preventCombatDamageToPlayerDrawHalf .self)]),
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
      ])]),
    ("equipped creature has first strike and gets +x/+0, where x is the number of instant and sorcery cards in your graveyard",
      fun c => #[.continuous c ObjectFilter.equippedCreature (.all #[
        .grantKeywords #[Keyword.firstStrike],
        .modifyPT (.aggregate .count .one (.inZones .yourGraveyard (.any #[.hasType .instant, .hasType .sorcery]))) (.const 0)
      ])]),
    ("damage that would reduce your life total to less than 1 reduces it to 1 instead",
      fun c => #[.ruleModifying c (.player (.damageReducesLifeToAtLeastOne .you))]),
    ("if you would flip a coin, you may instead roll a d20. 1-10 is tails and 11-20 is heads",
      fun c => #[.replacement c (.replaceCoinFlipWithD20 .you)]),
    ("if you would flip a coin, you may roll a d20 instead",
      fun c => #[.replacement c (.replaceCoinFlipWithD20 .you)]),
    ("if you would roll a d20, you may instead flip a coin. tails is 1 and heads is 20",
      fun c => #[.replacement c (.replaceD20WithCoinFlip .you)]),
    ("if you would roll a d20, you may flip a coin instead",
      fun c => #[.replacement c (.replaceD20WithCoinFlip .you)]),
    ("all creatures able to block enchanted creature do so",
      fun c => #[.ruleModifying c (.combat (.mustBeBlockedByAll (.matching StaticAbility.scopeEnchantedCreature)))]),
    ("all creatures able to block equipped creature do so",
      fun c => #[.ruleModifying c (.combat (.mustBeBlockedByAll (.matching StaticAbility.scopeEquippedCreature)))]),
    ("creatures can't attack a player unless that player cast a spell or put a nontoken permanent onto the battlefield during their last turn",
      fun c => #[.ruleModifying c (.combat (.cantAttackPlayer (.hasType .creature) { relation := .anyPlayer, pred := .not .castOrPutNontokenDuringLastTurn } none true))])
  ]

/-- Map every `PredefinedToken` (CR 111.10a–x plus `questingRole`) to the
`ObjectPred` matching tokens of that kind in token-creation replacement rules. -/
def predefinedTokenObjectPred : PredefinedToken → ObjectPred
  | .treasure => .hasSubtype (.literal .treasure)
  | .food => .hasSubtype (.literal .food)
  | .gold => .hasSubtype (.literal .gold)
  | .walker => .all #[.named (.literal "Walker"), .hasSubtype (.literal .zombie)]
  | .shard => .hasSubtype (.literal .shard)
  | .clue => .hasSubtype (.literal .clue)
  | .blood => .hasSubtype (.literal .blood)
  | .powerstone => .hasSubtype (.literal .powerstone)
  | .incubator => .hasSubtype (.literal .incubator)
  | .cursedRole => .all #[.named (.literal "Cursed"), .hasSubtype (.literal .role)]
  | .monsterRole => .all #[.named (.literal "Monster"), .hasSubtype (.literal .role)]
  | .royalRole => .all #[.named (.literal "Royal"), .hasSubtype (.literal .role)]
  | .sorcererRole => .all #[.named (.literal "Sorcerer"), .hasSubtype (.literal .role)]
  | .virtuousRole => .all #[.named (.literal "Virtuous"), .hasSubtype (.literal .role)]
  | .wickedRole => .all #[.named (.literal "Wicked"), .hasSubtype (.literal .role)]
  | .youngHeroRole => .all #[.named (.literal "Young Hero"), .hasSubtype (.literal .role)]
  | .questingRole => .all #[.named (.literal "Questing"), .hasSubtype (.literal .role)]
  | .map => .hasSubtype (.literal .map)
  | .junk => .hasSubtype (.literal .junk)
  | .lander => .hasSubtype (.literal .lander)
  | .mutagen => .hasSubtype (.literal .mutagen)
  | .vibranium => .hasSubtype (.literal .vibranium)
  | .heartwood => .hasSubtype (.literal .heartwood)

/-- Parse a token-kind filter phrase in a token-creation replacement rule
(e.g. `"Food"`, `"Walker"`, `"Cursed Role"`, `"artifact"`, `"a Treasure token"`)
into an `ObjectPred`, returning `none` when unrecognized. -/
def parseTokenReplFromPred? (raw : String) (tryBareSubtype : Bool := false) :
    Option ObjectPred :=
  let s0 := ((dropPrefixCI? raw "an ").orElse fun _ => dropPrefixCI? raw "a ") |>.getD raw
  let head := ((dropSuffixCI? s0 " tokens").orElse fun _ => dropSuffixCI? s0 " token") |>.getD s0
  match PredefinedToken.ofOracle? (cleanClause head) with
  | some pt => some (predefinedTokenObjectPred pt)
  | none =>
    if tryBareSubtype then
      if let some sub := CardSubtype.ofOracle? head then
        some (.hasSubtype (.literal sub))
      else ((parseNounPhrase head).orElse fun _ => parseNounPhrase ("a " ++ head)).map (·.filter.pred)
    else
      ((parseNounPhrase head).orElse fun _ => parseNounPhrase ("a " ++ head)).map (·.filter.pred)

end Mtg.Engine.Parser
