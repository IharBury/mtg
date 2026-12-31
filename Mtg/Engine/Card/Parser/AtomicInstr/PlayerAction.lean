import Std.Data.HashMap
import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.KeywordGrammar
import Mtg.Engine.Card.Parser.ManaGrammar
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.TokenEmblemGrammar
import Mtg.Engine.Card.Parser.RefObjCore
import Mtg.Engine.Card.Parser.RefObjDest
import Mtg.Engine.Card.Parser.RefObjValue

/-!
# Stage-4b Atomic Instruction Grammar — Player, Stack & Turn (`AtomicInstr/PlayerAction`)

Standalone idioms (`standaloneIdiomMap`, `parseStandaloneIdiom?`), lead-verb
handlers (`parsePlayerStackTurnLead?`: `"reselect"`, `"add"`, `"draw"`, `"scry"`,
`"surveil"`, `"discover"`, `"proliferate"`, `"amass"`, `"empower"`, `"look"`,
`"counter"`, `"copy"`, `"choose"`, `"take"`), and subject-verb player action
clauses (`parseSubjectPlayerAction?`). Compiles in parallel with
`AtomicInstr/DamageLife`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

private def standaloneIdiomMap : Std.HashMap String (Instruction × Bool) :=
  Std.HashMap.ofList [
    ("recruit", (Instruction.recruit .you, true)),
    ("you recruit", (Instruction.recruit .you, true)),
    ("investigate", (.create (.tokens .you (.const 1) (.predefined .clue #[]) { isInvestigate := true }), true)),
    ("investigate an additional time", (.create (.tokens .you (.const 1) (.predefined .clue #[]) { isInvestigate := true }), true)),
    ("investigate twice", (.create (.tokens .you (.const 2) (.predefined .clue #[]) { isInvestigate := true }), true)),
    ("secretly choose an opponent", (.player .secretChooseOpponent, true)),
    ("manifest dread", (.player (.manifestDread .you (.const 1)), true)),
    ("you manifest dread", (.player (.manifestDread .you (.const 1)), true)),
    ("proliferate", (.player (.proliferate .you), false)),
    ("proliferate twice", (.player (.proliferate .you (.const 2)), false)),
    ("time travel", (.player (.timeTravel .you (.const 1)), false)),
    ("you time travel", (.player (.timeTravel .you (.const 1)), false)),
    ("time travel twice", (.player (.timeTravel .you (.const 2)), false)),
    ("you time travel twice", (.player (.timeTravel .you (.const 2)), false)),
    ("learn", (.player (.learn .you (.const 1)), false)),
    ("you learn", (.player (.learn .you (.const 1)), false)),
    ("learn twice", (.player (.learn .you (.const 2)), false)),
    ("you learn twice", (.player (.learn .you (.const 2)), false)),
    ("populate", (.create (.populate .you), true)),
    ("you populate", (.create (.populate .you), true)),
    ("the ring tempts you", (.player (.temptWithRing .you), false)),
    ("you become the monarch", (.player (.becomeMonarch .you), false)),
    ("you win the game", (.player (.setStatus .you .winGame), false)),
    ("you lose the game", (.player (.setStatus .you .loseGame), false)),
    ("you get the city's blessing", (.player (.setPlayerDesignation .you .citysBlessing), false)),
    ("you get the city's blessing for the rest of the game", (.player (.setPlayerDesignation .you .citysBlessing), false)),
    ("you get enduring story", (.player (.setPlayerDesignation .you .enduringStory), false)),
    ("you get enduring story for the rest of the game", (.player (.setPlayerDesignation .you .enduringStory), false)),
    ("shuffle", (.player (.shuffle .you), false)),
    ("shuffle your library", (.player (.shuffle .you), false)),
    ("choose a creature type", (.player (.choose .you .creatureType), true)),
    ("choose a player", (.player (.choose .you .player), true)),
    ("choose land or nonland", (.player (.choose .you .landOrNonland), true)),
    ("choose two players", (.player (.choose .you .twoPlayers), true)),
    ("choose a planeswalker type", (.player (.choose .you .planeswalkerType), true)),
    ("choose left or right", (.player (.choose .you .leftOrRight), true)),
    ("each player chooses a creature type", (.player .eachPlayerChoosesCreatureType, true)),
    ("choose a card type", (.player (.choose .you (.cardType #[])), true)),
    ("choose a color", (.player (.choose .you .color), true)),
    ("choose a card name", (.player (.choose .you .cardName), true)),
    ("choose a land card name", (.player (.choose .you .landCardName), true)),
    ("choose an opponent", (.player (.choose .you .opponent), true)),
    ("choose an opponent at random", (.player (.choose .you .opponentAtRandom), true)),
    ("choose a player at random", (.player (.choose .you .playerAtRandom), true)),
    ("choose a creature card name", (.player (.choose .you (.creatureCardName true)), true)),
    ("choose odd or even", (.player (.choose .you .oddOrEven), true)),
    ("choose a nonbasic land type", (.player (.choose .you .nonbasicLandType), true)),
    ("choose a basic land type", (.player (.choose .you .basicLandType), true)),
    ("choose a land of each basic land type", (.player (.chooseOnePerSubtype .you CardSubtype.basicLandSubtypes { zones := .battlefield, pred := .hasType .land }), true)),
    ("choose a player with the most life or tied for most life", (.player (.choose .you .playerWithMostLife), true)),
    ("you may play an additional land this turn", (.installEffect (.applyRule .untilEndOfTurn (.player (.additionalLands .you 1))), false)),
    ("the \"legend rule\" doesn't apply to permanents you control this turn", (.installEffect (.applyRule .untilEndOfTurn (.game (.legendRuleDisabled .you))), false)),
    ("the legend rule doesn't apply to permanents you control this turn", (.installEffect (.applyRule .untilEndOfTurn (.game (.legendRuleDisabled .you))), false)),
    ("the legend rule doesn't apply to permanents you control until end of turn", (.installEffect (.applyRule .untilEndOfTurn (.game (.legendRuleDisabled .you))), false)),
    ("the legend rule doesn't apply to permanents you control", (.installEffect (.applyRule .untilEndOfTurn (.game (.legendRuleDisabled .you))), false)),
    ("after this main phase, there is an additional combat phase followed by an additional main phase", (.turn (.extraPhase .combat true none true false none false true), false)),
    ("if it's a main phase, there is an additional combat phase after this phase, followed by an additional main phase", (.turn (.extraPhase .combat true none true false none false true), false)),
    ("if it is a main phase, there is an additional combat phase after this phase, followed by an additional main phase", (.turn (.extraPhase .combat true none true false none false true), false)),
    ("after this phase, there is an additional combat phase followed by an additional main phase", (.turn (.extraPhase .combat true none true false), false)),
    ("there is an additional combat phase after this phase followed by an additional main phase", (.turn (.extraPhase .combat true none true false), false)),
    ("there is an additional combat phase after this phase, followed by an additional main phase", (.turn (.extraPhase .combat true none true false), false)),
    ("there's an additional combat phase after this phase followed by an additional main phase", (.turn (.extraPhase .combat true none true false), false)),
    ("there's an additional combat phase after this phase, followed by an additional main phase", (.turn (.extraPhase .combat true none true false), false)),
    ("after the second main phase this turn, there's an additional combat phase followed by an additional main phase", (.turn (.extraPhase .combat false (some .postcombatMain) true false), false)),
    ("after the second main phase this turn, there is an additional combat phase followed by an additional main phase", (.turn (.extraPhase .combat false (some .postcombatMain) true false), false)),
    ("after this phase, there is an additional combat phase", (.turn (.extraPhase .combat true), false)),
    ("after this main phase, there is an additional combat phase", (.turn (.extraPhase .combat true), false)),
    ("after this main phase, there are two additional combat phases", (.turn (.extraPhase .combat true none false false none false true 2), false)),
    ("after this combat phase, there is an additional combat phase", (.turn (.extraPhase .combat true), false)),
    ("there's an additional combat phase after this phase", (.turn (.extraPhase .combat true), false)),
    ("there is an additional combat phase after this phase", (.turn (.extraPhase .combat true), false)),
    ("there is an additional combat phase", (.turn (.extraPhase .combat false), false)),
    ("there is an additional beginning phase after this phase", (.turn (.extraPhase .beginning true), false)),
    ("after this phase, there is an additional beginning phase", (.turn (.extraPhase .beginning true), false)),
    ("end the combat phase", (.turn (.endPhase .combat), false)),
    ("end the turn", (.turn .endTurn, false)),
    ("the player whose turn it is may end the turn", (.optional .activePlayer none (.turn .endTurn) .noop, false)),
    ("the active player may end the turn", (.optional .activePlayer none (.turn .endTurn) .noop, false)),
    ("take an extra turn after this one", (.turn (.extraTurn .you none), false)),
    ("that player gets an additional upkeep step after this step", (.turn (.extraStep .upkeep true), false)),
    ("you get an additional upkeep step after this step", (.turn (.extraStep .upkeep true), false)),
    ("you get that many additional upkeep steps after this phase", (.turn (.extraStep .upkeep true .eventAmount true), false)),
    ("reverse the game's turn order", (.turn .reverseTurnOrder, false)),
    ("chaos ensues", (.player .chaosEnsues, false)),
    ("each player chooses green anchor or red waterfall", (.player (.chooseNamedAnchor .eachPlayer #["green anchor", "red waterfall"] false), false)),
    ("each player who last chose green anchor chooses red waterfall, and vice versa", (.player (.chooseNamedAnchor .eachPlayer #["green anchor", "red waterfall"] true), false)),
    ("after this step, there is an additional upkeep step", (.turn (.extraStep .upkeep true), false)),
    ("there is an additional upkeep step", (.turn (.extraStep .upkeep false), false)),
    ("there is an additional end step after this step", (.turn (.extraStep .end true), false)),
    ("after this step, there is an additional end step", (.turn (.extraStep .end true), false)),
    ("there is an additional end step", (.turn (.extraStep .end false), false)),
    ("planeswalk", (.player .planeswalk, false)),
    ("roll the planar die", (.player .rollPlanarDie, false)),
    ("the player who wins this game also wins the match", (.installEffect (.applyRule .indefinite (.playtest .winnerWinsMatch)), false)),
    ("the player who wins this game also wins the match for the rest of the game", (.installEffect (.applyRule .indefinite (.playtest .winnerWinsMatch)), false)),
    ("choose a color or colorless", (.player (.choose .you .colorOrColorless), true)),
    ("write one of its creature types on your buddy list", (.permanent (.writeTypeToBuddyList .triggerSubject), false)),
    ("write one of that permanent's creature types on your buddy list", (.permanent (.writeTypeToBuddyList .triggerSubject), false)),
    ("write one of that object's creature types on your buddy list", (.permanent (.writeTypeToBuddyList .triggerSubject), false)),
    ("write one of that creature's creature types on your buddy list", (.permanent (.writeTypeToBuddyList .triggerSubject), false)),
    ("your team may pass the ball", (.player .passTheBall, false)),
    ("choose a 10-digit number at random and write it down", (.player (.chooseRandomDigits 10), false)),
    ("choose a 10-digit number at random", (.player (.chooseRandomDigits 10), false)),
    ("all unblocked creatures attacking you become blocked by this permanent",
      (.permanent (.becomeBlockedBy (.inZones .battlefield (.all #[.hasType .creature, .combatRole .unblocked, .combatRole (.attackingPlayer .you)])) .this), false)),
    ("all unblocked creatures attacking you become blocked by this creature",
      (.permanent (.becomeBlockedBy (.inZones .battlefield (.all #[.hasType .creature, .combatRole .unblocked, .combatRole (.attackingPlayer .you)])) .this), false)),
    ("unblocked creature attacking you becomes blocked by this permanent",
      (.permanent (.becomeBlockedBy (.inZones .battlefield (.all #[.hasType .creature, .combatRole .unblocked, .combatRole (.attackingPlayer .you)])) .this), false)),
    ("unblocked creatures attacking you becomes blocked by this permanent",
      (.permanent (.becomeBlockedBy (.inZones .battlefield (.all #[.hasType .creature, .combatRole .unblocked, .combatRole (.attackingPlayer .you)])) .this), false)),
    ("cross out an uncrossed digit on this permanent equal to that object's mana value, draw a card, and if all digits are crossed out, you win the game",
      (.player (.crossOutDigitAndCheckWin .triggerSubject), false)),
    ("each opponent shuffles three gunk cards into their library",
      (.create (.conjure (.matching .opponent .any) (.const 3) (.namedCard .gunk) (.library (.player (.matching .opponent .any)) .shuffledIn false) {} true false), false)),
    ("each opponent conjures three cards named gunk into each opponent's library, then shuffle",
      (.create (.conjure (.matching .opponent .any) (.const 3) (.namedCard .gunk) (.library (.player (.matching .opponent .any)) .shuffledIn false) {} true false), false)),
    ("each opponent conjures three cards named gunk into their library, then shuffle",
      (.create (.conjure (.matching .opponent .any) (.const 3) (.namedCard .gunk) (.library (.player (.matching .opponent .any)) .shuffledIn false) {} true false), false))
  ]

/-- Section 0 standalone idioms (`Std.HashMap`) and short pre-verb forms (`investigates`,
`for each kind of counter`, `becomes prepared`, `incubate`, `double`). -/
def parseStandaloneIdiom? (ctx : DiscourseCtx) (_norm : String) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some (instr, bindable) := standaloneIdiomMap.get? sl.low then
    return some (instr, bindable, ctx)
  if sl.low == "restart the game" then
    return some (.turn (.restartGame none none), false, ctx)
  if let some rstRest := sl.dropPrefixLow? "restart the game, leaving in exile all " then
    if let some (keepStr, putTail) := splitFirstUnquotedCI? rstRest ", then put them onto the battlefield under " then
      if let some whoRaw := dropSuffixCI? putTail " control" then
        let keepObj? : Option ObjectExpr :=
          let kLow := lower (cleanClause keepStr)
          if kLow.startsWith "non-aura permanent cards exiled with " ||
              kLow.startsWith "cards exiled with this permanent matching non-aura permanent" ||
              (kLow.contains "exiled with" && kLow.contains "non-aura" && kLow.contains "permanent") then
            some (.filter (.linkedExile .this) (.all #[.not (.hasSubtype (.literal .aura)), .isKind .permanentCard]))
          else (parseObjWithCtx ctx keepStr).map Prod.fst
        let who? : Option PlayerExpr :=
          if lower (cleanClause whoRaw) == "your" then some .you
          else (parsePossessivePlayerWithCtx ctx whoRaw).map Prod.fst
        if let (some keepObj, some who) := (keepObj?, who?) then
          return some (.turn (.restartGame (some keepObj) (some who)), false, ctx)
    else
      if let some (keepObj, ctx1) := parseObjWithCtx ctx rstRest then
        return some (.turn (.restartGame (some keepObj) none), false, ctx1)
  -- `Summary Dismissal`: `"Exile all other spells and counter all abilities"` / `"Exile all other spells"` / `"Counter all abilities"`
  if sl.low == "exile all other spells and counter all abilities" then
    return some (.seq #[
      .moveZone (.inZones .stack (.all #[.isKind .spell, .otherThan .this])) .exile .exile {},
      .stack (.counterStack (.inZones .stack (.isKind .stackAbility)) false false none true false)
    ], false, ctx)
  if sl.low == "exile all other spells" then
    return some (.moveZone (.inZones .stack (.all #[.isKind .spell, .otherThan .this])) .exile .exile {}, true, ctx)
  if sl.low == "counter all abilities" then
    return some (.stack (.counterStack (.inZones .stack (.isKind .stackAbility)) false false none true false), false, ctx)
  -- `Killing Wave`: `"For each <scope>, its controller sacrifices it unless they pay <V> life"`
  if let some kwRest := sl.dropPrefixLow? "for each " then
    if let some (scStr, payTail) := splitFirstUnquotedCI? kwRest ", its controller sacrifices it unless they pay " then
      if let some amtStr := dropSuffixCI? payTail " life" then
        match parseNounPhrase scStr, parseValueWithCtx ctx amtStr with
        | some np, some v =>
          return some (.player (.killingWave np.filter v), false, ctx)
        | _, _ => pure ()
  -- `Collective Defiance` mode 1 / `Sycorax Commander` mode 1: `"<who> discards all the cards in their hand, then draws that many cards[ minus N]"`
  if let some (whoStr, tailD) := sl.splitFirstLow? " discards all the cards in their hand, then draws that many cards" false then
    let wLow := lower (cleanClause whoStr)
    if wLow != "each player" && wLow != "each opponent" then
      let tClean := cleanClause tailD
      let subN? : Option Nat :=
        if tClean.isEmpty then some 0
        else if let some nStr := dropPrefixCI? tClean "minus " then parseNatWord? nStr
        else none
      if let some subN := subN? then
        if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
          let (vDisc, ctx2) := ctx1.allocVar
          let discI : Instruction := .moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard {}
          let drawAmt : ValueExpr :=
            if subN == 0 then .stepMetric .movedCount vDisc
            else .binary .max (.const 0) (.binary .sub (.stepMetric .movedCount vDisc) (.const (Int.ofNat subN)))
          let drawI : Instruction := .player (.drawCards who drawAmt)
          return some (.bind vDisc discI drawI, false, { ctx2 with lastPlayer? := some who })
  -- `Truth or Consequences`: `"each player secretly votes for <optA> or <optB>, then those votes are revealed"`
  if let some voteTail := sl.dropPrefixLow? "each player secretly votes for " then
    if let some optPair := dropSuffixCI? voteTail ", then those votes are revealed" then
      if let some (optA, optB) := splitFirstUnquotedCI? optPair " or " then
        let aL := lower (cleanClause optA)
        let bL := lower (cleanClause optB)
        if !aL.isEmpty && !bL.isEmpty && !aL.contains ' ' && !bL.contains ' ' &&
            aL != "a" && aL != "an" && aL != "another" && aL != "up" then
          return some (.player (.secretVoteCount aL bL), true, ctx)
  -- `Vexing Devil` standalone clause: `"any opponent may have <src> deal <amt> damage to them"`
  if let some vdRest := sl.dropPrefixLow? "any opponent may have " then
    if let some (srcStr, dmgTail) := splitFirstUnquotedCI? vdRest " deal " then
      if let some amtStr := dropSuffixCI? dmgTail " damage to them" then
        match parseObjWithCtx ctx srcStr, parseValueWithCtx ctx amtStr with
        | some (srcObj, ctx1), some amtV =>
          return some (.player (.anyOpponentMayTakeDamage srcObj amtV), true, ctx1)
        | _, _ => pure ()
  -- `Desecration Demon`: `"any opponent may sacrifice <pred> [of their choice]"`
  if let some sacRest0 := sl.dropPrefixLow? "any opponent may sacrifice " then
    let sacCore := (dropSuffixCI? sacRest0 " of their choice").getD sacRest0
    if let some np := parseNounPhrase sacCore then
      return some (.player (.anyOpponentMaySacrifice np.filter.pred), true, ctx)
  -- `Liliana, Dreadhorde General`: `"each opponent/player chooses a permanent they control of each permanent type and sacrifices the rest"`
  if sl.low == "each opponent chooses a permanent they control of each permanent type and sacrifices the rest" ||
      sl.low == "each player chooses a permanent they control of each permanent type and sacrifices the rest" then
    let pf : PlayerFilter := if sl.startsWithLow "each opponent " then .opponent else .any
    let (vPl, ctx1) := ctx.allocLoopVar
    let pool : ObjectExpr := .inZones .battlefield (.controlledBy (.ofExpr (.stepPlayers vPl)))
    let permTypes : Array CardType := #[.artifact, .battle, .creature, .enchantment, .land, .planeswalker]
    let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers vPl), count := .exact (.const 1), invertSelection := true, onePerType := permTypes }
    return some (.forEach (.eachPlayer pf) vPl (.moveZone pool .graveyard .sacrifice { choice? := some ch }), true, ctx1)
  -- `Dark Deal`: `"Each player discards all the cards in their hand, then draws that many cards[ minus N | plus N]"`
  if let some restD := (sl.dropPrefixLow? "each player discards all the cards in their hand, then draws that many cards").orElse
      (fun _ => (sl.dropPrefixLow? "each opponent discards all the cards in their hand, then draws that many cards").orElse
        (fun _ => sl.dropPrefixLow? "discard your hand, then draw that many cards")) then
    let who : PlayerFilter :=
      if sl.startsWithLow "each opponent " then .opponent
      else if sl.startsWithLow "discard your hand" then .you
      else .any
    let rClean := cleanClause restD
    let delta? : Option Int :=
      if rClean.isEmpty then some 0
      else if let some nStr := dropPrefixCI? rClean "minus " then
        (parseNatWord? nStr).map fun n => -(Int.ofNat n)
      else if let some nStr := dropPrefixCI? rClean "plus " then
        (parseNatWord? nStr).map fun n => Int.ofNat n
      else none
    if let some delta := delta? then
      return some (.player (.discardHandThenDrawDelta who delta), false, ctx)
  -- `Over the Top`: `"Each player reveals a number of cards from the top of their library equal to the number of <pred> they control, puts all <putPred> they revealed this way onto the battlefield, and puts the rest <dest>"`
  if let some ottRest := sl.dropPrefixLow? "each player reveals a number of cards from the top of their library equal to the number of " then
    if let some (cntPart, afterCtrl) := splitFirstUnquotedCI? ottRest " they control, puts all " then
      if let some (putPart, restDestPart) := splitFirstUnquotedCI? afterCtrl " they revealed this way onto the battlefield, and puts the rest " then
        let putPred? : Option ObjectPred :=
          let pLow := lower (cleanClause putPart)
          if pLow == "permanent cards" then some .isPermanentCard
          else (parseNounPhrase putPart).map (·.filter.pred)
        let restDest? : Option DestZoneSpec :=
          let rLow := lower (cleanClause restDestPart)
          if rLow == "into their graveyard" || rLow == "into their graveyards" then some .graveyard
          else (parseDestZoneWithMods? ctx restDestPart).map Prod.fst
        match parseNounPhrase cntPart, putPred?, restDest? with
        | some cntNp, some putPred, some restDest =>
          return some (.player (.eachRevealCountPutRest cntNp.filter.pred putPred restDest), false, ctx)
        | _, _, _ => pure ()
  -- `Planetary Annihilation`: `"Each player chooses <N> <noun> they control, then sacrifices the rest"`
  if let some restCh := sl.dropPrefixLow? "each player chooses " then
    if let some keepStr := dropSuffixCI? restCh " they control, then sacrifices the rest" then
      let ws := splitWordsRaw keepStr
      if hws : ws.size >= 2 then
        if let some n := parseNatWord? (ws[0]'(by omega)) then
          let nounStr := String.intercalate " " (ws.extract 1 ws.size).toList
          if let some np := parseNounPhrase nounStr then
            return some (.player (.chooseUpToThenSacrificeRest np.filter.pred n), false, ctx)
  -- `Archfiend of Depravity`: `"<who> chooses up to <N> <noun> they control, then sacrifices the rest"`
  if let some (whoStr, restCh) := sl.splitFirstLow? " chooses " false then
    if let some keepStr := dropSuffixCI? restCh " they control, then sacrifices the rest" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some (cntR, nounStr) := parseExprCountRange? keepStr then
          if let some np := parseNounPhrase nounStr then
            let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[np.filter.pred, .controlledBy (.ofExpr who)])
            let ch : MoveChoiceSpec := { chooser := .player who, count := cntR, invertSelection := true }
            return some (.moveZone pool .graveyard .sacrifice { choice? := some ch }, true, ctx1)
  -- `Eumidian Wastewaker`: `"<p1> and <p2> each discard a card or sacrifice a permanent"`
  if let some (playersPart, actPart) := sl.splitFirstLow? " each discard " false then
    if let some (cardStr, permStr) := splitFirstUnquotedCI? actPart " or sacrifice " then
      if let some (p1Str, p2Str) := splitFirstUnquotedCI? playersPart " and " then
        match parsePlayerWithCtx ctx p1Str, parsePlayerWithCtx ctx p2Str with
        | some (p1, ctx1), some (p2, ctx2) =>
          let parseCardPred (s : String) : Option ObjectPred :=
            let cl := lower (cleanClause s)
            if cl == "a card" || cl == "one card" then some .anyObject
            else (parseNounPhrase s).map fun np =>
              match np.filter.pred with
              | .isKind .card => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
              | other => other
          let parsePermPred (s : String) : Option ObjectPred :=
            let pl := lower (cleanClause s)
            if pl == "a permanent" || pl == "one permanent" then some .anyObject
            else (parseNounPhrase s).map (·.filter.pred)
          match parseCardPred cardStr, parsePermPred permStr with
          | some cp, some pp =>
            let _ := ctx1
            return some (.player (.eachDiscardOrSacrifice #[p1, p2] cp pp), true, ctx2)
          | _, _ => pure ()
        | _, _ => pure ()
  -- `Destined Confrontation`: `"each player chooses any number of creatures they control with total power N or less, then sacrifices all other creatures they control"`
  if let some restPow := sl.dropPrefixLow? "each player chooses any number of creatures they control with total power " then
    if let some nStr := dropSuffixCI? restPow " or less, then sacrifices all other creatures they control" then
      if let some n := parseNatWord? nStr then
        return some (.player (.chooseSubsetTotalPowerThenSacrificeRest n), false, ctx)
  -- CR 700.8d (`Stick Together`): `"Each player chooses a party from among creatures they control, then sacrifices the rest."`
  if sl.low == "choose a party from among creatures you control, then sacrifice the rest" ||
      sl.low == "choose a party from among the creatures you control, then sacrifice the rest" ||
      sl.low == "you choose a party from among creatures you control, then sacrifice the rest" ||
      sl.low == "you choose a party from among the creatures you control, then sacrifice the rest" then
    return some (.player (.choosePartyThenSacrificeRest .you), false, ctx)
  if let some (whoStr, tailParty) := (sl.splitFirstLow? " chooses a party from among ").orElse
      (fun _ => sl.splitFirstLow? " choose a party from among ") then
    let tl := lower (cleanClause tailParty)
    if tl == "creatures they control, then sacrifices the rest" ||
        tl == "the creatures they control, then sacrifices the rest" ||
        tl == "creatures they control, then sacrifice the rest" ||
        tl == "the creatures they control, then sacrifice the rest" ||
        tl == "creatures they control, then sacrifices all other creatures they control" ||
        tl == "creatures you control, then sacrifice the rest" then
      if let some (who, ctx') := parsePlayerWithCtx ctx whoStr then
        return some (.player (.choosePartyThenSacrificeRest who), false, ctx')
  -- `The Legend of Yangchen` Ch I (canonical single-sentence form)
  if let some restY := sl.dropPrefixLow? "starting with you, each player chooses up to " then
    let ySplit? :=
      (splitFirstUnquotedCI? restY " from among permanents your opponents control, then exiles those permanents").orElse fun _ =>
      (splitFirstUnquotedCI? restY " from among permanents they don't control, then exiles those permanents").orElse
        fun _ => splitFirstUnquotedCI? restY " they don't control, then exiles those permanents"
    if let some (pickPart, _) := ySplit? then
      let ws := splitWordsRaw pickPart
      if hws : ws.size >= 2 then
        if let some maxC := parseNatWord? ws[0] then
          let predRaw := String.intercalate " " (ws.extract 1 ws.size).toList
          if let some np := parseNounPhrase predRaw then
            return some (.player (.eachPlayerChoosesThenExile np.filter.pred maxC), true, ctx)
  if let some rest := sl.dropPrefixLow? "each player may exile their hand and draw a number of cards equal to " then
    if let some v := parseValueWithCtx ctx rest then
      return some (.player (.eachMayExileHandAndDraw v), true, ctx)
  if let some rest := sl.dropPrefixLow? "change the target of " then
    if let some (objStr, toStr) := splitLastCI? rest " to " then
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        if let some (ft, ctx2) := parseObjWithCtx ctx1 toStr then
          return some (.stack (.chooseNewTargets obj false (some ft)), false, ctx2)
  if let some rest := (sl.dropPrefixLow? "change the target of ").orElse
      (fun _ => sl.dropPrefixLow? "choose new targets for ") then
    if let some anyRest := dropPrefixCI? rest "any number of " then
      let aLow := lower (cleanClause anyRest)
      if aLow == "other spells and/or abilities" || aLow == "other spells or abilities" then
        return some (.stack (.chooseNewTargets
          (.inZones .stack (.all #[.otherThan .this, .any #[.isKind .spell, .isKind .stackAbility]])) false none), false, ctx)
      if let some (obj, ctx1) := parseObjWithCtx ctx anyRest then
        return some (.stack (.chooseNewTargets obj false), false, ctx1)
    if let some (obj, ctx1) := parseObjWithCtx ctx rest then
      return some (.stack (.chooseNewTargets obj false), false, ctx1)
  if sl.low == "redistribute any number of life totals" ||
      sl.low == "redistribute any number of players' life totals" then
    return some (.life .redistribute, false, ctx)
  if let some schemeRest := sl.dropPrefixLow? "the next time you would set a scheme in motion, set " then
    if let some nStr := dropSuffixCI? schemeRest " schemes in motion instead" then
      if let some n := parseNatWord? nStr then
        return some (.installEffect (.applyReplacement .indefinite (.setSchemeMultiple n)), false, ctx)
  if let some ctRest := sl.dropPrefixLow? "for each card type among " then
    if let some objStr := dropSuffixCI? ctRest ", you may put a permanent card of that type from your hand onto the battlefield" then
      if let some (objs, ctx1) := parseObjWithCtx ctx objStr then
        return some (.player (.putOnePerCardTypeFromHand objs), true, ctx1)
  if sl.low == "abandon this scheme" then
    return some (.player (.schemeAction true), true, ctx)
  if sl.low == "set that scheme in motion again" then
    return some (.player (.schemeAction false), true, ctx)
  if sl.low == "choose a player" then
    return some (.player (.choose .you .player), true, ctx)
  if let some whoStr := sl.dropSuffixLow? " chooses a player" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.player (.choose who .player), true, ctx1)
  if let some mdRest := sl.dropPrefixLow? "manifest dread " then
    if lower (cleanClause mdRest) == "twice" then
      return some (.player (.manifestDread .you (.const 2)), true, ctx)
    if let some cntStr := dropSuffixCI? mdRest " times" then
      if let some v := parseValueWithCtx ctx cntStr then
        return some (.player (.manifestDread .you v), true, ctx)
  if let some invWho := sl.dropSuffixLow? " investigates twice" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx invWho then
      return some (.create (.tokens who (.const 2) (.predefined .clue #[]) { isInvestigate := true }), true, ctx1)
  if let some (invWho, invTail) := sl.splitFirstLow? " investigates " false then
    if let some cntStr := dropSuffixCI? invTail " times" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx invWho then
        if let some v := parseValueWithCtx ctx1 cntStr then
          return some (.create (.tokens who v (.predefined .clue #[]) { isInvestigate := true }), true, ctx1)
  if let some invWho := sl.dropSuffixLow? " investigates" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx invWho then
      return some (.create (.tokens who (.const 1) (.predefined .clue #[]) { isInvestigate := true }), true, ctx1)
  if let some invRest := sl.dropPrefixLow? "investigate " then
    if let some cntStr := dropSuffixCI? invRest " times" then
      if let some v := parseValueWithCtx ctx cntStr then
        return some (.create (.tokens .you v (.predefined .clue #[]) { isInvestigate := true }), true, ctx)
  if let some pfStr := sl.dropPrefixLow? "investigate twice for each " then
    let lowPf := lower (cleanClause pfStr)
    if lowPf == "card discarded this way" || lowPf == "card moved this way" then
      let v := ctx.lastActionVar?.getD ⟨0⟩
      return some (.create (.tokens .you (.binary .mul (.const 2) (.stepMetric .movedCount v)) (.predefined .clue #[]) { isInvestigate := true }), true, ctx)
    if let some v := parseValueWithCtx ctx ("for each " ++ pfStr) then
      return some (.create (.tokens .you (.binary .mul (.const 2) v) (.predefined .clue #[]) { isInvestigate := true }), true, ctx)
  if let some pfStr := sl.dropPrefixLow? "investigate once for each " then
    if let some pf := parsePlayerFilter? pfStr then
      let (v, ctx1) := ctx.allocLoopVar
      return some (.forEach (.eachPlayer pf) v (.create (.tokens .you (.const 1) (.predefined .clue #[]) { isInvestigate := true })), true, ctx1)
  if let some pfStr := sl.dropPrefixLow? "investigate for each " then
    let v? := (parseValueWithCtx ctx ("for each " ++ pfStr)).orElse fun _ =>
      (parseNounPhrase pfStr).map fun np => .aggregate .count .one np.filter.toExpr
    if let some v := v? then
      return some (.create (.tokens .you v (.predefined .clue #[]) { isInvestigate := true }), true, ctx)
  if let some ceRest := (sl.dropPrefixLow? "you may collect evidence ").orElse (fun _ => sl.dropPrefixLow? "collect evidence ") then
    let isOpt := sl.startsWithLow "you may "
    let ceClean := cleanClause ceRest
    if lower ceClean == "x" then
      return some (.player (.collectEvidence .you none isOpt), true, ctx)
    if let some v := parseValueWithCtx ctx ceClean then
      return some (.player (.collectEvidence .you (some v) isOpt), true, ctx)
  if let some secRest := sl.dropPrefixLow? "secretly choose " then
    let parts := (secRest.replace ", or " ", " |>.replace " or " ", ").splitOn ","
      |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    let subs := parts.filterMap CardSubtype.ofOracle? |>.toArray
    if subs.size >= 2 && subs.size == parts.length then
      return some (.player (.secretChooseSubtype subs), true, ctx)
  if let some prRest := sl.dropPrefixLow? "for each kind of counter on " then
    if let some (tgtStr, _) := splitFirstUnquotedCI? prRest ", give " then
      if let some (obj, ctx1) := parseObjWithCtx ctx tgtStr then
        return some (.player (.proliferate .you (.const 1) (some obj)), false, ctx1)
  if let some prepObjStr := (sl.dropSuffixLow? " becomes prepared").orElse (fun _ => sl.dropSuffixLow? " become prepared") then
    if let some (obj, ctx1) := parseObjWithCtx ctx prepObjStr then
      return some (.permanent (.setDesignation obj .prepared true), false, ctx1)
  if let some supRest := sl.dropPrefixLow? "support " then
    let supPred : ObjectPred :=
      if ctx.isCreatureSource then .all #[.otherThan .this, .hasType .creature]
      else .hasType .creature
    if lower (cleanClause supRest) == "x" then
      let (_, ctx1) := ctx.pushTargetSlot {
        domain := .object .battlefield supPred
        count := .upToX
      }
      return some (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .allTargets), true, ctx1)
    if let some n := parseNatWord? supRest then
      let (_, ctx1) := ctx.pushTargetSlot {
        domain := .object .battlefield supPred
        count := .upTo n
      }
      return some (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .allTargets), true, ctx1)
  if let some adRest := sl.dropPrefixLow? "adapt " then
    if let some n := parseNatWord? adRest then
      return some (.ifCond
        (.not (.exists (.filter .this (.counterCount (some .plusOnePlusOne) .ge (.const 1)))))
        (.permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n))) .this))
        .noop, false, ctx)
  if let some redRest := sl.dropPrefixLow? "reduce " then
    if let some (whoPart, amtPart) := splitFirstUnquotedCI? redRest " speed by " then
      if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoPart then
        if let some n := parseNatWord? amtPart then
          return some (.player (.modifySpeed who (-(Int.ofNat n)) 0), false, ctx1)
  if let some incRest0 := sl.dropPrefixLow? "incubate " then
    let (incMain, whereX?) : String × Option ValueExpr :=
      match splitFirstUnquotedCI? incRest0 ", where x is " with
      | some (a, b) => (a, parseValueWithCtx ctx b)
      | none => (incRest0, none)
    let (valStr, times?) : String × Option ValueExpr :=
      match dropSuffixCI? incMain " twice" with
      | some pre => (pre, some (.const 2))
      | none =>
        match dropSuffixCI? incMain " x times" with
        | some pre => (pre, some .chosenX)
        | none =>
          match dropSuffixCI? incMain " times" with
          | some preTimes =>
            match splitLastCI? preTimes " " with
            | some (vPart, nPart) =>
              match parseNatWord? nPart with
              | some n => (vPart, some (.const (Int.ofNat n)))
              | none => (incMain, none)
            | none => (incMain, none)
          | none => (incMain, none)
    if let some v0 := parseValueWithCtx ctx valStr then
      let v := match whereX? with | some xv => substValueX xv v0 | none => v0
      let oneInc : Instruction :=
        .create (.tokens .you (.const 1) (.predefined .incubator #[]) { counters := #[(.plusOnePlusOne, v)] })
      match times? with
      | some tv =>
        let (vLoop, ctx1) := ctx.allocLoopVar
        return some (.forEach (.repeatTimes tv) vLoop oneInc, true, ctx1)
      | none =>
        return some (oneInc, true, ctx)
  if let some dblRest := sl.dropPrefixLow? "double " then
    if lower dblRest == "your life total" then
      return some (.life (.set .you (.binary .mul (.playerMetric .life .you) (.const 2))), true, ctx)
    let (dblCore, dur?) := peelTrailingDuration dblRest (some ctx)
    let dcSl := LowerSlice.of dblCore
    if let some objStr := dcSl.dropPrefixLow? "the power and toughness of " then
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj .doublePT), false, ctx1)
    if let some objStr := dcSl.dropPrefixLow? "the power of " then
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj .doublePower), false, ctx1)
    if let some objStr0 := (dcSl.dropSuffixLow? "'s power and toughness").orElse
        (fun _ => dcSl.dropSuffixLow? " power and toughness") then
      let objStr := if lower objStr0 == "its" then "it" else objStr0
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.modifyPT (.objectStat .power obj) (.objectStat .toughness obj))), false, ctx1)
    if let some objStr0 := (dcSl.dropSuffixLow? "'s power").orElse
        (fun _ => dcSl.dropSuffixLow? " power") then
      let objStr := if lower objStr0 == "its" then "it" else objStr0
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj (.modifyPT (.objectStat .power obj) (.const 0))), false, ctx1)
  if let some trpRest := sl.dropPrefixLow? "triple " then
    let (trpCore, dur?) := peelTrailingDuration trpRest (some ctx)
    let tcSl := LowerSlice.of trpCore
    if let some objStr := tcSl.dropPrefixLow? "the power and toughness of " then
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj .triplePT), false, ctx1)
    if let some objStr0 := (tcSl.dropSuffixLow? "'s power and toughness").orElse
        (fun _ => tcSl.dropSuffixLow? " power and toughness") then
      let objStr := if lower objStr0 == "its" then "it" else objStr0
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj .triplePT), false, ctx1)
  if let some swRest := sl.dropPrefixLow? "switch " then
    let (swCore, dur?) := peelTrailingDuration swRest (some ctx)
    let swSl := LowerSlice.of swCore
    if let some objStr0 := swSl.dropPrefixLow? "the power and toughness of " then
      let objStr := (dropPrefixCI? objStr0 "each of ").getD objStr0
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj .switchPT), false, ctx1)
    if let some objStr0 := (swSl.dropSuffixLow? "'s power and toughness").orElse
        (fun _ => swSl.dropSuffixLow? " power and toughness") then
      let objStr := if lower objStr0 == "its" then "it" else objStr0
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.installEffect (.applyContinuous (dur?.getD .untilEndOfTurn) obj .switchPT), false, ctx1)
  if let some valStr := sl.dropPrefixLow? "have the value of x become " then
    if let some v := parseValueWithCtx ctx valStr then
      return some (.stack (.setChosenX .triggerSubject v), false, ctx)
  if sl.low == "double the value of x" then
    return some (.stack (.setChosenX .triggerSubject (.binary .mul (.const 2) (.spellChosenX .triggerSubject))), false, ctx)
  return none


@[noinline] private def parseDrawForEach? (ctx : DiscourseCtx) (eachStr : String) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let eSl := LowerSlice.of eachStr
  if eSl.low == "card you've discarded this turn" || eSl.low == "card you discarded this turn" then
    return some (.player (.drawCards .you (.playerMetric .cardsDiscardedThisTurn .you)), true, ctx)
  if let some amongStr := eSl.dropPrefixLow? "color among " then
    if let some (obj, ctx1) := parseObjWithCtx ctx amongStr then
      return some (.player (.drawCards .you (.colorCountAmong obj)), true, ctx1)
  if let some amongStr := eSl.dropPrefixLow? "card type among " then
    if let some (obj, ctx1) := parseObjWithCtx ctx amongStr then
      return some (.player (.drawCards .you (.cardTypeCount obj)), true, ctx1)
  if let some gyRest := eSl.dropPrefixLow? "graveyard with " then
    if let some nStr := dropSuffixCI? gyRest " or more cards in it" then
      if let some n := parseNatWord? nStr then
        let amt := ValueExpr.playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const (Int.ofNat n))))
        return some (.player (.drawCards .you amt), false, ctx)
  if eSl.low == "opponent who drew a card this way" || eSl.low == "player who drew a card this way" ||
      eSl.low == "player affected this way" then
    let amt := match ctx.lastActionVar? with | some v => ValueExpr.stepMetric .distinctPlayersAffected v | none => .eventAmount
    return some (.player (.drawCards .you amt), false, ctx)
  if eSl.low == "counter removed this way" || eSl.low == "counters removed this way" ||
      eSl.low == "counter modified this way" || eSl.low == "counters modified this way" then
    let amt := match ctx.lastActionVar? with | some v => ValueExpr.stepMetric .countersChanged v | none => .eventAmount
    return some (.player (.drawCards .you amt), false, ctx)
  if let some amt := parseStepWayCountValue? ctx eachStr then
    return some (.player (.drawCards .you amt), false, ctx)
  if let some (kPart, srcPart) := eSl.splitFirstLow? " counter on " then
    match CounterKind.ofPrefix ((splitWordsRaw kPart).toList.map lower), parseObjWithCtx ctx srcPart with
    | some (ek, _), some (srcObj, ctx1) =>
      return some (.player (.drawCards .you (.counterCount (some ek) srcObj)), true, ctx1)
    | _, _ => pure ()
  if let some srcPart := eSl.dropPrefixLow? "counter on " then
    if let some (srcObj, ctx1) := parseObjWithCtx ctx srcPart then
      return some (.player (.drawCards .you (.counterCount none srcObj)), true, ctx1)
  if let some preCtrl := (eSl.dropSuffixLow? " its controller controls").orElse fun _ =>
      (eSl.dropSuffixLow? " enchanted or equipped permanent's controller controls").orElse fun _ =>
      eSl.dropSuffixLow? " enchanted creature's controller controls" then
    if let some np := parseNounPhrase preCtrl then
      let subj := ctx.lastSubject?.getD (if ctx.attachedHostCtx then .attachedHost else .triggerSubject)
      let obj := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[np.filter.pred, .controlledBy (.ofExpr (.controllerOf subj))])
      return some (.player (.drawCards .you (.aggregate .count .one obj)), false, ctx)
  if let some (obj, ctx1) := parseObjWithCtx ctx eachStr then
    return some (.player (.drawCards .you (.aggregate .count .one obj)), false, { ctx1 with lastSubject? := some obj })
  if let some np := parseNounPhrase eachStr then
    let obj := ObjectExpr.inZones np.filter.zones np.filter.pred
    let amt := ValueExpr.aggregate .count .one obj
    return some (.player (.drawCards .you amt), false, { ctx with lastSubject? := some obj })
  if let some v := parseValueWithCtx ctx ("for each " ++ eachStr) then
    return some (.player (.drawCards .you v), true, ctx)
  return none

@[noinline] private def parseDrawLead? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let some rest := sl.dropPrefixLow? "draw " | return none
  let rSl := LowerSlice.of rest
  if rSl.low == "a card at the beginning of the next turn's upkeep" then
    return some (.installEffect (.createDelayedTrigger {
      pattern := .stepEachUpkeep
      duration := .indefinite
      oneShot := true
      afterCurrentTurn := true
      effect := { body := .player (.drawCards .you (.const 1) false) }
    }), false, ctx)
  if rSl.low == "an additional card" then
    return some (.player (.drawCards .you (.const 1)), false, ctx)
  if let some halfRest := rSl.dropPrefixLow? "half " then
    if let some vStr := (dropSuffixCI? halfRest " cards, rounded down").orElse
        (fun _ => dropSuffixCI? halfRest " card, rounded down") then
      if let some v := parseValueWithCtx ctx vStr then
        return some (.player (.drawCards .you (.binary .divFloor v (.const 2))), true, ctx)
  if let some nStr := rSl.dropSuffixLow? " additional cards" then
    if let some v := parseValueWithCtx ctx nStr then
      return some (.player (.drawCards .you v), true, ctx)
  if let some eqStr0 := rSl.dropPrefixLow? "cards equal to " then
    if lower eqStr0 == "the difference" then
      if let some cap := ctx.diffThreshold? then
        return some (.player (.drawCards .you (.binary .max (.const 0) (.binary .sub (.const cap) (.playerMetric .handSize .you)))), true, ctx)
      else if let some lp := ctx.lastPlayer? then
        if lp != .you then
          return some (.player (.drawCards .you (.binary .sub (.playerMetric .handSize lp) (.playerMetric .handSize .you))), true, ctx)
      return some (.player (.drawCards .you (.binary .max (.const 0) (.binary .sub (.const 10) (.playerMetric .handSize .you)))), true, ctx)
    let eqLow := lower eqStr0
    let (eqStr, ctxD) : String × DiscourseCtx :=
      if eqLow.contains "target player's" then
        let (idx, c1) := ctx.pushTargetSlot { domain := .player .any }
        (eqStr0.replace "target player's" "that player's", { c1 with lastPlayer? := some (.target idx) })
      else if eqLow.contains "target opponent's" then
        let (idx, c1) := ctx.pushTargetSlot { domain := .player .opponent }
        (eqStr0.replace "target opponent's" "that player's", { c1 with lastPlayer? := some (.target idx) })
      else (eqStr0, ctx)
    if let some v := parseValueWithCtx ctxD eqStr then
      return some (.player (.drawCards .you v), true, ctxD)
  if let some upRest := rSl.dropPrefixLow? "up to " then
    if let some nStr := (dropSuffixCI? upRest " cards").orElse (fun _ => dropSuffixCI? upRest " card") then
      if let some v := parseValueWithCtx ctx nStr then
        return some (.player (.drawCards .you v true), true, ctx)
  if let some everyStr := rSl.dropPrefixLow? "a card for every " then
    if let some v := parseValueExpr ("for every " ++ everyStr) then
      return some (.player (.drawCards .you v), true, ctx)
  if let some eachStr := (rSl.dropPrefixLow? "a card for each ").orElse
      (fun _ => rSl.dropPrefixLow? "an additional card for each ") then
    if let some res := parseDrawForEach? ctx eachStr then
      return some res
  if let some (cnt1Str, addStr) := (rSl.splitFirstLow? " cards plus ").orElse
      (fun _ => rSl.splitFirstLow? " card plus ") then
    match parseValueWithCtx ctx cnt1Str, parseValueWithCtx ctx addStr with
    | some v1, some v2 =>
      return some (.player (.drawCards .you (.binary .add v1 v2)), true, ctx)
    | _, _ => pure ()
  if rSl.low == "another card" then
    return some (.player (.drawCards .you (.const 1)), false, ctx)
  if let some nStr0 := (rSl.dropSuffixLow? " cards").orElse (fun _ => rSl.dropSuffixLow? " card") then
    let n0Low := lower nStr0
    let (nStr, ctxD) : String × DiscourseCtx :=
      if n0Low.contains "target player's" then
        let (idx, c1) := ctx.pushTargetSlot { domain := .player .any }
        (nStr0.replace "target player's" "that player's", { c1 with lastPlayer? := some (.target idx) })
      else if n0Low.contains "target opponent's" then
        let (idx, c1) := ctx.pushTargetSlot { domain := .player .opponent }
        (nStr0.replace "target opponent's" "that player's", { c1 with lastPlayer? := some (.target idx) })
      else (nStr0, ctx)
    if let some v := parseValueWithCtx ctxD nStr then
      let isBindable := match v with | .const 1 | .stepMetric _ _ => false | _ => true
      return some (.player (.drawCards .you v), isBindable, ctxD)
  return none

@[noinline] private def parseChooseLead? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let some rest := sl.dropPrefixLow? "choose " | return none
  if let some betweenRest := dropPrefixCI? rest "a number between " then
    if let some (loStr, hiStr) := splitFirstCI? betweenRest " and " then
      match parseNatWord? loStr, parseNatWord? hiStr with
      | some lo, some hi =>
        return some (.player (.choose .you (.numberRange lo hi)), true, ctx)
      | _, _ => pure ()
  if lower rest == "an opponent at random" then
    return some (.player (.choose .you (.opponentAtRandom .any)), true, ctx)
  if let some randTail := dropPrefixCI? rest "an opponent at random " then
    let rLow := lower (cleanClause randTail)
    if rLow == "that this creature didn't attack during your last combat" ||
        rLow == "that this permanent didn't attack during your last combat" then
      return some (.player (.choose .you (.opponentAtRandom .notAttackedByThisLastCombat)), true, ctx)
  if let some inZoneRest := dropPrefixCI? rest "a card at random in " then
    if let some (zs, ctx1) := parseZoneSetWithCtx ctx inZoneRest then
      return some (.player (.chooseObjects .you (.inZones zs .anyObject) (.exact (.const 1)) false true none), true, ctx1)
  if let some craftTail0 := (dropPrefixCI? rest "an exiled card used to craft ").orElse
      (fun _ => dropPrefixCI? rest "a card used to craft ") then
    let (craftTail, atRand) :=
      match dropSuffixCI? craftTail0 " at random" with
      | some pre => (pre, true)
      | none => (craftTail0, false)
    let srcObj? : Option ObjectExpr :=
      let cl := lower (cleanClause craftTail)
      if cl == "it" || isSelfObjectPhrase craftTail then some .this
      else (parseObjWithCtx ctx craftTail).map Prod.fst
    if let some srcObj := srcObj? then
      return some (.player (.chooseObjects .you (.craftedWith srcObj) (.exact (.const 1)) false atRand none), true, ctx)
  if let some preMv := dropSuffixCI? rest " with different mana values" then
    if let some anyRest := dropPrefixCI? preMv "any number of " then
      if let some (poolObj, ctx1) := parseObjWithCtx ctx anyRest then
        return some (.player (.chooseObjects .you poolObj .anyNumber false false (some .distinctManaValues)), true, ctx1)
  if let some preNm := dropSuffixCI? rest " with different names" then
    if let some anyRest := dropPrefixCI? preNm "any number of " then
      if let some (poolObj, ctx1) := parseObjWithCtx ctx anyRest then
        return some (.player (.chooseObjects .you poolObj .anyNumber false false (some .distinctNames)), true, ctx1)
  if let some upRest := dropPrefixCI? rest "up to " then
    if !(lower upRest).contains "target " then
      if let some (cntR, predRaw) := parseExprCountRange? ("up to " ++ upRest) then
        if let some np := parseNounPhrase predRaw then
          return some (.player (.chooseObjects .you np.filter.toExpr cntR false false none), true, ctx)
  if let some (pickStr, _) := splitFirstUnquotedCI? rest ", then destroy the rest" then
    if let some (cntR, predRaw) := parseExprCountRange? pickStr then
      if let some np := parseNounPhrase predRaw then
        let ch : MoveChoiceSpec := { chooser := .controller, count := cntR, invertSelection := true }
        return some (.moveZone (.inZones .battlefield np.filter.pred) .graveyard .destroy { choice? := some ch }, true, ctx)
  if let some (lhs, rhs) := splitFirstUnquotedCI? rest " and " then
    if (lower lhs).contains "target " && (lower rhs).contains "target " then
      match parseTargetSlot lhs, parseTargetSlot rhs with
      | some s1, some s2 =>
        let (_, ctx1) := ctx.pushTargetSlot s1
        let (_, ctx2) := ctx1.pushTargetSlot s2
        return some (.noop, false, ctx2)
      | _, _ => pure ()
  if let some exclRest := dropPrefixCI? rest "a creature type other than " then
    let parts := (exclRest.replace ", or " ", " |>.replace " or " ", ").splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    let subs := parts.filterMap CardSubtype.ofOracle? |>.toArray
    if !subs.isEmpty && subs.size == parts.length then
      return some (.player (.choose .you (.creatureType subs)), true, ctx)
  if let some exactRest := dropPrefixCI? rest "exactly " then
    let ews := splitWordsRaw exactRest
    if hews : ews.size >= 2 then
      if let some n := parseNatWord? ews[0] then
        let npStr := String.intercalate " " (ews.extract 1 ews.size).toList
        if let some np := parseNounPhrase npStr then
          if !np.isTarget then
            return some (.player (.chooseObjects .you np.filter.toExpr (.exact (.const (Int.ofNat n)))), true, ctx)
  if lower rest == "a card exiled this way" || lower rest == "one of those cards" then
    if let some v := ctx.lastActionVar? then
      return some (.player (.chooseObjects .you (.stepObjects v) (.exact (.const 1))), true, ctx)
  if let some preFrom := (dropSuffixCI? rest " from among them").orElse (fun _ => dropSuffixCI? rest " from among those cards") then
    let pool : ObjectExpr :=
      match ctx.lastActionVar? with
      | some v => .stepObjects v
      | none => ctx.lastSubject?.getD .triggerSubject
    let preLow := lower (cleanClause preFrom)
    if preLow == "a card" || preLow == "one card" || preLow == "one" then
      return some (.player (.chooseObjects .you pool (.exact (.const 1))), true, ctx)
    else if let some np := parseNounPhrase preFrom then
      let cleanP := match np.filter.pred with
        | .isKind .card => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
        | other => other
      let filtPool := if cleanP == .anyObject then pool else .filter pool cleanP
      return some (.player (.chooseObjects .you filtPool (.exact (.const 1))), true, ctx)
  -- `Koh, the Face Stealer`: `"choose a creature card exiled with this permanent"` / `"choose <pred> card exiled with this permanent"`
  if let some (predPart, _) := (splitFirstUnquotedCI? rest " exiled with this permanent").orElse
      (fun _ => splitFirstUnquotedCI? rest " exiled with this creature") then
    if !(lower predPart).contains "target " then
      if let some np := parseNounPhrase predPart then
        return some (.player (.chooseLinkedObject .this np.filter.pred), true, ctx)
  if (lower rest).contains "target " then
    let (restCore, exiledThisWay) : String × Bool :=
      match dropSuffixCI? rest " exiled this way" with
      | some pre => (pre, true)
      | none => (rest, false)
    if let some slotRaw := parseTargetSlot restCore then
      let slot : TargetSlot :=
        let dom0 :=
          if exiledThisWay then
            match slotRaw.domain, ctx.lastActionVar? with
            | .object _ pred, some v =>
              let flat := match pred with | .all ps => ps | p => #[p]
              .object .exile (ObjectPred.andAll (flat.push (.sameAs (.stepVar v))))
            | d, _ => d
          else
            match slotRaw.domain, ctx.lastActionVar? with
            | .object zs pred, some v =>
              let tr : ExprTransform := { onObjectPred := fun | .sameAs (.stepVar _) => .sameAs (.stepVar v) | p => p }
              .object zs (tr.mapObjectPred pred)
            | d, _ => d
        { slotRaw with domain := dom0 }
      let (idx, ctx1) := ctx.pushTargetSlot slot
      let ctx2 :=
        match slot.domain with
        | .player _ => { ctx1 with lastPlayer? := some (.target idx) }
        | _ => { ctx1 with
            lastSubject? := some (if slot.count == .exact 1 || slot.count == .upTo 1 then .target idx else .allTargets)
            lastActionVar? := none }
      return some (.noop, false, ctx2)
  return none

private def rebindManaTriggerTr : AstTransform := {
  expr := {
    onObjectPred := fun
      | .shares ch .this => .shares ch .triggerSubject
      | other => other
  }
}

@[noinline] private def parseOtherPlayerStackLeadA? (ctx : DiscourseCtx) (norm : String)
    (sl : LowerSlice) (lead : String) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  match lead with
  | "reselect" =>
    if let some rest := sl.dropPrefixLow? "reselect which player or permanent " then
      if let some objStr := (dropSuffixCI? rest " is attacking").orElse (fun _ => dropSuffixCI? rest " are attacking") then
        if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
          return some (.permanent (.reselectAttackTarget obj false), false, ctx1)
    return none
  | "add" =>
    let addNorm :=
      match sl.dropPrefixLow? "add an additional " with
      | some r => "Add " ++ r
      | none => norm
    let addLow := lower addNorm
    let (ctxAdd, pushedIdx?) : DiscourseCtx × Option Nat :=
      if addLow.contains "target opponent" then
        let (idx, c1) := ctx.pushTargetSlot { domain := .player .opponent }
        (c1, some idx)
      else if addLow.contains "target player" then
        let (idx, c1) := ctx.pushTargetSlot { domain := .player .any }
        (c1, some idx)
      else (ctx, none)
    -- Discourse-aware dynamic mana when referencing a bound step var (`Fire Lord Ozai`, `Coalition Relic`)
    if let some vStep := ctxAdd.lastActionVar? then
      if let some addTail := dropPrefixCI? addNorm "add " then
        if let some eachStr := (dropPrefixCI? addTail "one mana of any color for each ").orElse
            (fun _ => dropPrefixCI? addTail "1 mana of any color for each ") then
          let eLow := lower (cleanClause eachStr)
          if eLow.contains "counter" && (eLow.endsWith " removed this way" || eLow.endsWith " modified this way") then
            return some (.player (.addMana .you { spec := .combination .anyColor (.stepMetric .countersChanged vStep) }), false, ctxAdd)
        if let some valStr := (dropSuffixCI? addTail " mana in any combination of any color").orElse
            (fun _ => dropSuffixCI? addTail " mana in any combination of colors") then
          if let some v := parseValueWithCtx ctxAdd valStr then
            return some (.player (.addMana .you { spec := .combination .anyColor v }), false, ctxAdd)
        if let some restAmt := dropPrefixCI? addTail "an amount of " then
          if let some (symStr, valStr) := splitFirstCI? restAmt " equal to " then
            if let some ts := parseManaTypeSeq? symStr then
              if let some v := parseValueWithCtx ctxAdd valStr then
                return some (.player (.addMana .you { spec := .sequence (ts.map fun t => (t, v)) }), false, ctxAdd)
        if addTail.endsWith "}" then
          if let some (valStr, symTail) := splitLastCI? addTail " {" then
            if let some ts := parseManaTypeSeq? ("{" ++ symTail) then
              if let some v := parseValueWithCtx ctxAdd valStr then
                return some (.player (.addMana .you { spec := .sequence (ts.map fun t => (t, v)) }), false, ctxAdd)
    if let some mp0 := parseManaProductionSpec #[addNorm] ctxAdd.cardName then
      let mp1 :=
        match pushedIdx? with
        | some idx =>
          if idx > 0 then
            ({ expr := { onPlayerExpr := fun | .target 0 => .target idx | p => p } } : AstTransform).mapManaProductionSpec mp0
          else mp0
        | none => mp0
      let mp :=
        if ctxAdd.isTrigger && !ctxAdd.isSelfTrigger then
          rebindManaTriggerTr.mapManaProductionSpec mp1
        else if !ctxAdd.isTrigger && pushedIdx?.isNone then
          let slotOpt : Option Nat :=
            match ctxAdd.lastSubject? with
            | some (.target slotIdx) => some slotIdx
            | _ => ctxAdd.lastTargetSlot?
          match slotOpt with
          | some slotIdx =>
            let tr : AstTransform := {
              expr := { onObjectExpr := fun | .triggerSubject => .target slotIdx | o => o }
            }
            tr.mapManaProductionSpec mp1
          | none => mp1
        else mp1
      return some (.player (.addMana .you mp), false, ctxAdd)
    -- Discourse-aware dynamic mana (`"add an amount of {R} equal to the sacrificed creature's power"` / `"add <val> {R}"`)
    if let some addTail := dropPrefixCI? addNorm "add " then
      if let some restAmt := dropPrefixCI? addTail "an amount of " then
        if let some (symStr, valStr) := splitFirstCI? restAmt " equal to " then
          if let some ts := parseManaTypeSeq? symStr then
            if let some v := parseValueWithCtx ctxAdd valStr then
              return some (.player (.addMana .you { spec := .sequence (ts.map fun t => (t, v)) }), false, ctxAdd)
      if addTail.endsWith "}" then
        if let some (valStr, symTail) := splitLastCI? addTail " {" then
          if let some ts := parseManaTypeSeq? ("{" ++ symTail) then
            if let some v := parseValueWithCtx ctxAdd valStr then
              return some (.player (.addMana .you { spec := .sequence (ts.map fun t => (t, v)) }), false, ctxAdd)
    return none
  | "blight" =>
    if let some amtStr := sl.dropPrefixLow? "blight " then
      if let some v := parseValueWithCtx ctx amtStr then
        return some (.player (.blight .you v), true, ctx)
    return none
  | "bolster" =>
    if let some amtStr := sl.dropPrefixLow? "bolster " then
      if let some v := parseValueWithCtx ctx amtStr then
        return some (.player (.bolster .you v), true, ctx)
    return none
  | "scry" =>
    if let some nStr0 := sl.dropPrefixLow? "scry " then
      let nStr := (dropPrefixCI? nStr0 "x, where x is ").getD nStr0
      if let some v := parseValueWithCtx ctx nStr then
        return some (.player (.scry .you v), false, ctx)
    return none
  | "surveil" =>
    if let some nStr0 := sl.dropPrefixLow? "surveil " then
      let nStr := (dropPrefixCI? nStr0 "x, where x is ").getD nStr0
      if let some v := parseValueWithCtx ctx nStr then
        return some (.player (.surveil .you v), true, ctx)
    return none
  | "fateseal" =>
    if let some nStr := sl.dropPrefixLow? "fateseal " then
      if let some v := parseValueWithCtx ctx nStr then
        return some (.player (.fateseal .you v), false, ctx)
    return none
  | "discover" =>
    if sl.low == "discover again for the same value" then
      return some (.player (.discover .you .eventAmount), true, ctx)
    if let some nStr := sl.dropPrefixLow? "discover " then
      if let some v := parseValueWithCtx ctx nStr then
        return some (.player (.discover .you v), true, ctx)
    return none
  | "proliferate" =>
    if let some rest := sl.dropPrefixLow? "proliferate " then
      if let some (cntStr, tgtStr?) :=
          match splitFirstUnquotedCI? rest " times on " with
          | some (a, b) => some (a, some b)
          | none => (dropSuffixCI? rest " times").map (·, none) then
        if let some v := parseValueWithCtx ctx cntStr then
          match tgtStr? with
          | none => return some (.player (.proliferate .you v none), false, ctx)
          | some ts =>
            if let some (obj, ctx1) := parseObjWithCtx ctx ts then
              return some (.player (.proliferate .you v (some obj)), false, ctx1)
    return none
  | "time" =>
    if let some rest := sl.dropPrefixLow? "time travel " then
      let restLow := lower rest
      if restLow == "once" || restLow == "1 time" || restLow == "one time" then
        return some (.player (.timeTravel .you (.const 1)), false, ctx)
      if restLow == "twice" then
        return some (.player (.timeTravel .you (.const 2)), false, ctx)
      if let some cntStr := dropSuffixCI? rest " times" then
        if let some v := parseValueWithCtx ctx cntStr then
          return some (.player (.timeTravel .you v), false, ctx)
    return none
  | "learn" =>
    if let some rest := sl.dropPrefixLow? "learn " then
      let restLow := lower rest
      if restLow == "once" || restLow == "1 time" || restLow == "one time" then
        return some (.player (.learn .you (.const 1)), false, ctx)
      if restLow == "twice" then
        return some (.player (.learn .you (.const 2)), false, ctx)
      if let some cntStr := dropSuffixCI? rest " times" then
        if let some v := parseValueWithCtx ctx cntStr then
          return some (.player (.learn .you v), false, ctx)
    return none
  | "amass" =>
    if let some rest := sl.dropPrefixLow? "amass " then
      let aws := splitWordsRaw rest
      if haws : aws.size >= 2 then
        let subW := (dropSuffixCI? aws[0] "s").getD aws[0]
        let amtStr := String.intercalate " " (aws.extract 1 aws.size).toList
        match CardSubtype.ofOracle? subW, parseValueWithCtx ctx amtStr with
        | some sub, some amt => return some (.player (.amass .you sub amt), true, ctx)
        | _, _ => pure ()
    return none
  | "empower" =>
    if let some rest := sl.dropPrefixLow? "empower " then
      let ews := splitWordsRaw rest
      if hews : ews.size >= 2 then
        let amtStr := String.intercalate " " (ews.extract 1 ews.size).toList
        match CardSubtype.ofOracle? ews[0], parseValueWithCtx ctx amtStr with
        | some sub, some amt => return some (.player (.empowerPlaneswalker sub amt), true, ctx)
        | _, _ => pure ()
    return none
  | _ => return none

@[noinline] private def parseOtherPlayerStackLeadB? (ctx : DiscourseCtx)
    (sl : LowerSlice) (lead : String) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  match lead with
  | "look" =>
    if let some rest := sl.dropPrefixLow? "look at " then
      if let some inHand := dropPrefixCI? rest "a card at random in " then
        if let some whoRaw := dropSuffixCI? inHand " hand" then
          if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
            return some (.player (.reveal .you (.inZones (.handOf who) .anyObject) (some (.exact (.const 1))) true true), false, { ctx1 with lastPlayer? := some who })
      if let some randBody := dropSuffixCI? rest " at random" then
        if let some ofPart := (dropPrefixCI? randBody "one of ").orElse (fun _ => (dropPrefixCI? randBody "a of ").orElse (fun _ => dropPrefixCI? randBody "1 of ")) then
          if let some whoRaw := (dropPrefixCI? ofPart "card in ").orElse (fun _ => dropPrefixCI? ofPart "cards in ") |>.bind (fun r => dropSuffixCI? r " hand") then
            if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
              return some (.player (.reveal .you (.inZones (.handOf who) .anyObject) (some (.exact (.const 1))) true true), false, { ctx1 with lastPlayer? := some who })
          if let some whoRaw := dropSuffixCI? ofPart " hand" then
            if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
              return some (.player (.reveal .you (.inZones (.handOf who) .anyObject) (some (.exact (.const 1))) true true), false, { ctx1 with lastPlayer? := some who })
      if let some whoRaw := dropSuffixCI? rest " hand" then
        if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
          return some (.player (.reveal who (.inZones (.handOf who) .anyObject)), false, { ctx1 with lastPlayer? := some who })
    return none
  | "counter" =>
    if let some rest := sl.dropPrefixLow? "counter " then
      let rLow := lower rest
      if rLow == "all spells your opponents control and all abilities your opponents control" then
        return some (.stack (.counterStack (.inZones .stack (.controlledBy .opponent)) false false none true), true, ctx)
      if rLow == "that spell or ability" || rLow == "that spell or activated ability" ||
          rLow == "that ability" || rLow == "that triggered ability" then
        return some (.stack (.counterStack .triggerSubject false false none true), false, ctx)
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.stack (.counterStack obj false false), false, ctx1)
    return none
  | "copy" =>
    if let some rest00 := sl.dropPrefixLow? "copy " then
      -- `The Many Deeds of Belzenlok`: `"copy its chapter I/II/III ability"` / `"copy chapter <N> of <obj>"`
      if let some chapRest := dropPrefixCI? rest00 "chapter " then
        if let some (nStr, objStr) := splitFirstUnquotedCI? chapRest " of " then
          if let some n := nStr.trimAscii.copy.toNat? then
            if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
              return some (.stack (.copySagaChapter obj n), false, ctx1)
      if let some chapTail := dropPrefixCI? rest00 "its chapter " then
        if let some numStr := dropSuffixCI? chapTail " ability" then
          let n? : Option Nat := match lower (cleanClause numStr) with
            | "i" | "1" => some 1 | "ii" | "2" => some 2 | "iii" | "3" => some 3
            | "iv" | "4" => some 4 | "v" | "5" => some 5 | _ => none
          if let some n := n? then
            let sagaObj := ctx.lastActionVar?.map ObjectExpr.stepObjects |>.orElse (fun _ => ctx.lastSubject?) |>.getD (.target 0)
            return some (.stack (.copySagaChapter sagaObj n), false, ctx)
      let (rest0, inlineRetarget) :=
        match (dropSuffixCI? rest00 " and you may choose new targets for the copy").orElse
            (fun _ => (dropSuffixCI? rest00 " and you may choose new targets for the copies").orElse
              (fun _ => (dropSuffixCI? rest00 " and may choose new targets for the copy").orElse
                (fun _ => (dropSuffixCI? rest00 " and you may choose a new target for the copy").orElse
                  (fun _ => dropSuffixCI? rest00 " and may choose a new target for the copy")))) with
        | some b => (b, true)
        | none => (rest00, false)
      let (rest0b, addTypes) : String × Array CardType :=
        match dropSuffixCI? rest0 " in addition to its other types" with
        | some preInAdd =>
          match splitFirstUnquotedCI? preInAdd ", except the copy is " with
          | some (b, tyStr0) =>
            let tyStr := ((dropPrefixCI? tyStr0 "an ").orElse fun _ => dropPrefixCI? tyStr0 "a ") |>.getD tyStr0
            let tys := (splitWordsRaw (tyStr.replace " and " " ")).filterMap fun w => CardType.ofOracle? (lower w)
            if !tys.isEmpty then (b, tys) else (rest0, #[])
          | none => (rest0, #[])
        | none => (rest0, #[])
      let (rest, nonleg) :=
        match (dropSuffixCI? rest0b ", except the copy isn't legendary").orElse
            (fun _ => dropSuffixCI? rest0b ", except the copies aren't legendary") with
        | some b => (b, true)
        | none => (rest0b, false)
      let (objStr, copies) : String × ValueExpr :=
        match splitFirstUnquotedCI? rest " for each " with
        | some (oPart, eachPart) =>
          let eLow := lower eachPart
          let beforeItVal? : Option ValueExpr :=
            match (dropSuffixCI? eachPart " spell you've cast before it this turn").orElse
                (fun _ => (dropSuffixCI? eachPart " spell you cast before it this turn").orElse
                  (fun _ => (dropSuffixCI? eachPart " spells you've cast before it this turn").orElse
                    (fun _ => dropSuffixCI? eachPart " spells you cast before it this turn"))) with
            | some pre0 =>
              let pre := (dropPrefixCI? pre0 "other ").getD pre0
              let pLow := lower (cleanClause pre)
              if pLow == "instant and sorcery" || pLow == "instant or sorcery" then
                some (.aggregate .count .one (.filter (.spellsCastThisTurn .you true) (.any #[.hasType .instant, .hasType .sorcery])))
              else if pLow.isEmpty then
                some (.aggregate .count .one (.spellsCastThisTurn .you true))
              else
                (parseNounPhrase (pre ++ " spell")).map fun np =>
                  let spPred := match np.filter.pred with
                    | .isKind .spell => .anyObject
                    | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                    | other => other
                  let pool := if spPred == .anyObject then ObjectExpr.spellsCastThisTurn .you true
                    else .filter (.spellsCastThisTurn .you true) spPred
                  .aggregate .count .one pool
            | none =>
              if eLow == "other spell you've cast before it this turn" || eLow == "spell you've cast before it this turn" then
                some (.aggregate .count .one (.spellsCastThisTurn .you true))
              else none
          match beforeItVal?.orElse (fun _ => (parseValueWithCtx ctx ("for each " ++ eachPart)).orElse (fun _ => parseValueWithCtx ctx eachPart)) with
          | some v => (oPart, v)
          | none => (rest, .const 1)
        | none =>
          match dropSuffixCI? rest " twice" with
          | some b => (b, .const 2)
          | none =>
            match dropSuffixCI? rest " times" with
            | some b =>
              let bws := splitWordsRaw b
              if hbws : bws.size >= 2 then
                match parseCountVal? bws[bws.size - 1] with
                | some v => (String.intercalate " " (bws.extract 0 (bws.size - 1)).toList, v)
                | none => (rest, .const 1)
              else (rest, .const 1)
            | none => (rest, .const 1)
      let chooseOne := (lower objStr).startsWith "a card exiled with "
      let objLow := lower (cleanClause objStr)
      if objLow == "the next spell you cast this turn when you cast it" ||
          objLow == "the next spell you cast this turn" then
        return some (.installEffect (.createDelayedTrigger {
          pattern := .castSpell .you .anyObject
          duration := .untilEndOfTurn
          oneShot := true
          effect := { targets := .none, body := .stack (.copyStackObject .triggerSubject copies inlineRetarget none chooseOne nonleg none none false (addTypes := addTypes)) }
        }), false, ctx)
      if objLow == "the next loyalty ability you activate this turn when you activate it" ||
          objLow == "the next loyalty ability you activate this turn" then
        return some (.installEffect (.createDelayedTrigger {
          pattern := .activateAbility .you .anyObject (.loyalty 0)
          duration := .untilEndOfTurn
          oneShot := true
          effect := { targets := .none, body := .stack (.copyStackObject .triggerSubject copies inlineRetarget none chooseOne nonleg none none true (addTypes := addTypes)) }
        }), false, ctx)
      if objLow == "that spell or ability" || objLow == "that spell or activated ability" ||
          objLow == "that ability" || objLow == "that triggered ability" then
        return some (.stack (.copyStackObject .triggerSubject copies inlineRetarget none chooseOne nonleg none none true (addTypes := addTypes)), true, ctx)
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        let allowAb :=
          match obj with
          | .target idx =>
            match (ctx1.slots[idx]? : Option TargetSlot) with
            | some sl =>
              match sl.domain with
              | .stackAbility .. => true
              | .anyOf ds => ds.any fun | .stackAbility .. => true | _ => false
              | _ => false
            | none => false
          | _ => false
        return some (.stack (.copyStackObject obj copies inlineRetarget none chooseOne nonleg none none allowAb (addTypes := addTypes)), true, ctx1)
    return none
  | "flip" =>
    if sl.low == "flip a coin" then
      return some (.player (.flipCoin .you (.const 1)), true, ctx)
    if let some rest := sl.dropPrefixLow? "flip " then
      if let some cntStr := (dropSuffixCI? rest " coins").orElse (fun _ => dropSuffixCI? rest " coin") then
        if let some v := parseValueWithCtx ctx cntStr then
          return some (.player (.flipCoin .you v), true, ctx)
    return none
  | "roll" =>
    if let some dieRest := sl.dropPrefixLow? "roll " then
      let dl := lower dieRest
      let sides? : Option Nat :=
        if dl == "a d6" || dl == "a six-sided die" || dl == "a 6-sided die" then some 6
        else if dl == "a d20" || dl == "a twenty-sided die" || dl == "a 20-sided die" then some 20
        else if let some dNum := dropPrefixCI? dieRest "a d" then dNum.toNat?
        else if let some dPre := (dropPrefixCI? dieRest "a ").bind (fun r => dropSuffixCI? r "-sided die") then
          dPre.toNat?.orElse fun _ => parseNatWord? dPre
        else none
      if let some sides := sides? then
        return some (.player (.rollDie .you sides (.const 1)), true, ctx)
      if dl == "a six-sided die plus an additional six-sided die for each mana from treasures spent to activate this ability" ||
          dl == "a six-sided die plus an additional six-sided die for each mana from treasure spent to activate this ability" then
        let cnt : ValueExpr := .binary .add (.const 1) (.manaSpent .this false false (some (.literal .treasure)))
        return some (.player (.rollDie .you 6 cnt), true, ctx)
      if let some cntStr := (dropSuffixCI? dieRest " six-sided dice").orElse
          (fun _ => dropSuffixCI? dieRest " 6-sided dice") then
        if let some cnt := parseValueWithCtx ctx cntStr then
          return some (.player (.rollDie .you 6 cnt), true, ctx)
      if let some cntStr := dropSuffixCI? dieRest " d20s" then
        if let some cnt := parseValueWithCtx ctx cntStr then
          return some (.player (.rollDie .you 20 cnt), true, ctx)
    return none
  | "take" =>
    if sl.startsWithLow "take an extra turn" then
      let rule? : Option RuleModification :=
        if sl.low.contains "can't activate power-up abilities" then
          some (.player (.forbidAbilityActivation .any .powerUp))
        else none
      return some (.turn (.extraTurn .you rule?), false, ctx)
    return none
  | "clash" =>
    if let some oppStr := sl.dropPrefixLow? "clash with " then
      if lower oppStr == "an opponent" then
        return some (.player (.clash .you (.chosenBy .you (.exact 1) .opponent)), true, ctx)
      if let some (opp, ctx1) := parsePlayerWithCtx ctx oppStr then
        return some (.player (.clash .you opp), true, ctx1)
    return none
  | "airbend" =>
    if let some rest := sl.dropPrefixLow? "airbend " then
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.player (.airbend obj), true, { ctx1 with lastSubject? := some obj })
    return none
  | "earthbend" =>
    if let some rest := sl.dropPrefixLow? "earthbend " then
      if let some amt := parseValueWithCtx ctx rest then
        let (idx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .land, .controlledBy .you])
          count := .exact 1
        }
        return some (.permanent (.earthbend (.target idx) amt), true, { ctx1 with lastSubject? := some (.target idx) })
    return none
  | "get" =>
    if let some tail := sl.dropPrefixLow? "get " then
      let tLow := lower (tail.trimAscii.copy)
      if tLow.startsWith "{e}" && tLow.endsWith "{e}" && tLow.length % 3 == 0 &&
          tLow.length ≥ 3 && String.join (List.replicate (tLow.length / 3) "{e}") == tLow then
        return some (.player (.giveCounters .you .energy (.const (Int.ofNat (tLow.length / 3)))), false, ctx)
      if let some (k, amt) := parseCounterSpec? tail then
        return some (.player (.giveCounters .you k amt), false, ctx)
    return none
  | _ => return none

@[noinline] private def parseOtherPlayerStackLead? (ctx : DiscourseCtx) (norm : String)
    (sl : LowerSlice) (lead : String) : Option (Instruction × Bool × DiscourseCtx) :=
  (parseOtherPlayerStackLeadA? ctx norm sl lead).orElse fun _ =>
  parseOtherPlayerStackLeadB? ctx sl lead

/-- Lead-verb dispatcher for `"reselect"`, `"add"`, `"draw"`, `"scry"`, `"surveil"`,
`"discover"`, `"proliferate"`, `"amass"`, `"empower"`, `"look"`, `"counter"`,
`"copy"`, `"choose"`, and `"take"` clauses. -/
def parsePlayerStackTurnLead? (ctx : DiscourseCtx) (norm : String) (sl : LowerSlice)
    (lead : String) : Option (Instruction × Bool × DiscourseCtx) :=
  match lead with
  | "draw" => parseDrawLead? ctx sl
  | "choose" => parseChooseLead? ctx sl
  | _ => parseOtherPlayerStackLead? ctx norm sl lead

@[noinline] private def parseSubjectPlayerProtLifeRevealA? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some (whoStr, tail) := (sl.splitFirstLow? " has protection from ").orElse
      (fun _ => (sl.splitFirstLow? " gains protection from ").orElse
        (fun _ => sl.splitFirstLow? " gain protection from ")) then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      let ctx1p := { ctx1 with lastPlayer? := some who }
      let (qStr, dur?) := peelTrailingDuration tail (some ctx1p)
      if let some q := parseProtectionQuality? qStr then
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.protectionFrom { relation := .anyPlayer, pred := .matchesExpr who } q))), false, ctx1p)
  if let some (whoStr, tail) := (sl.splitFirstLow? "'s life total can't change").orElse
      (fun _ => sl.splitFirstLow? " life total can't change") then
    let tailClean := tail.trimAscii.copy
    let (core, dur?) := peelTrailingDuration ("x " ++ tailClean) (some ctx)
    if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoStr then
      let nextTurnDur? : Option DurationExpr :=
        match dropPrefixCI? tailClean "until " with
        | some r =>
          match dropSuffixCI? r " next turn" with
          | some wS =>
            match parsePossessivePlayerWithCtx ctx1 wS with
            | some (p, _) => some (.untilNextTurnOf p)
            | none => none
          | none => none
        | none => none
      if let some dur := nextTurnDur? then
        return some (.installEffect (.applyRule dur (.player (.lifeTotalCantChange { relation := .anyPlayer, pred := .matchesExpr who }))), false, ctx1)
      if tailClean.isEmpty || cleanClause core == "x" then
        return some (.installEffect (.applyRule (dur?.getD .untilEndOfTurn) (.player (.lifeTotalCantChange { relation := .anyPlayer, pred := .matchesExpr who }))), false, ctx1)
  if let some (whoStr, tail) := (sl.splitFirstLow? " reveals ").orElse (fun _ => sl.splitFirstLow? " reveal ") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      let ctxR := { ctx1 with lastPlayer? := some who }
      let tLow := lower tail
      if tLow == "their hand" || tLow == "his or her hand" then
        return some (.player (.reveal who (.inZones (.handOf who) .anyObject)), false, ctxR)
      if let some eqPart := dropPrefixCI? tail "a number of cards from their hand equal to " then
        if let some cnt := parseValueWithCtx ctxR eqPart then
          return some (.player (.reveal who (.inZones (.handOf who) .anyObject) (some (.exact cnt))), true, ctxR)
      if let some (obj, ctx2) := parseObjWithCtx ctxR tail then
        return some (.player (.reveal who obj), true, { ctx2 with lastPlayer? := some who })
  return none

@[noinline] private def parseSubjectPlayerDrawDiscardMill? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some (whoStr, tail) := (sl.splitFirstLow? " each draw ").orElse
      (fun _ => (sl.splitFirstLow? " each draws ").orElse
        (fun _ => (sl.splitFirstLow? " draws ").orElse (fun _ => sl.splitFirstLow? " draw "))) then
    if lower tail == "an additional card" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        return some (.player (.drawCards who (.const 1)), false, ctx1)
    if let some upRest := dropPrefixCI? tail "up to " then
      if let some nStr := (dropSuffixCI? upRest " cards").orElse (fun _ => dropSuffixCI? upRest " card") then
        if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
          if let some v := parseValueWithCtx ctx1 nStr then
            return some (.player (.drawCards who v true), true, { ctx1 with lastPlayer? := some who })
    if let some (cnt1Str, addStr) := (splitFirstUnquotedCI? tail " cards plus ").orElse
        (fun _ => splitFirstUnquotedCI? tail " card plus ") then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        let ctxW := { ctx1 with lastPlayer? := some who }
        match parseValueWithCtx ctxW cnt1Str, parseValueWithCtx ctxW addStr with
        | some v1, some v2 =>
          return some (.player (.drawCards who (.binary .add v1 v2)), true, ctxW)
        | _, _ => pure ()
    if let some eqStr := dropPrefixCI? tail "cards equal to " then
      if lower (cleanClause whoStr) == "each player" &&
          ((lower eqStr).contains " they " || (lower eqStr).contains " that player ") then
        let (vP, ctx1) := ctx.allocLoopVar
        let ctxW := { ctx1 with lastPlayer? := some (.stepPlayers vP) }
        if let some v := parseValueWithCtx ctxW eqStr then
          return some (.forEach (.eachPlayer .any) vP (.player (.drawCards (.stepPlayers vP) v)), true, ctxW)
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        let ctxW := { ctx1 with lastPlayer? := some who }
        if let some v := parseValueWithCtx ctxW eqStr then
          return some (.player (.drawCards who v), true, ctxW)
    if let some nStr := (dropSuffixCI? tail " cards").orElse (fun _ => dropSuffixCI? tail " card") then
      if let some otherStr := dropPrefixCI? whoStr "you and " then
        if let some (other, ctx1) := parsePlayerWithCtx ctx otherStr then
          if let some v := parseValueWithCtx ctx1 nStr then
            return some (.seq #[.player (.drawCards .you v), .player (.drawCards other v)], true, ctx1)
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        let ctxW := { ctx1 with lastPlayer? := some who }
        if let some v := parseValueWithCtx ctxW nStr then
          return some (.player (.drawCards who v), true, ctxW)
  if let some (whoStr, tail) := (sl.splitFirstLow? " gets ").orElse (fun _ => sl.splitFirstLow? " get ") then
    let tLow := lower (tail.trimAscii.copy)
    if tLow.contains "{e}" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        let ctxW := { ctx1 with lastPlayer? := some who }
        let parseEnergyCount? (s : String) : Option ValueExpr :=
          let slE := lower (s.trimAscii.copy)
          if slE == "that many {e}" || slE == "that much {e}" then some .eventAmount
          else if slE.startsWith "{e}" && slE.endsWith "{e}" && slE.length % 3 == 0 &&
              slE.length ≥ 3 && String.join (List.replicate (slE.length / 3) "{e}") == slE then
            some (.const (Int.ofNat (slE.length / 3)))
          else match dropSuffixCI? (s.trimAscii.copy) " {e}" with
            | some pre => (parseNatWord? pre).map (fun n => .const (Int.ofNat n)) |>.orElse fun _ => parseValueWithCtx ctxW pre
            | none => none
        if let some eqStr := dropPrefixCI? (tail.trimAscii.copy) "an amount of {e} equal to " then
          if let some v := parseValueWithCtx ctxW eqStr then
            return some (.player (.giveCounters who .energy v), false, ctxW)
        if let some (ePart, eachPart) := splitFirstUnquotedCI? tail " for each " then
          if let some baseAmt := parseEnergyCount? ePart then
            if let some mult := (parseValueWithCtx ctxW ("for each " ++ eachPart)).orElse (fun _ => parseValueWithCtx ctxW eachPart) then
              let total := if baseAmt == .const 1 then mult else .binary .mul baseAmt mult
              return some (.player (.giveCounters who .energy total), false, ctxW)
        if let some amt := parseEnergyCount? tail then
          return some (.player (.giveCounters who .energy amt), false, ctxW)
    if tLow.contains "counter" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        let tLow := lower tail
        if tLow == "a number of poison counters equal to the difference" then
          if let some cap := ctx1.diffThreshold? then
            return some (.player (.giveCounters who .poison (.binary .sub (.const cap) (.playerMetric .poisonCounters who))), false, { ctx1 with lastPlayer? := some who })
        if let some afterNum := dropPrefixCI? tail "a number of " then
          if let some (kStr, valStr) := splitFirstUnquotedCI? afterNum " counters equal to " then
            let kWords := (splitWordsRaw kStr).toList.map lower
            if let some (k, consumed) := CounterKind.ofPrefix kWords then
              if consumed == kWords.length then
                if let some v := parseValueWithCtx ctx1 valStr then
                  return some (.player (.giveCounters who k v), false, { ctx1 with lastPlayer? := some who })
        if let some preRnd := (dropSuffixCI? tail ", rounded up").orElse (fun _ => dropSuffixCI? tail ", rounded down") then
          let isUp := (lower tail).endsWith ", rounded up"
          if let some afterHalf := dropPrefixCI? preRnd "half " then
            if let some preCtrs := (dropSuffixCI? afterHalf " counters").orElse (fun _ => dropSuffixCI? afterHalf " counter") then
              let ws := splitWordsRaw preCtrs
              for kLen in #[2, 1] do
                if ws.size > kLen then
                  let kWords := (ws.extract (ws.size - kLen) ws.size).toList.map lower
                  if let some (k, consumed) := CounterKind.ofPrefix kWords then
                    if consumed == kLen then
                      let valStr := String.intercalate " " (ws.extract 0 (ws.size - kLen)).toList
                      if let some v := parseValueWithCtx ctx1 valStr then
                        let divOp : ArithOp := if isUp then .divCeil else .divFloor
                        return some (.player (.giveCounters who k (.binary divOp v (.const 2))), false, { ctx1 with lastPlayer? := some who })
        if let some (ctrPart, eachPart) := splitFirstUnquotedCI? tail " for each " then
          if let some (k, baseAmt) := parseCounterSpec? ctrPart then
            if let some mult := (parseValueWithCtx ctx1 ("for each " ++ eachPart)).orElse (fun _ => parseValueWithCtx ctx1 eachPart) then
              let total := if baseAmt == .const 1 then mult else .binary .mul baseAmt mult
              return some (.player (.giveCounters who k total), false, { ctx1 with lastPlayer? := some who })
        if let some (k, amt) := parseCounterSpec? tail then
          return some (.player (.giveCounters who k amt), false, { ctx1 with lastPlayer? := some who })
        if let some preCtrs := (dropSuffixCI? tail " counters").orElse (fun _ => dropSuffixCI? tail " counter") then
          let ws := splitWordsRaw preCtrs
          for kLen in #[2, 1] do
            if ws.size > kLen then
              let kWords := (ws.extract (ws.size - kLen) ws.size).toList.map lower
              if let some (k, consumed) := CounterKind.ofPrefix kWords then
                if consumed == kLen then
                  let valStr := String.intercalate " " (ws.extract 0 (ws.size - kLen)).toList
                  if let some v := parseValueWithCtx ctx1 valStr then
                    return some (.player (.giveCounters who k v), false, { ctx1 with lastPlayer? := some who })
  if let some (whoStr, tail) := (sl.splitFirstLow? " each discard ").orElse
      (fun _ => (sl.splitFirstLow? " each discards ").orElse
        (fun _ => (sl.splitFirstLow? " discards ").orElse (fun _ => sl.splitFirstLow? " discard "))) then
    if lower whoStr != "you" then
      -- `Kozilek, Compleated`: `"each opponent with more than N cards in hand discards cards equal to the difference"`
      if lower (cleanClause tail) == "cards equal to the difference" then
        if let some moreRest := dropPrefixCI? whoStr "each opponent with more than " then
          if let some nStr := (dropSuffixCI? moreRest " cards in hand").orElse (fun _ => dropSuffixCI? moreRest " cards in their hand") then
            if let some n := parseNatWord? nStr then
              let (v, ctx2) := ctx.allocLoopVar
              let diffVal : ValueExpr := .binary .sub (.playerMetric .handSize (.stepPlayers v)) (.const (Int.ofNat n))
              let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := .exact diffVal }
              let body := Instruction.moveZone (.inZones (.handOf (.stepPlayers v)) .anyObject) .graveyard .discard { choice? := some ch }
              return some (.forEach (.eachPlayer { relation := .opponent, pred := .metric .handSize .gt (.const (Int.ofNat n)) }) v body, true, ctx2)
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        let tLow := lower tail
        if tLow == "their hand" || tLow == "his or her hand" then
          return some (.moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard {}, true, ctx1)
        if tLow == "half the cards in their hand, rounded up" || tLow == "half the cards in his or her hand, rounded up" then
          let cnt := ValueExpr.binary .divCeil (.playerMetric .handSize who) (.const 2)
          let ch : MoveChoiceSpec := { chooser := .player who, count := .exact cnt }
          return some (.moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard { choice? := some ch }, true, { ctx1 with lastPlayer? := some who })
        if tLow == "half the cards in their hand, rounded down" || tLow == "half the cards in his or her hand, rounded down" then
          let cnt := ValueExpr.binary .divFloor (.playerMetric .handSize who) (.const 2)
          let ch : MoveChoiceSpec := { chooser := .player who, count := .exact cnt }
          return some (.moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard { choice? := some ch }, true, { ctx1 with lastPlayer? := some who })
        let (t1, atRand) := match dropSuffixCI? tail " at random" with | some a => (a, true) | none => (tail, false)
        if lower t1 == "any number of cards" || lower t1 == "any number of card" then
          match who with
          | .matching rel pred =>
            let (v, ctx2) := ctx1.allocVar
            let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := .anyNumber, atRandom := atRand }
            let body := Instruction.moveZone (.inZones (.handOf (.stepPlayers v)) .anyObject) .graveyard .discard { choice? := some ch }
            return some (.forEach (.eachPlayer { relation := rel, pred }) v body, true, ctx2)
          | _ =>
            let ch : MoveChoiceSpec := { chooser := .player who, count := .anyNumber, atRandom := atRand }
            return some (.moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard { choice? := some ch }, true, ctx1)
        if lower t1 == "cards equal to the difference" then
          if let some (.matching rel (.metric .handSize .gt (.const n))) := some who then
            let (v, ctx2) := ctx1.allocLoopVar
            let diffVal : ValueExpr := .binary .sub (.playerMetric .handSize (.stepPlayers v)) (.const n)
            let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := .exact diffVal, atRandom := atRand }
            let body := Instruction.moveZone (.inZones (.handOf (.stepPlayers v)) .anyObject) .graveyard .discard { choice? := some ch }
            return some (.forEach (.eachPlayer { relation := rel, pred := .metric .handSize .gt (.const n) }) v body, true, ctx2)
        if let some eachStr := (dropPrefixCI? t1 "a card for each ").orElse (fun _ => dropPrefixCI? t1 "one card for each ") then
          if let some val := (parseValueWithCtx ctx1 ("for each " ++ eachStr)).orElse (fun _ => parseValueWithCtx ctx1 eachStr) then
            match who with
            | .matching rel pred =>
              let (v, ctx2) := ctx1.allocLoopVar
              let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := .exact val, atRandom := atRand }
              let body := Instruction.moveZone (.inZones (.handOf (.stepPlayers v)) .anyObject) .graveyard .discard { choice? := some ch }
              return some (.forEach (.eachPlayer { relation := rel, pred }) v body, true, ctx2)
            | _ =>
              let ch : MoveChoiceSpec := { chooser := .player who, count := .exact val, atRandom := atRand }
              return some (.moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard { choice? := some ch }, true, ctx1)
        if let some nStr := (dropSuffixCI? t1 " cards").orElse (fun _ => dropSuffixCI? t1 " card") then
          if let some val := parseValueWithCtx ctx1 nStr then
            match who with
            | .matching rel pred =>
              let (v, ctx2) := ctx1.allocVar
              let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := .exact val, atRandom := atRand }
              let body := Instruction.moveZone (.inZones (.handOf (.stepPlayers v)) .anyObject) .graveyard .discard { choice? := some ch }
              return some (.forEach (.eachPlayer { relation := rel, pred }) v body, true, ctx2)
            | _ =>
              let ch : MoveChoiceSpec := { chooser := .player who, count := .exact val, atRandom := atRand }
              return some (.moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard { choice? := some ch }, true, ctx1)
  if let some (whoStr, tail) := (sl.splitFirstLow? " each mill ").orElse
      (fun _ => (sl.splitFirstLow? " mills ").orElse (fun _ => sl.splitFirstLow? " mill ")) then
    let tLow := lower (cleanClause tail)
    if tLow == "half their library, rounded down" || tLow == "half his or her library, rounded down" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        return some (Instruction.mill (.binary .divFloor (.playerMetric .librarySize who) (.const 2)) who, true, { ctx1 with lastPlayer? := some who })
    if tLow == "half their library, rounded up" || tLow == "half his or her library, rounded up" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        return some (Instruction.mill (.binary .divCeil (.playerMetric .librarySize who) (.const 2)) who, true, { ctx1 with lastPlayer? := some who })
    if let some eqStr := dropPrefixCI? tail "cards equal to " then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if (sl.splitFirstLow? " each mill ").isSome &&
            (match who with | .target _ | .matching _ _ => true | _ => false) then
          let (vLoop, ctx2) := ctx1.allocLoopVar
          if let some v := parseValueWithCtx { ctx2 with lastPlayer? := some (.stepPlayers vLoop) } eqStr then
            let pf : PlayerFilter :=
              match who with
              | .matching rel pred => { relation := rel, pred }
              | _ => { relation := .anyPlayer, pred := .matchesExpr who }
            return some (.forEach (.eachPlayer pf) vLoop (Instruction.mill v (.stepPlayers vLoop)), true, { ctx2 with lastPlayer? := some who })
        if let some v := parseValueWithCtx { ctx1 with lastPlayer? := some who } eqStr then
          return some (Instruction.mill v who, true, { ctx1 with lastPlayer? := some who })
    if let some eachStr := (dropPrefixCI? tail "a card for each ").orElse (fun _ => dropPrefixCI? tail "one card for each ") then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        let mult? : Option ValueExpr :=
          (parseValueWithCtx ctx1 ("for each " ++ eachStr)).orElse fun _ =>
          ((parseNounPhrase eachStr).map fun np =>
            ValueExpr.aggregate .count .one (.inZones np.filter.zones np.filter.pred)).orElse fun _ =>
          parseValueWithCtx ctx1 eachStr
        if let some v := mult? then
          return some (Instruction.mill v who, true, { ctx1 with lastPlayer? := some who })
    if let some nStr := (dropSuffixCI? tail " cards").orElse (fun _ => dropSuffixCI? tail " card") then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some v := parseValueWithCtx ctx1 nStr then
          return some (Instruction.mill v who, true, ctx1)
  return none

@[noinline] private def parseSubjectPlayerProtLifeReveal? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) :=
  (parseSubjectPlayerProtLifeRevealA? ctx sl).orElse fun _ =>
  parseSubjectPlayerDrawDiscardMill? ctx sl

@[noinline] private def parseSubjectPlayerLose? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let some (whoStr, tail) := (sl.splitFirstLow? " each lose ").orElse
      (fun _ => (sl.splitFirstLow? " each loses ").orElse
        (fun _ => (sl.splitFirstLow? " also loses ").orElse
          (fun _ => (sl.splitFirstLow? " also lose ").orElse
            (fun _ => (sl.splitFirstLow? " loses ").orElse (fun _ => sl.splitFirstLow? " lose "))))) | return none
  let tClean := cleanClause tail
  let tCleanLow := lower tClean
  if tCleanLow == "the game" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.player (.setStatus who .loseGame), false, ctx1)
  if tCleanLow == "all unspent mana" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.player (.emptyManaPool who none), false, ctx1)
  if let some afterMana :=
      (dropPrefixCI? tClean "all unspent mana and ").orElse
        (fun _ => dropPrefixCI? tClean "all unspent mana, and ") then
    let afterLow := lower afterMana
    if afterLow == "add the mana lost this way" || afterLow == "adds the mana lost this way" ||
        afterLow == "add all mana lost this way" || afterLow == "adds all mana lost this way" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        return some (.player (.emptyManaPool who (some who)), false,
          { ctx1 with lastPlayer? := some who })
    else if let some toStr :=
        (dropSuffixCI? afterMana " add the mana lost this way").orElse
          (fun _ => (dropSuffixCI? afterMana " adds the mana lost this way").orElse
            (fun _ => (dropSuffixCI? afterMana " add all mana lost this way").orElse
              (fun _ => dropSuffixCI? afterMana " adds all mana lost this way"))) then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        let ctxForTo := { ctx1 with lastPlayer? := some who }
        if let some (toWho, ctx2) := parsePlayerWithCtx ctxForTo toStr then
          return some (.player (.emptyManaPool who (some toWho)), false, ctx2)
  if tCleanLow == "all counters" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.player (.removeCounters who none), false, ctx1)
  if let some allRest := dropPrefixCI? tCleanLow "all " then
    if let some kCore := (dropSuffixCI? allRest " counters").orElse (fun _ => dropSuffixCI? allRest " counter") then
      let kWords := (splitWordsRaw kCore).toList.map lower
      if let some (k, consumed) := CounterKind.ofPrefix kWords then
        if consumed == kWords.length then
          if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
            return some (.player (.removeCounters who (some k)), false, ctx1)
  if let some (lifePart, eachPart) := splitFirstUnquotedCI? tail " life for each " then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some baseV := parseValueWithCtx ctx1 lifePart then
        match who with
        | .matching rel pred =>
          let eLow := lower eachPart
          if eLow.contains "their " || eLow.contains "that player" || eLow.contains "they " then
            let (v, ctx2) := ctx1.allocVar
            let ctxForVal := { ctx2 with lastPlayer? := some (.stepPlayers v) }
            let mult? : Option ValueExpr :=
              match parseObjWithCtx ctxForVal eachPart with
              | some (obj, _) => some (ValueExpr.aggregate .count .one obj)
              | none => parseValueWithCtx ctxForVal eachPart
            if let some mult := mult? then
              let amt := if baseV == .const 1 then mult else .binary .mul baseV mult
              return some (.forEach (.eachPlayer { relation := rel, pred }) v (.life (.lose (.stepPlayers v) amt)), true, ctx2)
        | _ => pure ()
        let mult :=
          match dropPrefixCI? eachPart "card type among " with
          | some ctObjStr =>
            match parseObjWithCtx ctx1 ctObjStr with
            | some (obj, _) => ValueExpr.cardTypeCount obj
            | none => .const 1
          | none =>
            match parseObjWithCtx ctx1 eachPart with
            | some (obj, _) => ValueExpr.aggregate .count .one obj
            | none =>
              if let some np := parseNounPhrase eachPart then
                ValueExpr.aggregate .count .one (.inZones np.filter.zones np.filter.pred)
              else (parseValueWithCtx ctx1 ("for each " ++ eachPart)).orElse
                (fun _ => parseValueWithCtx ctx1 eachPart) |>.getD (.const 1)
        let amt := if baseV == .const 1 then mult else .binary .mul baseV mult
        return some (.life (.lose who amt), true, ctx1)
  if let some eqPart := dropPrefixCI? tail "life equal to " then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      match who with
      | .matching rel pred =>
        let eqLow := (lower eqPart).replace " on them" ""
        if eqLow.contains "that player" || eqLow.contains "they " || eqLow.contains "their " ||
            eqLow.endsWith " them" || eqLow.contains " them " then
          let (v, ctx2) := ctx1.allocVar
          let ctxForVal := { ctx2 with lastPlayer? := some (.stepPlayers v) }
          if let some val := parseValueWithCtx ctxForVal eqPart then
            return some (.forEach (.eachPlayer { relation := rel, pred }) v (.life (.lose (.stepPlayers v) val)), true, ctx2)
      | _ => pure ()
      let ctxForVal := { ctx1 with lastPlayer? := some who }
      if let some v := parseValueWithCtx ctxForVal eqPart then
        return some (.life (.lose who v), true, ctx1)
  if lower (cleanClause tail) == "half their life, rounded up" ||
      lower (cleanClause tail) == "half his or her life, rounded up" ||
      lower (cleanClause tail) == "half their life total, rounded up" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.life (.lose who (.binary .divCeil (.playerMetric .life who) (.const 2))), true, { ctx1 with lastPlayer? := some who })
  if lower (cleanClause tail) == "half their life, rounded down" ||
      lower (cleanClause tail) == "half his or her life, rounded down" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.life (.lose who (.binary .divFloor (.playerMetric .life who) (.const 2))), true, { ctx1 with lastPlayer? := some who })
  if lower (cleanClause tail) == "a third of their life, rounded up" ||
      lower (cleanClause tail) == "a third of their life total, rounded up" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.life (.lose who (.binary .divCeil (.playerMetric .life who) (.const 3))), true, { ctx1 with lastPlayer? := some who })
  if lower (cleanClause tail) == "a third of their life, rounded down" ||
      lower (cleanClause tail) == "a third of their life total, rounded down" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.life (.lose who (.binary .divFloor (.playerMetric .life who) (.const 3))), true, { ctx1 with lastPlayer? := some who })
  if let some nStr := dropSuffixCI? tail " life" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some v := parseValueWithCtx ctx1 nStr then
        return some (.life (.lose who v), true, ctx1)
  return none

@[noinline] private def parseSubjectPlayerGainLoseCreate? (qp : QuotedAbilityParsers)
    (ctx : DiscourseCtx) (sl : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some (whoStr, tail) := sl.splitFirstLow? " gets " then
    if let some emb := parseEmblemSpec? qp tail then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        return some (.create (.emblem who emb), false, { ctx1 with lastPlayer? := some who })
  if let some (whoStr, tail) := sl.splitFirstLow? " gains " then
    if let some ctrlRest := dropPrefixCI? tail "control of " then
      let (objStr, dur?) := peelTrailingDuration ctrlRest (some ctx)
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some (obj, ctx2) := parseObjWithCtx ctx1 objStr then
          return some (.installEffect (.applyContinuous (dur?.getD .indefinite) obj (.gainControl who)), true, { ctx2 with lastSubject? := some obj, lastActionWasControl := true })
    if let some eqPart := dropPrefixCI? tail "life equal to " then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some v := parseValueWithCtx ctx1 eqPart then
          return some (.life (.gain who v), true, ctx1)
    if let some (amtStr, eachStr) := splitFirstUnquotedCI? tail " life for each " then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some baseV := parseValueWithCtx ctx1 amtStr then
          if let some eachV := (parseValueWithCtx ctx1 ("for each " ++ eachStr)).orElse
              (fun _ => (parseValueWithCtx ctx1 ("the number of " ++ eachStr)).orElse
                (fun _ => parseValueWithCtx ctx1 eachStr)) then
            let total := if baseV == .const 1 then eachV else .binary .mul baseV eachV
            return some (.life (.gain who total), true, { ctx1 with lastPlayer? := some who })
    if let some nStr := dropSuffixCI? tail " life" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some v := parseValueWithCtx ctx1 nStr then
          return some (.life (.gain who v), true, ctx1)
  if let some res := parseSubjectPlayerLose? ctx sl then
    return some res
  if let some (whoStr, tail0) := (sl.splitFirstLow? " adds an additional ").orElse
      (fun _ => (sl.splitFirstLow? " adds ").orElse
        (fun _ => (sl.splitFirstLow? " add an additional ").orElse
          (fun _ => sl.splitFirstLow? " add "))) then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      -- `Radiant Lotus`: `"Target player adds three mana of the chosen color for each artifact sacrificed this way"`
      if let some (amtStr, afterMana) := splitFirstUnquotedCI? tail0 " mana of the chosen color for each " then
        if (lower afterMana).endsWith " sacrificed this way" then
          if let some n := parseNatWord? amtStr then
            let vCol := ctx1.lastActionVar?.getD ⟨0⟩
            let amtExpr : ValueExpr :=
              if n == 1 then .aggregate .count .one .costPaidObjects
              else .binary .mul (.const (Int.ofNat n)) (.aggregate .count .one .costPaidObjects)
            return some (.player (.addMana who { spec := .oneOf (.chosenColorFromStep vCol) amtExpr }), false, ctx1)
      if let some mp0 := parseManaProductionSpec #["Add " ++ tail0] ctx.cardName then
        let mp :=
          if ctx.isTrigger && !ctx.isSelfTrigger then
            rebindManaTriggerTr.mapManaProductionSpec mp0
          else mp0
        return some (.player (.addMana who mp), false, ctx1)
      if tail0.endsWith "}" then
        if let some (valStr, symTail) := splitLastCI? tail0 " {" then
          if let some ts := parseManaTypeSeq? ("{" ++ symTail) then
            if let some v := parseValueWithCtx ctx1 valStr then
              return some (.player (.addMana who { spec := .sequence (ts.map fun t => (t, v)) }), false, ctx1)
  -- `Kwain, Itinerant Meddler`: `"Each player may draw a card, then each player who drew a card this way gains 1 life"`
  if let some kwRest := sl.dropPrefixLow? "each player may draw " then
    if let some (drawPart, gainPart) := splitFirstUnquotedCI? kwRest ", then each player who drew a card this way gains " then
      if let some lifeStr := dropSuffixCI? gainPart " life" then
        let dc? : Option Nat :=
          let dl := lower (cleanClause drawPart)
          if dl == "a card" || dl == "one card" then some 1
          else (dropSuffixCI? drawPart " cards").bind parseNatWord?
        match dc?, parseNatWord? lifeStr with
        | some dc, some lifeN =>
          return some (.player (.eachPlayerMayDrawThenGainLife dc lifeN), false, ctx)
        | _, _ => pure ()
  if let some (whoStr, tail) := (sl.splitFirstLow? " each create ").orElse
      (fun _ => (sl.splitFirstLow? " creates ").orElse (fun _ => sl.splitFirstLow? " create ")) then
    if let some otherStr := dropPrefixCI? whoStr "you and " then
      if let some (other, ctx1) := parsePlayerWithCtx ctx otherStr then
        if let some (spec, mods, ctx2) := parseTokenDesc? qp ctx1 tail parseObjWithCtx then
          return some (.seq #[.create (.tokens .you (.const 1) spec mods), .create (.tokens other (.const 1) spec mods)], true, ctx2)
        let tws := splitWordsRaw tail
        if htws : tws.size >= 2 then
          if let some cnt := parseCountVal? tws[0] then
            let descStr := String.intercalate " " (tws.extract 1 tws.size).toList
            if let some (spec, mods, ctx2) := parseTokenDesc? qp ctx1 descStr parseObjWithCtx then
              return some (.seq #[.create (.tokens .you cnt spec mods), .create (.tokens other cnt spec mods)], true, ctx2)
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some numRest := dropPrefixCI? tail "a number of " then
        if let some (tokPart, valPart) := splitFirstUnquotedCI? numRest " equal to " then
          if let some (spec, mods, ctx2) := parseTokenDesc? qp ctx1 tokPart parseObjWithCtx then
            if let some cnt := parseValueWithCtx ctx2 valPart then
              return some (.create (.tokens who cnt spec mods), true, ctx2)
      if let some (tokPart0, eachPart) := splitFirstUnquotedCI? tail " for each " then
        let (baseCnt, tokPart) : ValueExpr × String :=
          let tws := splitWordsRaw tokPart0
          if htws : tws.size >= 2 then
            match parseCountVal? tws[0] with
            | some c => (c, String.intercalate " " (tws.extract 1 tws.size).toList)
            | none => (.const 1, tokPart0)
          else (.const 1, tokPart0)
        if let some (spec, mods, ctx2) := parseTokenDesc? qp ctx1 tokPart parseObjWithCtx then
          if let some cnt := (parseValueWithCtx ctx2 ("for each " ++ eachPart)).orElse (fun _ => parseValueWithCtx ctx2 eachPart) then
            let fullCnt := if baseCnt == .const 1 then cnt else .binary .mul baseCnt cnt
            return some (.create (.tokens who fullCnt spec mods), true, ctx2)
      if let some (spec, mods, ctx2) := parseTokenDesc? qp ctx1 tail parseObjWithCtx then
        return some (.create (.tokens who (.const 1) spec mods), true, ctx2)
      let tws := splitWordsRaw tail
      if htws : tws.size >= 2 then
        if let some cnt := parseCountVal? tws[0] then
          let descStr := String.intercalate " " (tws.extract 1 tws.size).toList
          if let some (spec, mods, ctx2) := parseTokenDesc? qp ctx1 descStr parseObjWithCtx then
            return some (.create (.tokens who cnt spec mods), true, ctx2)
  return none

@[noinline] private def parseSubjectPlayerSac? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let some (whoStr, tail0) := (sl.splitFirstLow? " sacrifices ").orElse
      (fun _ => sl.splitFirstLow? " sacrifice ") | return none
  if lower whoStr == "you" then return none
  let tail := (dropSuffixCI? tail0 " of their choice").getD tail0
  if let some objStr := dropSuffixCI? whoStr "'s controller" then
    let tl := lower tail
    if tl == "it" || tl == "them" || tl == "that creature" || tl == "that permanent" then
      if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
        return some (.moveZone obj .graveyard .sacrifice {}, true,
          { ctx1 with lastSubject? := some obj, lastPlayer? := some (.controllerOf obj) })
  if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
    if let some (sacHead0, eachStr) := splitFirstUnquotedCI? tail " for each " then
      let sacHead := (dropSuffixCI? sacHead0 " of their choice").getD sacHead0
      let sacClean := ((dropPrefixCI? sacHead "an ").orElse fun _ => (dropPrefixCI? sacHead "a ").orElse fun _ => dropPrefixCI? sacHead "one ") |>.getD sacHead
      if let some np := parseNounPhrase sacClean then
        if let some val := (parseValueWithCtx ctx1 ("for each " ++ eachStr)).orElse (fun _ => parseValueWithCtx ctx1 eachStr) then
          let stripCtrl : ObjectPred → ObjectPred
            | .controlledBy _ => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter fun | .controlledBy _ => false | _ => true)
            | other => other
          let basePred := stripCtrl np.filter.pred
          match who with
          | .matching rel pred =>
            let (v, ctx2) := ctx1.allocLoopVar
            let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v) }])
            let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := .exact val }
            return some (.forEach (.eachPlayer { relation := rel, pred }) v (.moveZone pool .graveyard .sacrifice { choice? := some ch }), true, ctx2)
          | _ =>
            let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }])
            let ch : MoveChoiceSpec := { chooser := .player who, count := .exact val }
            return some (.moveZone pool .graveyard .sacrifice { choice? := some ch }, true, ctx1)
    if let some halfRest := dropPrefixCI? tail "half the " then
      let (halfCore, roundUp) :=
        match dropSuffixCI? halfRest ", rounded up" with
        | some pre => (pre, true)
        | none =>
          match dropSuffixCI? halfRest ", rounded down" with
          | some pre => (pre, false)
          | none => (halfRest, false)
      let halfClean := (dropSuffixCI? halfCore " of their choice").getD halfCore
      let halfClean := (dropSuffixCI? halfClean " they control").getD halfClean
      if let some np := parseNounPhrase halfClean then
        let stripCtrl : ObjectPred → ObjectPred
          | .controlledBy _ => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter fun | .controlledBy _ => false | _ => true)
          | other => other
        let basePred := stripCtrl np.filter.pred
        let mkHalf (pool : ObjectExpr) : ValueExpr :=
          if roundUp then .binary .divCeil (.aggregate .count .one pool) (.const 2)
          else .binary .divFloor (.aggregate .count .one pool) (.const 2)
        match who with
        | .matching rel pred =>
          let (v, ctx2) := ctx1.allocLoopVar
          let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll (rankObjectPreds #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v) }]))
          let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := .exact (mkHalf pool) }
          return some (.forEach (.eachPlayer { relation := rel, pred } true) v (.moveZone pool .graveyard .sacrifice { choice? := some ch }), true, ctx2)
        | _ =>
          let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll (rankObjectPreds #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }]))
          let ch : MoveChoiceSpec := { chooser := .player who, count := .exact (mkHalf pool) }
          return some (.moveZone pool .graveyard .sacrifice { choice? := some ch }, true, ctx1)
    if let some basePart := (splitFirstUnquotedCI? tail " with the greatest power among ").map Prod.fst
        |>.orElse (fun _ => dropSuffixCI? tail " with the greatest power") then
      let bClean := ((dropPrefixCI? basePart "a ").orElse fun _ => dropPrefixCI? basePart "an ") |>.getD basePart
      if let some np := parseNounPhrase bClean then
        match who with
        | .matching rel pred =>
          let (v, ctx2) := ctx1.allocLoopVar
          let pool := ObjectExpr.inZones .battlefield (.all #[np.filter.pred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v) }])
          let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := .exact (.const 1), filter? := some np.filter.pred, extremeMetric? := some (true, .stat .power) }
          return some (.forEach (.eachPlayer { relation := rel, pred }) v (.moveZone pool .graveyard .sacrifice { choice? := some ch }), true, ctx2)
        | _ =>
          let pool := ObjectExpr.inZones .battlefield (.all #[np.filter.pred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }])
          let ch : MoveChoiceSpec := { chooser := .player who, count := .exact (.const 1), filter? := some np.filter.pred, extremeMetric? := some (true, .stat .power) }
          return some (.moveZone pool .graveyard .sacrifice { choice? := some ch }, true, ctx1)
    if let some basePart := (splitFirstUnquotedCI? tail " with the least power among ").map Prod.fst
        |>.orElse (fun _ => dropSuffixCI? tail " with the least power") then
      let bClean := ((dropPrefixCI? basePart "a ").orElse fun _ => dropPrefixCI? basePart "an ") |>.getD basePart
      if let some np := parseNounPhrase bClean then
        let pool := ObjectExpr.inZones .battlefield (.all #[np.filter.pred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }])
        let ch : MoveChoiceSpec := { chooser := .player who, count := .exact (.const 1), filter? := some np.filter.pred, extremeMetric? := some (false, .stat .power) }
        return some (.moveZone pool .graveyard .sacrifice { choice? := some ch }, true, ctx1)
    if let some basePart := (splitFirstUnquotedCI? tail " with the greatest mana value among ").map Prod.fst
        |>.orElse (fun _ => dropSuffixCI? tail " with the greatest mana value") then
      let bClean := ((dropPrefixCI? basePart "a ").orElse fun _ => dropPrefixCI? basePart "an ") |>.getD basePart
      if let some np := parseNounPhrase bClean then
        let pool := ObjectExpr.inZones .battlefield (.all #[np.filter.pred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }])
        let ch : MoveChoiceSpec := { chooser := .player who, count := .exact (.const 1), filter? := some np.filter.pred, extremeMetric? := some (true, .stat .manaValue) }
        return some (.moveZone pool .graveyard .sacrifice { choice? := some ch }, true, ctx1)
    if let some allRest := dropPrefixCI? tail "all " then
      if let some np := parseNounPhrase allRest then
        let stripCtrl : ObjectPred → ObjectPred
          | .controlledBy _ => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter fun | .controlledBy _ => false | _ => true)
          | other => other
        let basePred := stripCtrl np.filter.pred
        match who with
        | .matching rel pred =>
          let (v, ctx2) := ctx1.allocLoopVar
          let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v) }])
          return some (.forEach (.eachPlayer { relation := rel, pred } true) v (.moveZone pool .graveyard .sacrifice {}), true, ctx2)
        | _ =>
          let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }])
          return some (.moveZone pool .graveyard .sacrifice {}, true, ctx1)
    if let some (cntStr, permTail) := splitFirstUnquotedCI? tail " permanent " then
      if (lower permTail).endsWith " controls" then
        if let some val := parseValueWithCtx ctx1 cntStr then
          let pool := ObjectExpr.inZones .battlefield (.controlledBy { relation := .anyPlayer, pred := .matchesExpr who })
          let ch : MoveChoiceSpec := { chooser := .player who, count := .exact val }
          return some (.moveZone pool .graveyard .sacrifice { choice? := some ch }, true, ctx1)
    let (cntR, predRaw) := (parseExprCountRange? tail).getD (.exact (.const 1), tail)
    let predClean := ((dropPrefixCI? predRaw "a ").orElse fun _ => dropPrefixCI? predRaw "an ") |>.getD predRaw
    if let some np := parseNounPhrase predClean then
      let stripCtrl : ObjectPred → ObjectPred
        | .controlledBy _ => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter fun | .controlledBy _ => false | _ => true)
        | other => other
      let basePred := stripCtrl np.filter.pred
      match who with
      | .matching rel pred =>
        let (v, ctx2) := ctx1.allocVar
        let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v) }])
        let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := cntR }
        return some (.forEach (.eachPlayer { relation := rel, pred }) v (.moveZone pool .graveyard .sacrifice { choice? := some ch }), true, ctx2)
      | _ =>
        let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }])
        let ch : MoveChoiceSpec := { chooser := .player who, count := cntR }
        return some (.moveZone pool .graveyard .sacrifice { choice? := some ch }, true, ctx1)
  return none

@[noinline] private def parseSubjectPlayerMisc? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if sl.low == "each opponent exiles a card from their hand or a permanent they control" then
    return some (.player (.eachExilesCardOrPermanent .opponent .anyObject .anyObject), true, ctx)
  if let some (whoStr, tail0) := (sl.splitFirstLow? " adds ").orElse (fun _ => sl.splitFirstLow? " add ") then
    let tail := ((dropSuffixCI? tail0 " they choose").orElse fun _ => dropSuffixCI? tail0 " of their choice") |>.getD tail0
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some mp := parseManaProductionSpec #[("Add " ++ tail)] ctx1.cardName then
        return some (.player (.addMana who mp), false, ctx1)
  if let some (whoStr, tail) := (sl.splitFirstLow? " skips ").orElse (fun _ => sl.splitFirstLow? " skip ") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      let tSl := LowerSlice.of tail
      if let some phRest := tSl.dropPrefixLow? "all " then
        let phCore? : Option String :=
          (dropSuffixCI? phRest " phases of their next turn").orElse fun _ =>
          (dropSuffixCI? phRest " phases of your next turn").orElse fun _ =>
          dropSuffixCI? phRest " phases of that player's next turn"
        if let some phCore := phCore? then
          let ph? : Option Phase :=
            match lower (cleanClause phCore) with
            | "combat" => some .combat
            | "beginning" => some .beginning
            | "precombat main" => some .precombatMain
            | "postcombat main" => some .postcombatMain
            | "ending" => some .ending
            | _ => none
          if let some ph := ph? then
            return some (.turn (.skipPhaseNextTurn who ph), false, { ctx1 with lastPlayer? := some who })
      let afterNext? : Option String :=
        (tSl.dropPrefixLow? "their next ").orElse fun _ =>
        (tSl.dropPrefixLow? "your next ").orElse fun _ =>
        (tSl.dropPrefixLow? "that player's next ").orElse fun _ =>
        tSl.dropPrefixLow? "his or her next "
      if let some nextRest := afterNext? then
        let nLow := lower nextRest
        if nLow == "turn" then
          return some (.turn (.skipTurns who (.const 1)), false, { ctx1 with lastPlayer? := some who })
        if let some cntStr := (dropSuffixCI? nextRest " turns").orElse (fun _ => dropSuffixCI? nextRest " turn") then
          if let some v := parseValueWithCtx ctx1 cntStr then
            return some (.turn (.skipTurns who v), false, { ctx1 with lastPlayer? := some who })
  if let some (whoStr, tail) := sl.splitFirstLow? " amasses " then
    let tws := splitWordsRaw tail
    if htws : tws.size >= 2 then
      let subW := (dropSuffixCI? tws[0] "s").getD tws[0]
      if let some sub := CardSubtype.ofOracle? subW then
        let amtStr := String.intercalate " " (tws.extract 1 tws.size).toList
        if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
          if let some v := parseValueWithCtx ctx1 amtStr then
            return some (.player (.amass who sub v), true, ctx1)
  if let some (whoStr, tail) := (sl.splitFirstLow? " blights ").orElse (fun _ => sl.splitFirstLow? " blight ") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some v := parseValueWithCtx ctx1 tail then
        return some (.player (.blight who v), true, { ctx1 with lastPlayer? := some who })
  if let some (whoStr, tail) := (sl.splitFirstLow? " bolsters ").orElse (fun _ => sl.splitFirstLow? " bolster ") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some v := parseValueWithCtx ctx1 tail then
        return some (.player (.bolster who v), true, { ctx1 with lastPlayer? := some who })
  if let some (whoStr, tail) := (sl.splitFirstLow? " exerts ").orElse (fun _ => sl.splitFirstLow? " exert ") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some (obj, ctx2) := parseObjWithCtx { ctx1 with lastPlayer? := some who } tail then
        let actor? : Option PlayerExpr := if who == .you then none else some who
        return some (.permanent (.exert obj actor?), true, { ctx2 with lastPlayer? := some who, lastSubject? := some obj })
  if let some (whoStr, tail) := (sl.splitFirstLow? " incubates ").orElse (fun _ => sl.splitFirstLow? " incubate ") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      let valStr := (splitFirstUnquotedCI? tail ", where x is ").map Prod.snd |>.getD tail
      if let some v := parseValueWithCtx ctx1 valStr then
        return some (.create (.tokens who (.const 1) (.predefined .incubator #[]) { counters := #[(.plusOnePlusOne, v)] }), true,
          { ctx1 with lastPlayer? := some who })
  if let some (whoStr, tail) := sl.splitFirstLow? " scries " then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some v := parseValueWithCtx ctx1 tail then
        return some (.player (.scry who v), false, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? " surveils " then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some v := parseValueWithCtx ctx1 tail then
        return some (.player (.surveil who v), true, ctx1)
  if let some (whoStr, tail) := (sl.splitFirstLow? " discovers ").orElse (fun _ => sl.splitFirstLow? " discover ") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some v := parseValueWithCtx ctx1 tail then
        return some (.player (.discover who v), true, ctx1)
  if let some (whoStr, tail) := (sl.splitFirstLow? " fateseals ").orElse (fun _ => sl.splitFirstLow? " fateseal ") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some v := parseValueWithCtx ctx1 tail then
        return some (.player (.fateseal who v), false, { ctx1 with lastPlayer? := some who })
  if let some whoStr := (sl.dropSuffixLow? " time travels").orElse (fun _ => sl.dropSuffixLow? " time travel") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.player (.timeTravel who (.const 1)), false, { ctx1 with lastPlayer? := some who })
  if let some whoStr := (sl.dropSuffixLow? " time travels twice").orElse (fun _ => sl.dropSuffixLow? " time travel twice") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.player (.timeTravel who (.const 2)), false, { ctx1 with lastPlayer? := some who })
  if let some (whoStr, tail) := (sl.splitFirstLow? " time travels ").orElse (fun _ => sl.splitFirstLow? " time travel ") then
    if let some cntStr := dropSuffixCI? tail " times" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some v := parseValueWithCtx ctx1 cntStr then
          return some (.player (.timeTravel who v), false, { ctx1 with lastPlayer? := some who })
  if let some whoStr := (sl.dropSuffixLow? " learns").orElse (fun _ => sl.dropSuffixLow? " learn") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.player (.learn who (.const 1)), false, { ctx1 with lastPlayer? := some who })
  if let some whoStr := (sl.dropSuffixLow? " learns twice").orElse (fun _ => sl.dropSuffixLow? " learn twice") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.player (.learn who (.const 2)), false, { ctx1 with lastPlayer? := some who })
  if let some (whoStr, tail) := (sl.splitFirstLow? " learns ").orElse (fun _ => sl.splitFirstLow? " learn ") then
    if let some cntStr := dropSuffixCI? tail " times" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some v := parseValueWithCtx ctx1 cntStr then
          return some (.player (.learn who v), false, { ctx1 with lastPlayer? := some who })
  if let some whoStr := (sl.dropSuffixLow? " manifests dread").orElse (fun _ => sl.dropSuffixLow? " manifest dread") then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.player (.manifestDread who (.const 1)), true, { ctx1 with lastPlayer? := some who })
  if let some (whoStr, tail) := (sl.splitFirstLow? " manifests dread ").orElse (fun _ => sl.splitFirstLow? " manifest dread ") then
    if let some cntStr := dropSuffixCI? tail " times" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some v := parseValueWithCtx ctx1 cntStr then
          return some (.player (.manifestDread who v), true, { ctx1 with lastPlayer? := some who })
  if let some whoStr := sl.dropSuffixLow? " becomes the monarch" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.player (.becomeMonarch who), false, { ctx1 with lastPlayer? := some who })
  if let some (whoStr, tail) := sl.splitFirstLow? " takes an extra turn" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      let rule? : Option RuleModification :=
        if (lower tail).contains "can't activate power-up abilities" then
          some (.player (.forbidAbilityActivation .any .powerUp))
        else none
      return some (.turn (.extraTurn who rule?), false, { ctx1 with lastPlayer? := some who })
  if let some (whoStr, tail) := sl.splitFirstLow? " takes " then
    if let some (cntStr, _) := splitFirstUnquotedCI? tail " extra turns" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some cnt := parseValueWithCtx ctx1 cntStr then
          return some (.turn (.extraTurn who none false cnt), false, { ctx1 with lastPlayer? := some who })
  if let some whoStr := sl.dropSuffixLow? " shuffles" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.player (.shuffle who), false, ctx1)
  if let some whoStr := sl.dropSuffixLow? " populates" then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      return some (.create (.populate who), true, ctx1)
  if let some (whoStr, tail) := sl.splitFirstLow? "'s life total becomes " then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      if let some v := parseValueWithCtx ctx1 tail then
        return some (.life (.set who v), false, ctx1)
  if let some valStr := sl.dropPrefixLow? "your life total becomes " then
    if let some v := parseValueWithCtx ctx valStr then
      return some (.life (.set .you v), false, ctx)
  return none

@[noinline] private def parseSubjectPlayerSacAndMisc? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) :=
  (parseSubjectPlayerSac? ctx sl).orElse fun _ =>
  parseSubjectPlayerMisc? ctx sl

/-- Subject-verb player action clauses (Section 15d):
protection, life total, reveals, draws, discards, mills, gains, loses, creates,
sacrifices, amasses, scries, surveils, shuffles. -/
def parseSubjectPlayerAction? (qp : QuotedAbilityParsers) (ctx : DiscourseCtx)
    (_norm : String) (sl : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) :=
  (parseSubjectPlayerProtLifeReveal? ctx sl).orElse fun _ =>
    (parseSubjectPlayerGainLoseCreate? qp ctx sl).orElse fun _ =>
      parseSubjectPlayerSacAndMisc? ctx sl

end Mtg.Engine.Parser
