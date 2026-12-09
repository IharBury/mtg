import Std.Data.HashMap
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.ExprDurationHistory

/-!
# Stage-4 Condition Grammar (`ExprCondition`)

Decoupled general, static-ability, and discourse-aware instruction `Condition`
parsers behind the unified `parseConditionWith` entry point.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-- Mode selector for the unified `parseConditionWith` parser. -/
inductive ConditionMode where
  | general
  | static
  | instr
deriving DecidableEq, Inhabited, BEq

/-- Parameter record for the unified `parseConditionWith` parser, consolidating
general, static-ability, and discourse-aware instruction condition parsing into
a single parameterized grammar. -/
structure CondParseOpts where
  mode : ConditionMode := .general
  cardName : String := ""
  lastActionVar? : Option VarId := none
  lastSubject? : Option ObjectExpr := none
  lastPlayer? : Option PlayerExpr := none
  triggerPlayerRole? : Option PlayerExpr := none
  isTrigger : Bool := false
  isSelfTrigger : Bool := false
  parseObj? : String → Option ObjectExpr := fun _ => none
  parsePlayer? : String → Option PlayerExpr := fun _ => none
  parsePossessivePlayer? : String → Option PlayerExpr := fun _ => none
  resolveStepMetric? : String → Option ValueExpr := fun _ => none

private def condScriedOrSurveilled : Condition :=
  .any #[.turnHistory (.scriedThisTurn .you), .turnHistory (.surveilledThisTurn .you)]

private def condSelfAttackedThisTurn : Condition :=
  .all #[.exists .this, .forAll .this (.history .attackedThisTurn)]

private def condTargetsCreaturePred (pred : ObjectPred) : Condition :=
  .all #[.exists (.target 0), .forAll (.target 0) (.all #[.hasType .creature, pred])]

private def staticExactCondMap : Std.HashMap String Condition :=
  Std.HashMap.ofList [
    ("you control a legendary creature", .exists (.inZones .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you]))),
    ("you control a legendary", .exists (.inZones .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you]))),
    ("you control an equipment", .exists (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .controlledBy .you]))),
    ("you control a planeswalker", .exists (.inZones .battlefield (.all #[.hasType .planeswalker, .controlledBy .you]))),
    ("you control a commander", .exists (.inZones .battlefield (.all #[.isCommander, .controlledBy .you]))),
    ("you control your commander", .exists (.inZones .battlefield (.all #[.isCommander, .controlledBy .you, .ownedBy .you]))),
    ("you control two or more other lands", .cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .hasType .land, .controlledBy .you]))) (.const 2)),
    ("you control two or fewer other lands", .cmp .le (.aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .hasType .land, .controlledBy .you]))) (.const 2)),
    ("a creature died this turn", .turnHistory (.eventOccurredThisTurn .any (.permanentDied (.hasType .creature)))),
    ("you've cast a noncreature spell this turn", .turnHistory (.eventOccurredThisTurn .you (.castSpell (.not (.hasType .creature))))),
    ("an opponent has cast a spell this turn", .turnHistory (.eventOccurredThisTurn .opponent (.castSpell .anyObject))),
    ("an opponent was dealt noncombat damage this turn", .turnHistory (.eventOccurredThisTurn .opponent (.dealtDamage false true))),
    ("you have an enduring story", .playerPred .you (.hasDesignation .enduringStory)),
    ("it targets a creature that was dealt damage this turn", condTargetsCreaturePred (.history .wasDealtDamageThisTurn)),
    ("it targets a tapped creature", condTargetsCreaturePred (.tapped true)),
    ("it targets an attacking nontoken creature", condTargetsCreaturePred (.all #[.combatRole .attacking, .isToken false])),
    ("it targets an attacking creature", condTargetsCreaturePred (.combatRole .attacking)),
    ("there is a creature card in your graveyard", .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.isKind .card, .hasType .creature]))) (.const 1)),
    ("you've scried or surveilled this turn", condScriedOrSurveilled),
    ("you've scried this turn or you've surveilled this turn", condScriedOrSurveilled),
    ("they haven't dealt combat damage yet", .not (.exists (.filter .this (.history (.dealtDamageThisTurn true none false))))),
    ("it hasn't dealt combat damage yet", .not (.exists (.filter .this (.history (.dealtDamageThisTurn true none false))))),
    ("this has a shield counter on it", .exists (.filter .this (.counterCount (some .shield) .ge (.const 1)))),
    ("this permanent has a shield counter on it", .exists (.filter .this (.counterCount (some .shield) .ge (.const 1)))),
    ("its power is 1 or less", .forAll .this (.stat .power .le (.const 1))),
    ("this permanent's power is 1 or less", .forAll .this (.stat .power .le (.const 1)))
  ]

private def generalExactCondMap : Std.HashMap String Condition :=
  Std.HashMap.ofList [
    ("this land entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("this permanent entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("this creature entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("this entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("~ entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("this creature attacked this turn", condSelfAttackedThisTurn),
    ("it attacked this turn", condSelfAttackedThisTurn),
    ("~ attacked this turn", condSelfAttackedThisTurn),
    ("this creature isn't prepared", .not (.exists (.filter .this (.hasDesignation .prepared)))),
    ("this permanent isn't prepared", .not (.exists (.filter .this (.hasDesignation .prepared)))),
    ("it isn't prepared", .not (.exists (.filter .this (.hasDesignation .prepared)))),
    ("this case is solved", Condition.thisMatches (.hasDesignation .solved)),
    ("this permanent is solved", Condition.thisMatches (.hasDesignation .solved)),
    ("it is solved", Condition.thisMatches (.hasDesignation .solved)),
    ("this case isn't solved", .not (Condition.thisMatches (.hasDesignation .solved))),
    ("this permanent isn't solved", .not (Condition.thisMatches (.hasDesignation .solved))),
    ("it isn't solved", .not (Condition.thisMatches (.hasDesignation .solved))),
    ("it isn't a token", .not (.exists (.filter .this .isToken))),
    ("they're not a token", .not (.exists (.filter .this .isToken))),
    ("this creature isn't a token", .not (.exists (.filter .this .isToken))),
    ("this permanent isn't a token", .not (.exists (.filter .this .isToken))),
    ("this creature is tapped", .exists (.filter .this (.tapped true))),
    ("this permanent is tapped", .exists (.filter .this (.tapped true))),
    ("this is tapped", .exists (.filter .this (.tapped true))),
    ("it is tapped", .exists (.filter .this (.tapped true))),
    ("it's tapped", .exists (.filter .this (.tapped true))),
    ("this creature is untapped", .exists (.filter .this (.tapped false))),
    ("this permanent is untapped", .exists (.filter .this (.tapped false))),
    ("this is untapped", .exists (.filter .this (.tapped false))),
    ("it is untapped", .exists (.filter .this (.tapped false))),
    ("it's untapped", .exists (.filter .this (.tapped false))),
    ("this card is in your graveyard", .exists (.inZones .yourGraveyard (.sameAs .this))),
    ("this permanent is in your graveyard", .exists (.inZones .yourGraveyard (.sameAs .this))),
    ("this spacecraft isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("this permanent isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("this artifact isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("this land isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("it isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("it's equipped", .exists (.filter .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }))),
    ("this creature is equipped", .exists (.filter .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }))),
    ("this permanent is equipped", .exists (.filter .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }))),
    ("it's attacking", .exists (.filter .this (.combatRole .attacking))),
    ("this creature is attacking", .exists (.filter .this (.combatRole .attacking))),
    ("this permanent is attacking", .exists (.filter .this (.combatRole .attacking))),
    ("a creature is attacking you", .exists (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.attackingPlayer .you)]))),
    ("this spell is the first spell you've cast this game", .cmp .eq (.playerMetric .spellsCastThisGame .you) (.const 1)),
    ("it is the first spell you've cast this game", .cmp .eq (.playerMetric .spellsCastThisGame .you) (.const 1)),
    ("you haven't begun an extra turn this game", .cmp .eq (.playerMetric .extraTurnsBegunThisGame .you) (.const 0)),
    ("you have not begun an extra turn this game", .cmp .eq (.playerMetric .extraTurnsBegunThisGame .you) (.const 0)),
    ("haven't begun an extra turn this game", .cmp .eq (.playerMetric .extraTurnsBegunThisGame .you) (.const 0)),
    ("have not begun an extra turn this game", .cmp .eq (.playerMetric .extraTurnsBegunThisGame .you) (.const 0)),
    ("it had counters on it", Condition.triggerSubjectMatches (.counterCount none .ge (.const 1))),
    ("it had one or more counters on it", Condition.triggerSubjectMatches (.counterCount none .ge (.const 1))),
    ("an opponent has more cards in hand than you", .playerPred (.matching .opponent (.metric .handSize .gt (.playerMetric .handSize .you))) .any),
    ("you put a counter on this creature this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none (some .you))))),
    ("you put a counter on this permanent this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none (some .you))))),
    ("you put one or more counters on this creature this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none (some .you))))),
    ("you put one or more counters on this permanent this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none (some .you))))),
    ("you've put a counter on this creature this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none (some .you))))),
    ("you've put one or more counters on this permanent this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none (some .you))))),
    ("this permanent has counters on it", Condition.thisMatches (.counterCount none .ge (.const 1))),
    ("this artifact has counters on it", Condition.thisMatches (.counterCount none .ge (.const 1))),
    ("this creature has counters on it", Condition.thisMatches (.counterCount none .ge (.const 1))),
    ("your library has no cards in it", .cmp .eq (.playerMetric .librarySize .you) (.const 0)),
    ("you didn't cast a spell this turn", .not (.turnHistory (.eventOccurredThisTurn .you (.castSpell .anyObject)))),
    ("you haven't cast a spell this turn", .not (.turnHistory (.eventOccurredThisTurn .you (.castSpell .anyObject)))),
    ("there is no monarch", .not (.playerPred (.matching .anyPlayer .isMonarch) .any)),
    ("that player is the monarch", .playerPred (.triggerPlayer .actor) .isMonarch),
    ("that player is the active player", .playerPred (.triggerPlayer .actor) .isActivePlayer),
    ("it isn't that player's turn", .not (.playerPred (.triggerPlayer .actor) .isActivePlayer)),
    ("it's not that player's turn", .not (.playerPred (.triggerPlayer .actor) .isActivePlayer)),
    ("you control your commander", .exists (.inZones .battlefield (.all #[.isCommander, .controlledBy .you, .ownedBy .you]))),
    ("it's before the declare attackers step of your first combat phase", .beforeFirstCombatAttackers),
    ("during your turn, before attackers are declared", .all #[.isYourTurn, .beforeFirstCombatAttackers]),
    ("this spell's additional cost was paid", .castPred (.additionalCostPaid .this)),
    ("it's cast using teamwork", .castPred (.teamworkPaid .this)),
    ("you cast this spell from anywhere other than your hand", .castPred (.castByYouFromOtherThanHand .this)),
    ("this spell was cast from anywhere other than your hand", .castPred (.castByYouFromOtherThanHand .this)),
    ("you cast it from anywhere other than your hand", .castPred (.castByYouFromOtherThanHand .triggerSubject)),
    ("this permanent dealt damage to it this turn", Condition.triggerSubjectMatches (.history .wasDealtDamageByThisThisTurn)),
    ("this creature dealt damage to it this turn", Condition.triggerSubjectMatches (.history .wasDealtDamageByThisThisTurn)),
    ("this artifact is untapped", .exists (.filter .this (.tapped false))),
    ("this permanent is untapped", .exists (.filter .this (.tapped false))),
    ("this creature is untapped", .exists (.filter .this (.tapped false))),
    ("it is untapped", .exists (.filter .this (.tapped false))),
    ("it's untapped", .exists (.filter .this (.tapped false))),
    ("it has greater power than this permanent", .all #[.exists .triggerSubject, .cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this)]),
    ("it has greater power than this creature", .all #[.exists .triggerSubject, .cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this)]),
    ("it has greater power or toughness than this permanent", .all #[.exists .triggerSubject, .any #[.cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this), .cmp .gt (.objectStat .toughness .triggerSubject) (.objectStat .toughness .this)]]),
    ("it has greater power or toughness than this creature", .all #[.exists .triggerSubject, .any #[.cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this), .cmp .gt (.objectStat .toughness .triggerSubject) (.objectStat .toughness .this)]]),
    ("it doesn't have the same name as another creature you control or a creature card in your graveyard", .not (.any #[.exists (.inZones .battlefield (.all #[.otherThan .triggerSubject, .hasType .creature, .controlledBy .you, .shares .name .triggerSubject])), .exists (.inZones .yourGraveyard (.all #[.hasType .creature, .isKind .card, .shares .name .triggerSubject]))])),
    ("it's your turn", .isYourTurn),
    ("it is your turn", .isYourTurn),
    ("it's not your turn", .not .isYourTurn),
    ("it is not your turn", .not .isYourTurn),
    ("it's night", .isNight),
    ("it is night", .isNight),
    ("it's day", .not .isNight),
    ("it is day", .not .isNight),
    ("you do", .stepSucceeded ⟨0⟩),
    ("it's a combat phase", .duringPhase .combat),
    ("it is a combat phase", .duringPhase .combat),
    ("it's the combat phase", .duringPhase .combat),
    ("it is the combat phase", .duringPhase .combat),
    ("during the combat phase", .duringPhase .combat),
    ("it's during the combat phase", .duringPhase .combat),
    ("you have the city's blessing", .playerPred .you (.hasDesignation .citysBlessing)),
    ("you have an enduring story", .playerPred .you (.hasDesignation .enduringStory)),
    ("you're the monarch", .playerPred .you .isMonarch),
    ("you are the monarch", .playerPred .you .isMonarch),
    ("you cast this spell during your main phase", .castPred (.castDuringYourMainPhase .this)),
    ("this spell was cast during your main phase", .castPred (.castDuringYourMainPhase .this)),
    ("you cast it during your main phase", .castPred (.castDuringYourMainPhase .this)),
    ("you cast it", .all #[.exists .this, .forAll .this .wasCast]),
    ("you cast this spell", .all #[.exists .this, .forAll .this .wasCast]),
    ("you cast this permanent", .all #[.exists .this, .forAll .this .wasCast]),
    ("you cast this creature", .all #[.exists .this, .forAll .this .wasCast]),
    ("it was cast", .all #[.exists .this, .forAll .this .wasCast]),
    ("this permanent was cast", .all #[.exists .this, .forAll .this .wasCast]),
    ("this artifact was cast", .all #[.exists .this, .forAll .this .wasCast]),
    ("this creature was cast", .all #[.exists .this, .forAll .this .wasCast]),
    ("they were a creature", .exists (.filter .this (.hasType .creature))),
    ("it was a creature", .exists (.filter .this (.hasType .creature))),
    ("this permanent was a creature", .exists (.filter .this (.hasType .creature))),
    ("this creature was a creature", .exists (.filter .this (.hasType .creature))),
    ("this spell was kicked", .castPred (.wasKicked .this)),
    ("it was kicked", .castPred (.wasKicked .this)),
    ("the gift was promised", .castPred (.giftPromised .this)),
    ("its gift was promised", .castPred (.giftPromised .this)),
    ("its impending cost was paid", .castPred (.impendingPaid .this)),
    ("this permanent's impending cost was paid", .castPred (.impendingPaid .this)),
    ("its teamwork cost was paid", .castPred (.teamworkPaid .this)),
    ("this spell's teamwork cost was paid", .castPred (.teamworkPaid .this)),
    ("teamwork was paid", .castPred (.teamworkPaid .this)),
    ("this spell was cast using teamwork", .castPred (.teamworkPaid .this)),
    ("it was cast using teamwork", .castPred (.teamworkPaid .this)),
    ("its sneak cost was paid", .castPred (.sneakPaid .this)),
    ("sneak was paid", .castPred (.sneakPaid .this)),
    ("its beam me up cost was paid", .castPred (.beamMeUpPaid .this)),
    ("beam me up was paid", .castPred (.beamMeUpPaid .this)),
    ("this spell was cast using beam me up", .castPred (.beamMeUpPaid .this)),
    ("it was cast using beam me up", .castPred (.beamMeUpPaid .this)),
    ("mana from a treasure was spent to cast this spell", .castPred (.manaSpentMatches .fromTreasure .this)),
    ("mana from a treasure was spent to cast it", .castPred (.manaSpentMatches .fromTreasure .this)),
    ("mana produced by this permanent was spent to cast this spell", .castPred (.manaSpentMatches .fromSource .this)),
    ("mana produced by this permanent was spent to cast it", .castPred (.manaSpentMatches .fromSource .this)),
    ("uncounterable mana was spent to cast this spell", .castPred (.manaSpentMatches (.withRider .cantBeCountered) .this)),
    ("this spell wasn't cast from your hand", .not (.castPred (.castFrom .hand .this))),
    ("it wasn't cast from your hand", .not (.castPred (.castFrom .hand .this))),
    ("this spell was cast from a graveyard", .castPred (.castFrom .graveyard .this)),
    ("it was cast from a graveyard", .castPred (.castFrom .graveyard .this)),
    ("this spell was cast from exile", .castPred (.castFrom .exile .this)),
    ("it was cast from exile", .castPred (.castFrom .exile .this)),
    ("you have max speed", .cmp .ge (.playerMetric .speed .you) (.const 4)),
    ("another player spent mana to cast it", .castPred (.manaSpentMatches .byAnotherPlayer .this)),
    ("another player spent mana to cast this spell", .castPred (.manaSpentMatches .byAnotherPlayer .this)),
    ("this spell has {x} in its mana cost", .castPred (.hasXInManaCost .this)),
    ("this optional effect hasn't been used this turn", .not (.turnHistory (.nthResolutionThisTurn 1))),
    ("this is the first time this ability has resolved this turn", .turnHistory (.nthResolutionThisTurn 1)),
    ("this is the second time this ability has resolved this turn", .turnHistory (.nthResolutionThisTurn 2)),
    ("it's the second time", .turnHistory (.nthResolutionThisTurn 2)),
    ("this is the third time this ability has resolved this turn", .turnHistory (.nthResolutionThisTurn 3)),
    ("it's the third time", .turnHistory (.nthResolutionThisTurn 3))
  ]

/-- Static-mode canonical shortcuts (preserving `StaticAbility.cond*` canonical shapes). -/
private def parseStaticModeCondition? (recCond : String → Option Condition) (s0 : String) :
    Option Condition := Id.run do
  let slS := LowerSlice.of s0
  if let some c := staticExactCondMap.get? slS.low then
    return some c
  if let some rest := (slS.dropPrefixLow? "its power is ").orElse
      (fun _ => slS.dropPrefixLow? "this permanent's power is ") then
    if let some nStr := dropSuffixCI? rest " or less" then
      if let some n := parseNatWord? nStr then
        return some (.forAll .this (.stat .power .le (.const (Int.ofNat n))))
    if let some nStr := dropSuffixCI? rest " or greater" then
      if let some n := parseNatWord? nStr then
        return some (.forAll .this (.stat .power .ge (.const (Int.ofNat n))))
  if let some rest := slS.dropPrefixLow? "you control " then
    let rSl := LowerSlice.of rest
    if let some nStr := rSl.dropSuffixLow? " or more basic lands" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.hasSupertype .basic, .hasType .land, .controlledBy .you]))) (.const n))
    if let some nStr := rSl.dropSuffixLow? " or more other lands" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .hasType .land, .controlledBy .you]))) (.const n))
    if let some nStr := rSl.dropSuffixLow? " or fewer other lands" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .le (.aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .hasType .land, .controlledBy .you]))) (.const n))
    if let some subStr := rSl.dropPrefixLow? "another " then
      if let some sub := CardSubtype.ofOracle? subStr then
        return some (.exists (.inZones .battlefield (.all #[.otherThan .this, .hasSubtype (.literal sub), .controlledBy .you])))
    if rSl.low.contains " or " then
      if let some subs := parseOrSubtypes? rest then
        if subs.size ≥ 2 && subs.all (·.kind == .land) then
          let subPred : ObjectPred := .any (subs.map fun st => .hasSubtype (.literal st))
          return some (.exists (.inZones .battlefield (.all #[.hasType .land, subPred, .controlledBy .you])))
    let afterArt := (rSl.dropPrefixLow? "an ").orElse (fun _ => rSl.dropPrefixLow? "a ") |>.getD rest
    if let some sub := CardSubtype.ofOracle? afterArt then
      return some (.exists (.inZones .battlefield (.all #[.hasSubtype (.literal sub), .controlledBy .you])))
    if let some np := parseNounPhrase (rest ++ " you control") then
      return some (.exists np.filter.toExpr)
    if let some (a, b) := rSl.splitFirstLow? " or " then
      match recCond ("you control " ++ a), recCond ("you control " ++ b) with
      | some c1, some c2 => return some (.any #[c1, c2])
      | _, _ => pure ()
  if let some rest := slS.dropPrefixLow? "your opponents control " then
    if let some nStr := dropSuffixCI? rest " or more lands" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .land, .controlledBy .opponent]))) (.const n))
  if let some rest := slS.dropPrefixLow? "there are " then
    let rSl := LowerSlice.of rest
    if let some nStr := rSl.dropSuffixLow? " or more creature cards in your graveyard" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.isKind .card, .hasType .creature]))) (.const n))
    if let some nStr := rSl.dropSuffixLow? " or more other cards in your graveyard" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.otherThan .this))) (.const n))
    if let some nStr := rSl.dropSuffixLow? " or more cards in your graveyard" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.playerMetric .graveyardSize .you) (.const n))
    if let some nStr := rSl.dropSuffixLow? " or more lore counters among sagas you control" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.aggregate .sum (.counterCount (some .lore)) (.inZones .battlefield (.all #[.hasSubtype (.literal .saga), .controlledBy .you]))) (.const n))
  if let some rest := slS.dropPrefixLow? "an opponent has " then
    if let some nStr := dropSuffixCI? rest " or more poison counters" then
      if let some n := parseNatWord? nStr then
        return some (.playerPred (.matching .opponent (.metric .poisonCounters .ge (.const n))) .any)
  return none

@[noinline] private def parseInstrStepAndRoleCond? (opts : CondParseOpts)
    (recCond : String → Option Condition) (slI : LowerSlice) (stepVar : VarId)
    (actorP : PlayerExpr) : Option Condition := Id.run do
  let l := slI.low
  if l == "not" || l == "not " || l == "not (you do)" || l == "you don't" then
    return some (.not (.stepSucceeded stepVar))
  if let some inner := slI.dropPrefixLow? "not (" then
    if let some core := dropSuffixCI? inner ")" then
      if let some c := recCond core then
        return some (.not c)
  if l == "that card is still on top of your library" || l == "it is still on top of your library" ||
      l == "it's still on top of your library" then
    return some (.exists (.filter (.topOfLibrary .you (.const 1)) (.sameAs (.stepVar stepVar))))
  if let some restOpp := (slI.dropPrefixLow? "the player is your opponent and has ").orElse
      (fun _ => slI.dropPrefixLow? "that player is your opponent and has ") then
    if let some nStr := dropSuffixCI? restOpp " or more cards in hand" then
      if let some n := parseNatWord? nStr then
        return some (.all #[
          .playerPred actorP (.matchesExpr .opponents),
          .cmp .ge (.playerMetric .handSize actorP) (.const (Int.ofNat n))
        ])
  if l == "the player is your opponent" || l == "that player is your opponent" ||
      l == "that player is each opponent" || l == "that player is an opponent" then
    return some (.playerPred actorP (.matchesExpr .opponents))
  if let some putCtrRest := slI.dropPrefixLow? "you put " then
    if let some (nPart, tailCtr) := splitFirstUnquotedCI? putCtrRest " or more " then
      let tLow := lower tailCtr
      if tLow.contains "counter" && tLow.endsWith " this way" then
        if let some n := parseNatWord? nPart then
          return some (.cmp .ge (.stepMetric .countersChanged stepVar) (.const (Int.ofNat n)))
  if let some (nPart, tailCtr) := slI.splitFirstLow? " or more " then
    let tLow := lower tailCtr
    if tLow.contains "counter" && (tLow.endsWith " are moved this way" || tLow.endsWith " were moved this way") then
      if let some n := parseNatWord? nPart then
        return some (.cmp .ge (.stepMetric .countersChanged stepVar) (.const (Int.ofNat n)))
  if l == "it's attacking" || l == "this permanent is attacking" || l == "this creature is attacking" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    return some (.exists (.filter subj (.combatRole .attacking)))
  if l == "that creature is attacking" || l == "that permanent is attacking" then
    let key := if l.startsWith "that creature" then "that creature" else "that permanent"
    let subj := (opts.parseObj? key).orElse (fun _ => opts.lastSubject?) |>.getD .triggerSubject
    return some (.exists (.filter subj (.combatRole .attacking)))
  if l == "it wasn't attacking" || l == "it isn't attacking" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger then .triggerSubject else .this)
    return some (.not (.exists (.filter subj (.combatRole .attacking))))
  if l == "that creature isn't attacking" || l == "that creature wasn't attacking" then
    let subj := (opts.parseObj? "that creature").orElse (fun _ => opts.lastSubject?) |>.getD .triggerSubject
    return some (.not (.exists (.filter subj (.combatRole .attacking))))
  if l == "it isn't a token" || l == "they're not a token" then
    let subj := opts.lastSubject?.getD (if opts.isSelfTrigger then .this else .triggerSubject)
    return some (.not (.exists (.filter subj .isToken)))
  if l == "it isn't a creature" || l == "the token isn't a creature" then
    let subj := opts.lastActionVar?.map .stepObjects |>.getD (opts.lastSubject?.getD .this)
    return some (.not (.exists (.filter subj (.hasType .creature))))
  if l == "this permanent isn't a creature" || l == "this equipment isn't a creature" then
    return some (.not (.exists (.filter .this (.hasType .creature))))
  if l.contains "excess damage was dealt" && l.contains "this way" then
    return some (.cmp .gt (.stepMetric .excessDamage stepVar) (.const 0))
  if l == "that creature dies this way" || l == "it dies this way" || l == "that permanent dies this way" then
    return some (.exists (.inZones .anyGraveyard (.sameAs (.stepVar stepVar))))
  if l == "you do" || l == "they do" || l == "that player does" || l == "that opponent does" ||
      l == "a card is exiled this way" || l == "a card was exiled this way" ||
      l == "you cast a spell this way" || l == "you cast it this way" ||
      l == "you play a card this way" then
    return some (.stepSucceeded stepVar)
  if let some drawRest := slI.dropPrefixLow? "you draw " then
    if let some nStr := dropSuffixCI? drawRest " or more cards this way" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.stepMetric .movedCount stepVar) (.const (Int.ofNat n)))
  if let some movedRest := slI.dropPrefixLow? "the number of cards moved this way is " then
    if let some nStr := (dropSuffixCI? movedRest " or greater").orElse (fun _ => dropSuffixCI? movedRest " or more") then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.stepMetric .movedCount stepVar) (.const (Int.ofNat n)))
  if let some sacRest := slI.dropPrefixLow? "you sacrificed " then
    if let some whatStr := dropSuffixCI? sacRest " this way" then
      if let some np := parseNounPhrase whatStr then
        let obj := match opts.lastActionVar? with | some v => ObjectExpr.stepObjects v | none => .costPaidObjects
        return some (.exists (.filter obj np.filter.pred))
  if let some putRest := slI.dropPrefixLow? "you put " then
    if let some whatStr := dropSuffixCI? putRest " into your graveyard this way" then
      if let some np := parseNounPhrase whatStr then
        return some (.exists (.filter (.stepObjects stepVar) np.filter.pred))
  if let some discRest := slI.dropPrefixLow? "you discard " then
    if let some whatStr := dropSuffixCI? discRest " this way" then
      if let some np := parseNounPhrase whatStr then
        return some (.exists (.filter (.stepObjects stepVar) np.filter.pred))
  if l == "you lose the flip" || l == "they lose the flip" || l == "that player loses the flip" then
    return some (.not (.stepSucceeded stepVar))
  if l == "you win the flip" || l == "they win the flip" || l == "that player wins the flip" then
    return some (.stepSucceeded stepVar)
  if l == "two nonland cards that share a color were milled this way" then
    let nonlandMilled : ObjectExpr := .filter (.stepObjects stepVar) (.not (.hasType .land))
    return some (.all #[.cmp .eq (.aggregate .count .one nonlandMilled) (.const 2), .allShare nonlandMilled .color])
  if let some restAll := slI.dropPrefixLow? "all " then
    for (sfx, ch) in [
        (" share a card type", SharedCharacteristic.cardType),
        (" share a color", SharedCharacteristic.color),
        (" share a creature type", SharedCharacteristic.creatureType),
        (" share a subtype", SharedCharacteristic.subtype),
        (" share a name", SharedCharacteristic.name)
      ] do
      if let some objStr := dropSuffixCI? restAll sfx then
        if let some objs := opts.parseObj? objStr then
          return some (.allShare objs ch)
  if let some whatStr := (slI.dropSuffixLow? " is discarded this way").orElse
      (fun _ => (slI.dropSuffixLow? " was discarded this way").orElse
      (fun _ => (slI.dropSuffixLow? " is milled this way").orElse
      (fun _ => slI.dropSuffixLow? " was milled this way"))) then
    if let some np := parseNounPhrase whatStr then
      let pred := match np.filter.pred with
        | .isKind .card => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
        | other => other
      return some (.exists (.filter (.stepObjects stepVar) pred))
  if let some whatStr := slI.dropSuffixLow? " is dealt damage this way" then
    if let some np := parseNounPhrase whatStr then
      return some (.exists (.filter (.stepObjects stepVar) np.filter.pred))
  if let some (oStr, pStr) := slI.splitFirstLow? " was " then
    if !(lower oStr).contains "mana value" then
      match opts.parseObj? oStr, parseNounPhrase pStr with
      | some obj, some np => return some (.exists (.filter obj np.filter.pred))
      | _, _ => pure ()
  if let some (oStr, tail) := slI.splitFirstLow? "'s mana value was " then
    if let some nStr := dropSuffixCI? tail " or less" then
      match opts.parseObj? oStr, parseNatWord? nStr with
      | some obj, some n => return some (.cmp .le (.objectStat .manaValue obj) (.const (Int.ofNat n)))
      | _, _ => pure ()
    if let some nStr := dropSuffixCI? tail " or greater" then
      match opts.parseObj? oStr, parseNatWord? nStr with
      | some obj, some n => return some (.cmp .ge (.objectStat .manaValue obj) (.const (Int.ofNat n)))
      | _, _ => pure ()
  return none

@[noinline] private def parseInstrCtrlAndCombinatorCond? (opts : CondParseOpts)
    (recCond : String → Option Condition) (slI : LowerSlice) : Option Condition := Id.run do
  let l := slI.low
  if let some oppRest := slI.dropPrefixLow? "an opponent controls more " then
    if let some predStr := dropSuffixCI? oppRest " than you" then
      if let some np := parseNounPhrase predStr then
        return some (.playerPred (.matching .opponent (.controlsMoreThan .you np.filter.pred)) .any)
  if let some ctrlObjStr := slI.dropPrefixLow? "you controlled " then
    if let some obj := opts.parseObj? ctrlObjStr then
      return some (.exists (.filter obj (.controlledBy .you)))
  if let some ctrlRest := slI.dropPrefixLow? "you control " then
    if let some (predStr, thanStr) := splitFirstUnquotedCI? ctrlRest " with greater mana value than " then
      match parseNounPhrase predStr, opts.parseObj? thanStr with
      | some np, some thanObj =>
        return some (.exists (.inZones .battlefield (.all #[np.filter.pred, .controlledBy .you, .stat .manaValue .gt (.objectStat .manaValue thanObj)])))
      | _, _ => pure ()
  if let some (a, b) := slI.splitFirstLow? " and " then
    if !(lower a).contains "between " then
      match recCond a, recCond b with
      | some c1, some c2 => return some (.all #[c1, c2])
      | _, _ => pure ()
  if let some (a, b) := slI.splitFirstLow? " or " then
    if l != "you've scried or surveilled this turn" && l != "you have scried or surveilled this turn" then
      match recCond a, recCond b with
      | some c1, some c2 => return some (.any #[c1, c2])
      | _, _ => pure ()
  if let some rest0 := slI.dropPrefixLow? "there is " then
    let rest := (dropPrefixCI? rest0 "an another ").map ("another " ++ ·) |>.getD rest0
    if let some obj := opts.parseObj? rest then
      return some (.exists obj)
  if let some rest := slI.dropPrefixLow? "every " then
    if let some (oStr, pStr) := splitFirstUnquotedCI? rest " is " then
      match opts.parseObj? oStr, parseNounPhrase pStr with
      | some obj, some np => return some (.forAll obj np.filter.pred)
      | _, _ => pure ()
  if let some oStr := slI.dropSuffixLow? "'s controller is you" then
    if let some obj := opts.parseObj? oStr then
      return some (.playerPred (.controllerOf obj) (.matchesExpr .you))
  return none

@[noinline] private def parseInstrCondVal (opts : CondParseOpts) (actorP : PlayerExpr)
    (vRaw : String) : Option ValueExpr :=
  let vl := lower (cleanClause vRaw)
  if vl == "x" then some .chosenX
  else if let some sm := opts.resolveStepMetric? vRaw then some sm
  else if vl == "target's mana value" then
    some (.objectStat .manaValue (.target 0))
  else if vl == "its mana value" || vl == "that card's mana value" then
    let o := match opts.lastActionVar? with | some v => .stepObjects v | none => opts.lastSubject?.getD .triggerSubject
    some (.objectStat .manaValue o)
  else if vl == "that player's number of cards in hand" then
    some (.playerMetric .handSize actorP)
  else if let some ofRest := dropPrefixCI? vRaw "the number of " then
    if let some handStr := dropPrefixCI? ofRest "cards in " then
      let byPoss? : Option ValueExpr :=
        match dropSuffixCI? handStr " hand" with
        | some wRaw => (opts.parsePossessivePlayer? wRaw).map fun p => ValueExpr.playerMetric .handSize p
        | none => none
      byPoss?.orElse fun _ =>
        (parseValueExpr vRaw).orElse (fun _ => (opts.parseObj? ofRest).map fun o => .aggregate .count .one o)
    else
      (opts.parseObj? ofRest).map (fun o => .aggregate .count .one o)
        |>.orElse (fun _ => parseValueExpr vRaw)
  else
    if vl == "a" || vl == "an" then some (.const 1)
    else if vl == "that many" || vl == "that much" then some .eventAmount
    else match parseNatWord? vRaw with
      | some n => some (.const (Int.ofNat n))
      | none => parseValueExpr vRaw

@[noinline] private def parseInstrCmpCond? (opts : CondParseOpts) (slI : LowerSlice)
    (stepVar : VarId) (actorP : PlayerExpr) : Option Condition := Id.run do
  let parseCondVal := parseInstrCondVal opts actorP
  if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is less than or equal to " then
    match parseCondVal lhsStr, parseCondVal rhsStr with
    | some v1, some v2 => return some (.cmp .le v1 v2)
    | _, _ => pure ()
  if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is less than " then
    match parseCondVal lhsStr, parseCondVal rhsStr with
    | some v1, some v2 => return some (.cmp .lt v1 v2)
    | _, _ => pure ()
  if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is greater than or equal to " then
    match parseCondVal lhsStr, parseCondVal rhsStr with
    | some v1, some v2 => return some (.cmp .ge v1 v2)
    | _, _ => pure ()
  if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is greater than " then
    match parseCondVal lhsStr, parseCondVal rhsStr with
    | some v1, some v2 => return some (.cmp .gt v1 v2)
    | _, _ => pure ()
  if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is " then
    if let some nStr := dropSuffixCI? rhsStr " or greater" then
      match parseCondVal lhsStr, parseCondVal nStr with
      | some v1, some v2 => return some (.cmp .ge v1 v2)
      | _, _ => pure ()
    if let some nStr := dropSuffixCI? rhsStr " or less" then
      match parseCondVal lhsStr, parseCondVal nStr with
      | some v1, some v2 => return some (.cmp .le v1 v2)
      | _, _ => pure ()
    if let some n := parseNatWord? rhsStr then
      if let some v1 := parseCondVal lhsStr then
        return some (.cmp .eq v1 (.const (Int.ofNat n)))
    match opts.parsePlayer? lhsStr, opts.parsePlayer? rhsStr with
    | some p1, some p2 => return some (.playerPred p1 (.matchesExpr p2))
    | _, _ => pure ()
    match opts.parseObj? lhsStr, parseNounPhrase rhsStr with
    | some obj, some np => return some (.exists (.filter obj np.filter.pred))
    | _, _ => pure ()
  if let some predStr := (slI.dropPrefixLow? "it's not ").orElse
      (fun _ => (slI.dropPrefixLow? "it isn't ").orElse
      (fun _ => (slI.dropPrefixLow? "it is not ").orElse
      (fun _ => (slI.dropPrefixLow? "that creature isn't ").orElse
      (fun _ => slI.dropPrefixLow? "that creature is not ")))) then
    if let some np := parseNounPhrase predStr then
      let subj := opts.lastSubject?.getD (opts.lastActionVar?.map .stepObjects |>.getD .triggerSubject)
      return some (.not (.exists (.filter subj np.filter.pred)))
  if let some predStr := (slI.dropPrefixLow? "it's ").orElse (fun _ => slI.dropPrefixLow? "that creature's ") then
    if let some np := parseNounPhrase predStr then
      let subj := opts.lastSubject?.getD (opts.lastActionVar?.map .stepObjects |>.getD .triggerSubject)
      return some (.exists (.filter subj np.filter.pred))
  if (slI.dropPrefixLow? "excess damage was dealt").isSome then
    return some (.cmp .ge (.stepMetric .excessDamage stepVar) (.const 1))
  return none

/-- Instruction-mode discourse-aware conditions (checked before general fallback so
discourse bindings `lastActionVar?`, `lastSubject?`, `lastPlayer?`, `parseObj?` win). -/
private def parseInstrModeCondition? (opts : CondParseOpts)
    (recCond : String → Option Condition) (s0 : String) : Option Condition :=
  let slI := LowerSlice.of s0
  let stepVar : VarId := opts.lastActionVar?.getD ⟨0⟩
  let actorP : PlayerExpr := opts.lastPlayer?.getD (opts.triggerPlayerRole?.getD (.triggerPlayer .actor))
  (parseInstrStepAndRoleCond? opts recCond slI stepVar actorP).orElse fun _ =>
    (parseInstrCtrlAndCombinatorCond? opts recCond slI).orElse fun _ =>
      parseInstrCmpCond? opts slI stepVar actorP

@[noinline] private def parseGeneralMidCond? (s : String) (sl : LowerSlice) : Option Condition := Id.run do
  if let some (subjStr, hasRest) := sl.splitFirstLow? " has " false then
    if parseSimpleObjectExpr? subjStr == some .this then
      if let some (cntStr, ctrTail) := splitFirstCI? hasRest " or more " then
        if let some ctrStr := (dropSuffixCI? ctrTail " counters on it").orElse
            (fun _ => dropSuffixCI? ctrTail " counters") then
          let ctrWords := (splitWords ctrStr).toList.map lower
          match parseValueExpr cntStr, CounterKind.ofPrefix ctrWords with
          | some v, some (k, consumed) =>
            if consumed == ctrWords.length then
              return some (.cmp .ge (.counterCount (some k) .this) v)
          | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "all " then
    for (sfx, ch) in [
        (" share a card type", SharedCharacteristic.cardType),
        (" share a color", SharedCharacteristic.color),
        (" share a creature type", SharedCharacteristic.creatureType),
        (" share a subtype", SharedCharacteristic.subtype),
        (" share a name", SharedCharacteristic.name)
      ] do
      if let some objStr := dropSuffixCI? rest sfx then
        if let some objs := parseObjectExpr? objStr then
          return some (.allShare objs ch)
  if let some (objStr, powRest) := sl.splitFirstLow? " have total power " false then
    if let some objs := parseObjectExpr? objStr then
      if let some (op, v) := parseCmpBound? powRest then
        return some (.cmp op (.aggregate .sum (.stat .power) objs) v)
  if let some (objStr, toughRest) := sl.splitFirstLow? " have total toughness " false then
    if let some objs := parseObjectExpr? objStr then
      if let some (op, v) := parseCmpBound? toughRest then
        return some (.cmp op (.aggregate .sum (.stat .toughness) objs) v)
  if let some rest := sl.dropPrefixLow? "you have fewer than " then
    if let some nStr := (dropSuffixCI? rest " cards in hand").orElse (fun _ => dropSuffixCI? rest " cards in your hand") then
      if let some n := parseNatWord? nStr then
        return some (.cmp .lt (.playerMetric .handSize .you) (.const (Int.ofNat n)))
  -- Step / phase checks.
  for pfx in #["it's the ", "during the ", "during "] do
    if let some rest := sl.dropPrefixLow? pfx then
      match parseStepOrPhase? rest with
      | some (.step st) => return some (.duringStep st)
      | some (.phase ph) => return some (.duringPhase ph)
      | none => pure ()
  -- Cast context (`<color> mana was spent to cast this spell`, `cast from <zone>`).
  if let some pre := sl.dropSuffixLow? " mana was spent to cast this spell" then
    if let some c := parseColorWord? pre then
      return some (.castPred (.manaSpentMatches (.ofColor c) .this))
    if let some (op, v) := parseCmpBound? pre then
      return some (.cmp op (.manaSpent .this false) v)
  if let some pre := (sl.dropSuffixLow? " mana was spent to cast that spell").orElse
      (fun _ => sl.dropSuffixLow? " mana was spent to cast that object") then
    if let some (op, v) := parseCmpBound? pre then
      return some (.cmp op (.manaSpent .triggerSubject false) v)
  if let some zStr0 := (sl.dropPrefixLow? "it entered from ").orElse
      (fun _ => (sl.dropPrefixLow? "this permanent entered from ").orElse
      (fun _ => sl.dropPrefixLow? "this creature entered from ")) then
    let (zStr, yourZ) :=
      match dropPrefixCI? zStr0 "your " with
      | some r => (r, true)
      | none =>
        ((dropPrefixCI? zStr0 "a ").orElse (fun _ =>
         (dropPrefixCI? zStr0 "an ").orElse (fun _ =>
         dropPrefixCI? zStr0 "the ")) |>.getD zStr0, false)
    if let some z := parseZoneKind? zStr then
      return some (Condition.thisMatches (.history (.enteredFrom z yourZ)))
  if let some zStr0 := (sl.dropPrefixLow? "this spell was cast from ").orElse
      (fun _ => (sl.dropPrefixLow? "it was cast from ").orElse
      (fun _ => sl.dropPrefixLow? "was cast from ")) then
    let (zStr, yourZ) :=
      match dropPrefixCI? zStr0 "your " with
      | some r => (r, true)
      | none =>
        ((dropPrefixCI? zStr0 "a ").orElse (fun _ =>
         (dropPrefixCI? zStr0 "an ").orElse (fun _ =>
         dropPrefixCI? zStr0 "the ")) |>.getD zStr0, false)
    if let some z := parseZoneKind? zStr then
      return some (.castPred (.castFrom z .this yourZ))
  -- Turn history (`... this turn` / `... last turn`).
  if let some (subjStr, dmgRest) := (sl.splitFirstLow? " dealt combat damage to " false).orElse
      (fun _ => sl.splitFirstLow? " dealt damage to " false) then
    let isCombat := sl.low.contains " dealt combat damage to "
    if parseSimpleObjectExpr? subjStr == some .this then
      if let some recCore := dropSuffixCI? dmgRest " this turn" then
        match parsePlayerFilter? recCore with
        | some pf => return some (.exists (.filter .this (.history (.dealtDamageThisTurn isCombat (some (.player pf))))))
        | none =>
          if let some np := parseNounPhrase recCore then
            return some (.exists (.filter .this (.history (.dealtDamageThisTurn isCombat (some (.object np.filter))))))
  if let some hp := parseTurnHistory? s then
    return some (.turnHistory hp)
  return none

@[noinline] private def parseGeneralControlAndExistsCond? (sl : LowerSlice) : Option Condition := Id.run do
  -- Player control / existence checks (`you control ...`, `there is ...`, `every ... is ...`).
  if let some rest := sl.dropPrefixLow? "you don't control " then
    if let some np := parseNounPhrase s!"{rest} you control" then
      return some (.not (.exists np.filter.toExpr))
  if let some rest := sl.dropPrefixLow? "you control no " then
    if let some np := parseNounPhrase s!"{rest} you control" then
      return some (.not (.exists np.filter.toExpr))
  if let some rest := sl.dropPrefixLow? "you control " then
    if let some atLeastRest := dropPrefixCI? rest "at least " then
      let aws := splitWords atLeastRest
      if haws : aws.size >= 2 then
        if let some v := parseValueExpr aws[0] then
          let npStr := String.intercalate " " (aws.extract 1 aws.size).toList
          if let some np := parseNounPhrase s!"{npStr} you control" then
            return some (.cmp .ge (.aggregate .count .one np.filter.toExpr) v)
    if let some (cntStr, tailPow) := splitFirstCI? rest " or more " then
      if let some npStr := dropSuffixCI? tailPow " with different powers" then
        match parseValueExpr cntStr, parseNounPhrase s!"{npStr} you control" with
        | some v, some np => return some (.cmp .ge (.aggregate .countDistinct (.stat .power) np.filter.toExpr) v)
        | _, _ => pure ()
      if let some npStr := dropSuffixCI? tailPow " with different names" then
        match parseValueExpr cntStr, parseNounPhrase s!"{npStr} you control" with
        | some v, some np => return some (.cmp .ge (.aggregate .countDistinct .name np.filter.toExpr) v)
        | _, _ => pure ()
      if let some npStr := dropSuffixCI? tailPow " with the same name as one another" then
        match parseValueExpr cntStr, parseNounPhrase s!"{npStr} you control" with
        | some v, some np => return some (.cmp .ge (.maxSameNameCount np.filter.toExpr) v)
        | _, _ => pure ()
    if let some (cntStr, npStr) := splitFirstCI? rest " or more differently named " then
      match parseValueExpr cntStr, parseNounPhrase s!"{npStr} you control" with
      | some v, some np => return some (.cmp .ge (.aggregate .countDistinct .name np.filter.toExpr) v)
      | _, _ => pure ()
    if let some (cntStr, npStr) := splitFirstCI? rest " or more " then
      match parseValueExpr cntStr, parseNounPhrase s!"{npStr} you control" with
      | some v, some np => return some (.cmp .ge (.aggregate .count .one np.filter.toExpr) v)
      | _, _ => pure ()
    if let some (cntStr, npStr) := splitFirstCI? rest " or fewer " then
      match parseValueExpr cntStr, parseNounPhrase s!"{npStr} you control" with
      | some v, some np => return some (.cmp .le (.aggregate .count .one np.filter.toExpr) v)
      | _, _ => pure ()
    if let some np := parseNounPhrase s!"{rest} you control" then
      return some (.exists np.filter.toExpr)
  if let some rest := sl.dropPrefixLow? "an opponent controls " then
    if let some (cntStr, npStr) := splitFirstCI? rest " or more " then
      match parseValueExpr cntStr, parseNounPhrase npStr with
      | some v, some np =>
        return some (.playerPred (.matching .opponent (.controls np.filter v)) .any)
      | _, _ => pure ()
    if let some np := parseNounPhrase rest then
      return some (.playerPred (.matching .opponent (.controls np.filter (.const 1))) .any)
  if let some rest := sl.dropPrefixLow? "there are no " then
    if let some (ctrStr, objStr) := splitFirstCI? rest " counters on " then
      let ctrWords := (splitWords ctrStr).toList.map lower
      let ol := lower objStr
      let obj? := if ol == "it" || ol == "this" || ol.startsWith "this " then some ObjectExpr.this else parseObjectExpr? objStr
      match CounterKind.ofPrefix ctrWords, obj? with
      | some (k, consumed), some obj =>
        if consumed == ctrWords.length then
          return some (.cmp .eq (.counterCount (some k) obj) (.const 0))
      | _, _ => pure ()
    if let some np := parseNounPhrase rest then
      return some (.not (.exists np.filter.toExpr))
  if let some rest := sl.dropPrefixLow? "there are " then
    if let some (cntStr, tail) := splitFirstCI? rest " or more " then
      if let some objsStr := dropPrefixCI? tail "card types among " then
        match parseValueExpr cntStr, parseObjectExpr? objsStr with
        | some v, some objs =>
          return some (.cmp .ge (.cardTypeCount objs) v)
        | _, _ => pure ()
      if let some (ctrStr, objStr) := splitFirstCI? tail " counters on " then
        let ctrWords := (splitWords ctrStr).toList.map lower
        let ol := lower objStr
        let obj? := if ol == "it" || ol == "this" || ol.startsWith "this " then some ObjectExpr.this else parseObjectExpr? objStr
        match parseValueExpr cntStr, CounterKind.ofPrefix ctrWords, obj? with
        | some v, some (k, consumed), some obj =>
          if consumed == ctrWords.length then
            return some (.cmp .ge (.counterCount (some k) obj) v)
        | _, _, _ => pure ()
      if let some (ctrStr, objsStr) := splitFirstCI? tail " counters among " then
        let ctrWords := (splitWords ctrStr).toList.map lower
        match parseValueExpr cntStr, CounterKind.ofPrefix ctrWords, parseObjectExpr? objsStr with
        | some v, some (k, consumed), some objs =>
          if consumed == ctrWords.length then
            return some (.cmp .ge (.aggregate .sum (.counterCount (some k)) objs) v)
        | _, _, _ => pure ()
      match parseValueExpr cntStr, parseNounPhrase tail with
      | some v, some np =>
        if np.filter.zones == .yourGraveyard &&
            (np.filter.pred == .isKind .card || np.filter.pred == .anyObject) then
          return some (.cmp .ge (.playerMetric .graveyardSize .you) v)
        return some (.cmp .ge (.aggregate .count .one np.filter.toExpr) v)
      | _, _ =>
        match parseValueExpr cntStr, parseObjectExpr? tail with
        | some v, some oe => return some (.cmp .ge (.aggregate .count .one oe) v)
        | _, _ => pure ()
    if let some np := parseNounPhrase rest then
      return some (.exists np.filter.toExpr)
  if let some rest := sl.dropPrefixLow? "there is " then
    let restNorm := (dropPrefixCI? rest "an another ").map ("another " ++ ·) |>.getD rest
    if let some preGy := dropSuffixCI? restNorm " in your graveyard" then
      if let some (a, b) := splitFirstCI? preGy " and " then
        match parseNounPhrase (a ++ " in your graveyard"), parseNounPhrase (b ++ " in your graveyard") with
        | some np1, some np2 =>
          return some (.all #[.exists np1.filter.toExpr, .exists np2.filter.toExpr])
        | _, _ => pure ()
    if let some oe := parseObjectExpr? restNorm then
      return some (.exists oe)
    if let some np := parseNounPhrase restNorm then
      return some (.exists np.filter.toExpr)
  if let some rest := sl.dropPrefixLow? "every " then
    if let some (objStr, predStr) := splitFirstCI? rest " is " then
      match parseObjectExpr? objStr, parseNounPhrase predStr with
      | some objs, some np => return some (.forAll objs np.filter.pred)
      | _, _ => pure ()
  if let some (objStr, ctrRest) := sl.splitFirstLow? " has " false then
    if let some core := (dropSuffixCI? ctrRest " on it").orElse (fun _ => some ctrRest) then
      let ol := lower objStr
      let isSelfOrIt := ol == "this" || ol == "it" || ol.startsWith "this "
      if let some noRest := dropPrefixCI? core "no " then
        let cWords := (splitWords ((dropSuffixCI? noRest " counters").orElse (fun _ => dropSuffixCI? noRest " counter") |>.getD noRest)).toList.map lower
        let kind? := (CounterKind.ofPrefix cWords).map Prod.fst
        let obj? := if isSelfOrIt then some ObjectExpr.this else parseObjectExpr? objStr
        if let some obj := obj? then
          if obj == .this && kind?.isSome then
            return some (.all #[.exists .this, .cmp .eq (.counterCount kind? .this) (.const 0)])
          return some (.cmp .eq (.counterCount kind? obj) (.const 0))
      if let some (nStr, kRest) := splitFirstCI? core " or more " then
        if let some n := parseNatWord? nStr then
          let cWords := (splitWords ((dropSuffixCI? kRest " counters").orElse (fun _ => dropSuffixCI? kRest " counter") |>.getD kRest)).toList.map lower
          let kind? := (CounterKind.ofPrefix cWords).map Prod.fst
          let obj? := if isSelfOrIt then some ObjectExpr.this else parseObjectExpr? objStr
          if let some obj := obj? then
            return some (.cmp .ge (.counterCount kind? obj) (.const (Int.ofNat n)))
  return none

@[noinline] private def parseGeneralPlayerAndCmpCond? (sl : LowerSlice) : Option Condition := Id.run do
  -- Player shortcuts (`you have N or less life`, `you had N or more cards in your starting deck`, etc.).
  if let some rest := sl.dropPrefixLow? "you had " then
    if let some boundStr := dropSuffixCI? rest " cards in your starting deck" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .startingDeckSize .you) v)
  if let some rest := sl.dropPrefixLow? "you have " then
    let rSl := LowerSlice.of rest
    if let some atLeast := rSl.dropPrefixLow? "at least " then
      if let some nStr := dropSuffixCI? atLeast " life more than your starting life total" then
        if let some n := parseNatWord? nStr then
          return some (.cmp .ge (.playerMetric .life .you) (.binary .add (.playerMetric .startingLife .you) (.const (Int.ofNat n))))
    if rSl.low == "no cards in hand" || rSl.low == "no cards in your hand" then
      return some (.cmp .eq (.playerMetric .handSize .you) (.const 0))
    if let some boundStr := rSl.dropSuffixLow? " opponents" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .opponentsCount .you) v)
    if let some boundStr := rSl.dropSuffixLow? " life" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .life .you) v)
    if let some boundStr := rSl.dropSuffixLow? " cards in your graveyard" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .graveyardSize .you) v)
    if let some boundStr := rSl.dropSuffixLow? " cards in your hand" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .handSize .you) v)
    if let some boundStr := rSl.dropSuffixLow? " cards in hand" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .handSize .you) v)
  if let some rest := (sl.dropPrefixLow? "you've cast ").orElse (fun _ => sl.dropPrefixLow? "you cast ") then
    if let some boundStr := (dropSuffixCI? rest " spells this turn").orElse
        (fun _ => dropSuffixCI? rest " spell this turn") then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .spellsCastThisTurn .you) v)
  if let some rest := (sl.dropPrefixLow? "an opponent has cast ").orElse (fun _ => sl.dropPrefixLow? "an opponent cast ") then
    if let some boundStr := (dropSuffixCI? rest " spells this turn").orElse
        (fun _ => dropSuffixCI? rest " spell this turn") then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.playerPred (.matching .opponent (.metric .spellsCastThisTurn op v)) .any)
  -- Cast beheld check (`you beheld a <Sub>` / `a <Sub> was beheld`).
  if let some rest := sl.dropPrefixLow? "you beheld " then
    let subStr := ((dropPrefixCI? rest "an ").orElse fun _ => dropPrefixCI? rest "a ") |>.getD rest
    let subStr := (dropSuffixCI? subStr " creature").getD subStr
    if let some sub := CardSubtype.ofOracle? subStr then
      return some (.castPred (.beheld sub .this))
  if let some pre := sl.dropSuffixLow? " was beheld" then
    let subStr := ((dropPrefixCI? pre "an ").orElse fun _ => dropPrefixCI? pre "a ") |>.getD pre
    let subStr := (dropSuffixCI? subStr " creature").getD subStr
    if let some sub := CardSubtype.ofOracle? subStr then
      return some (.castPred (.beheld sub .this))
  -- General numeric comparison (`<lhs> is <cmpBound>`).
  if let some (lhs, rhs) := sl.splitFirstLow? " is " false then
    match parseValueExpr lhs, parseCmpBound? rhs with
    | some vl, some (op, vr) => return some (.cmp op vl vr)
    | _, _ => pure ()
  return none

/-- General condition grammar (shared fallback across all modes). -/
private partial def parseGeneralCondition? (raw : String) : Option Condition := Id.run do
  let s0 := cleanClause raw
  if s0.isEmpty then return none
  let mut s := s0
  if let some rest := dropPrefixCI? s "unless " then
    return (parseGeneralCondition? rest).map Condition.not
  if let some rest := dropPrefixCI? s "if " then s := rest
  else if let some rest := dropPrefixCI? s "as long as " then s := rest

  let sl := LowerSlice.of s
  if let some rest := sl.dropPrefixLow? "not (" then
    if rest.endsWith ")" then
      let inner := (rest.take (rest.length - 1)).trimAscii.copy
      return (parseGeneralCondition? inner).map Condition.not

  let low := sl.low
  if low == "you've scried or surveilled this turn" ||
      low == "you have scried or surveilled this turn" then
    return some condScriedOrSurveilled

  -- Top-level `" and "` / `" or "` splitting at paren depth 0.
  if let some (lhs, rhs) := sl.splitTopLevelParenLow? " and " then
    match parseGeneralCondition? lhs, parseGeneralCondition? rhs with
    | some c1, some c2 =>
      let flat :=
        match c1, c2 with
        | .all a, .all b => a ++ b
        | .all a, b => a.push b
        | a, .all b => #[a] ++ b
        | a, b => #[a, b]
      return some (.all flat)
    | _, _ => pure ()
  if let some (lhs, rhs) := sl.splitTopLevelParenLow? " or " then
    match parseGeneralCondition? lhs, parseGeneralCondition? rhs with
    | some c1, some c2 =>
      let flat :=
        match c1, c2 with
        | .any a, .any b => a ++ b
        | .any a, b => a.push b
        | a, .any b => #[a] ++ b
        | a, b => #[a, b]
      return some (.any flat)
    | _, _ => pure ()

  -- `O(1)` exact-string condition table (covers ~90 general idioms).
  if let some c := generalExactCondMap.get? low then
    return some c
  if let some restNot := (sl.dropPrefixLow? "it's not ").orElse
      (fun _ => (sl.dropPrefixLow? "it isn't ").orElse
      (fun _ => sl.dropPrefixLow? "it is not ")) then
    let subStr := ((dropPrefixCI? restNot "an ").orElse fun _ => dropPrefixCI? restNot "a ") |>.getD restNot
    if let some sub := CardSubtype.ofOracle? subStr then
      return some (.not (.exists (.filter .triggerSubject (.hasSubtype (.literal sub)))))
  if low == "you're the defending player" || low == "you are the defending player" then
    return some (.playerPred .you .isDefendingPlayer)
  if low == "it's on the battlefield" || low == "it is on the battlefield" ||
      low == "this aura is on the battlefield" || low == "this permanent is on the battlefield" ||
      low == "this creature is on the battlefield" then
    return some (.exists .this)
  if let some oppRest := sl.dropPrefixLow? "an opponent controls more " then
    if let some predStr := dropSuffixCI? oppRest " than you" then
      if let some np := parseNounPhrase predStr then
        return some (.playerPred (.matching .opponent (.controlsMoreThan .you np.filter.pred)) .any)

  if let some c := parseGeneralMidCond? s sl then return some c
  if let some c := parseGeneralControlAndExistsCond? sl then return some c
  parseGeneralPlayerAndCmpCond? sl

/-- Unified compositional Oracle condition parser (`Condition`), consolidating
general (`mode := .general`), static-ability (`mode := .static`), and
discourse-aware instruction (`mode := .instr`) condition grammars. -/
partial def parseConditionWith (opts : CondParseOpts) (raw : String) : Option Condition :=
  let s0 :=
    if opts.cardName.isEmpty then cleanClause raw
    else cleanClause (replaceCardNameOutsideQuotes raw opts.cardName "this permanent")
  if s0.isEmpty then none
  else
    let recCond := parseConditionWith opts
    let modeRes? : Option Condition :=
      match opts.mode with
      | .static => parseStaticModeCondition? recCond s0
      | .instr => parseInstrModeCondition? opts recCond s0
      | .general => none
    modeRes?.orElse fun _ => parseGeneralCondition? s0


/-- General Stage-4 Oracle condition parser (`Condition`). -/
def parseCondition (raw : String) : Option Condition :=
  parseConditionWith { mode := .general } raw

/-- Static-ability condition parser (`Condition`), preserving canonical `StaticAbility.cond*` shapes. -/
def parseStaticCondition? (raw : String) (cardName : String := "") : Option Condition :=
  parseConditionWith { mode := .static, cardName } raw

end Mtg.Engine.Parser
