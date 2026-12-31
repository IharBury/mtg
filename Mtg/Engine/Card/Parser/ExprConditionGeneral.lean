import Std.Data.HashMap
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.ExprDurationHistory

/-!
# Stage-4 General Condition Grammar (`ExprConditionGeneral`)

General compositional Oracle `Condition` parser shared as the fallback across
all `ConditionMode`s in `ExprCondition`. Split into its own module so
`ExprConditionGeneral` and `ExprCondition` compile as smaller `-O1` C units.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

def condScriedOrSurveilled : Condition :=
  .any #[.turnHistory (.scriedThisTurn .you), .turnHistory (.surveilledThisTurn .you)]

private def condSelfAttackedThisTurn : Condition :=
  .all #[.exists .this, .forAll .this (.history .attackedThisTurn)]

private def condSelfActivatedThisTurn : Condition :=
  .all #[.exists .this, .forAll .this (.history .activatedThisTurn)]

private def generalExactCondMap : Std.HashMap String Condition :=
  Std.HashMap.ofList [
    ("this permanent was activated this turn", condSelfActivatedThisTurn),
    ("this planeswalker was activated this turn", condSelfActivatedThisTurn),
    ("this creature was activated this turn", condSelfActivatedThisTurn),
    ("this artifact was activated this turn", condSelfActivatedThisTurn),
    ("this land was activated this turn", condSelfActivatedThisTurn),
    ("this enchantment was activated this turn", condSelfActivatedThisTurn),
    ("this battle was activated this turn", condSelfActivatedThisTurn),
    ("it was activated this turn", condSelfActivatedThisTurn),
    ("~ was activated this turn", condSelfActivatedThisTurn),
    ("this permanent wasn't activated this turn", .not condSelfActivatedThisTurn),
    ("this permanent was not activated this turn", .not condSelfActivatedThisTurn),
    ("this planeswalker wasn't activated this turn", .not condSelfActivatedThisTurn),
    ("this planeswalker was not activated this turn", .not condSelfActivatedThisTurn),
    ("this creature wasn't activated this turn", .not condSelfActivatedThisTurn),
    ("this creature was not activated this turn", .not condSelfActivatedThisTurn),
    ("this artifact wasn't activated this turn", .not condSelfActivatedThisTurn),
    ("this artifact was not activated this turn", .not condSelfActivatedThisTurn),
    ("this land wasn't activated this turn", .not condSelfActivatedThisTurn),
    ("this land was not activated this turn", .not condSelfActivatedThisTurn),
    ("this enchantment wasn't activated this turn", .not condSelfActivatedThisTurn),
    ("this enchantment was not activated this turn", .not condSelfActivatedThisTurn),
    ("this battle wasn't activated this turn", .not condSelfActivatedThisTurn),
    ("this battle was not activated this turn", .not condSelfActivatedThisTurn),
    ("it wasn't activated this turn", .not condSelfActivatedThisTurn),
    ("it was not activated this turn", .not condSelfActivatedThisTurn),
    ("~ wasn't activated this turn", .not condSelfActivatedThisTurn),
    ("~ was not activated this turn", .not condSelfActivatedThisTurn),
    ("this land entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("this permanent entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("this creature entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("that creature entered this turn", .all #[.exists .triggerSubject, .forAll .triggerSubject (.history .enteredThisTurn)]),
    ("that permanent entered this turn", .all #[.exists .triggerSubject, .forAll .triggerSubject (.history .enteredThisTurn)]),
    ("this creature has another activated ability", .all #[.exists .this, .forAll .this (.isKind .hasAnotherActivatedAbility)]),
    ("this permanent has another activated ability", .all #[.exists .this, .forAll .this (.isKind .hasAnotherActivatedAbility)]),
    ("this aura entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("this room entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("this entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("it entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("it entered the battlefield this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("~ entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("this creature didn't enter the battlefield this turn", .not (.all #[.exists .this, .forAll .this (.history .enteredThisTurn)])),
    ("this permanent didn't enter the battlefield this turn", .not (.all #[.exists .this, .forAll .this (.history .enteredThisTurn)])),
    ("this land didn't enter the battlefield this turn", .not (.all #[.exists .this, .forAll .this (.history .enteredThisTurn)])),
    ("it didn't enter the battlefield this turn", .not (.all #[.exists .this, .forAll .this (.history .enteredThisTurn)])),
    ("~ didn't enter the battlefield this turn", .not (.all #[.exists .this, .forAll .this (.history .enteredThisTurn)])),
    ("this creature didn't enter this turn", .not (.all #[.exists .this, .forAll .this (.history .enteredThisTurn)])),
    ("this permanent didn't enter this turn", .not (.all #[.exists .this, .forAll .this (.history .enteredThisTurn)])),
    ("it didn't enter this turn", .not (.all #[.exists .this, .forAll .this (.history .enteredThisTurn)])),
    ("this creature attacked this turn", condSelfAttackedThisTurn),
    ("this permanent attacked this turn", condSelfAttackedThisTurn),
    ("it attacked this turn", condSelfAttackedThisTurn),
    ("~ attacked this turn", condSelfAttackedThisTurn),
    ("this creature didn't attack this turn", .not condSelfAttackedThisTurn),
    ("this permanent didn't attack this turn", .not condSelfAttackedThisTurn),
    ("it didn't attack this turn", .not condSelfAttackedThisTurn),
    ("~ didn't attack this turn", .not condSelfAttackedThisTurn),
    ("this creature isn't prepared", .not (.exists (.filter .this (.hasDesignation .prepared)))),
    ("this permanent isn't prepared", .not (.exists (.filter .this (.hasDesignation .prepared)))),
    ("it isn't prepared", .not (.exists (.filter .this (.hasDesignation .prepared)))),
    ("this case is solved", Condition.thisMatches (.hasDesignation .solved)),
    ("this permanent is solved", Condition.thisMatches (.hasDesignation .solved)),
    ("it is solved", Condition.thisMatches (.hasDesignation .solved)),
    ("this case isn't solved", .not (Condition.thisMatches (.hasDesignation .solved))),
    ("this case is not solved", .not (Condition.thisMatches (.hasDesignation .solved))),
    ("this permanent isn't solved", .not (Condition.thisMatches (.hasDesignation .solved))),
    ("this permanent is not solved", .not (Condition.thisMatches (.hasDesignation .solved))),
    ("another opponent controls one or more nonland permanents that spell could target",
      .exists (.inZones .battlefield (.all #[.not (.hasType .land), .couldBeTargetedByTriggerSpell true]))),
    ("it isn't solved", .not (Condition.thisMatches (.hasDesignation .solved))),
    ("it is not solved", .not (Condition.thisMatches (.hasDesignation .solved))),
    ("this permanent is harnessed", Condition.thisMatches (.hasDesignation .harnessed)),
    ("this artifact is harnessed", Condition.thisMatches (.hasDesignation .harnessed)),
    ("this creature is harnessed", Condition.thisMatches (.hasDesignation .harnessed)),
    ("this enchantment is harnessed", Condition.thisMatches (.hasDesignation .harnessed)),
    ("it is harnessed", Condition.thisMatches (.hasDesignation .harnessed)),
    ("it's harnessed", Condition.thisMatches (.hasDesignation .harnessed)),
    ("this permanent isn't harnessed", .not (Condition.thisMatches (.hasDesignation .harnessed))),
    ("you chose a creature other than this permanent as your ring-bearer", .exists (.filter .triggerSubject (.otherThan .this))),
    ("you chose a creature other than this creature as your ring-bearer", .exists (.filter .triggerSubject (.otherThan .this))),
    ("you chose a creature other than this as your ring-bearer", .exists (.filter .triggerSubject (.otherThan .this))),
    ("there is that object matching other permanent", .exists (.filter .triggerSubject (.otherThan .this))),
    ("there is that object matching permanent other than this permanent", .exists (.filter .triggerSubject (.otherThan .this))),
    ("you don't control a ring-bearer", .not (.exists (.inZones .battlefield (.all #[.controlledBy .you, .hasDesignation .ringBearer])))),
    ("you do not control a ring-bearer", .not (.exists (.inZones .battlefield (.all #[.controlledBy .you, .hasDesignation .ringBearer])))),
    ("you control a ring-bearer", .exists (.inZones .battlefield (.all #[.controlledBy .you, .hasDesignation .ringBearer]))),
    ("this permanent is your ring-bearer", .exists (.filter .this (.all #[.controlledBy .you, .hasDesignation .ringBearer]))),
    ("this creature is your ring-bearer", .exists (.filter .this (.all #[.controlledBy .you, .hasDesignation .ringBearer]))),
    ("it's your ring-bearer", .exists (.filter .this (.all #[.controlledBy .you, .hasDesignation .ringBearer]))),
    ("it is your ring-bearer", .exists (.filter .this (.all #[.controlledBy .you, .hasDesignation .ringBearer]))),
    ("this permanent isn't your ring-bearer", .not (.exists (.filter .this (.all #[.controlledBy .you, .hasDesignation .ringBearer])))),
    ("this creature isn't your ring-bearer", .not (.exists (.filter .this (.all #[.controlledBy .you, .hasDesignation .ringBearer])))),
    ("it isn't your ring-bearer", .not (.exists (.filter .this (.all #[.controlledBy .you, .hasDesignation .ringBearer])))),
    ("you have the initiative", .playerPred .you (.hasDesignation .initiative)),
    ("you has the initiative", .playerPred .you (.hasDesignation .initiative)),
    ("you have the most life or are tied for most life", .playerPred .you .mostLife),
    ("you has the most life or is tied for most life", .playerPred .you .mostLife),
    ("you have the most life", .playerPred .you .mostLife),
    ("a player has more life than each other player", .playerPred (.matching .anyPlayer .strictlyMostLife) .any),
    ("the number of energy counters you have is 1 or greater", .cmp .ge (.playerMetric (.counterCount .energy) .you) (.const 1)),
    ("you have an {e}, control a blood, a clue, a food, a map, a powerstone, and a treasure, are the monarch, and have the city's blessing and the initiative",
      .all #[
        .cmp .ge (.playerMetric (.counterCount .energy) .you) (.const 1),
        .exists (.inZones .battlefield (.all #[.hasSubtype (.literal .blood), .controlledBy .you])),
        .exists (.inZones .battlefield (.all #[.hasSubtype (.literal .clue), .controlledBy .you])),
        .exists (.inZones .battlefield (.all #[.hasSubtype (.literal .food), .controlledBy .you])),
        .exists (.inZones .battlefield (.all #[.hasSubtype (.literal .map), .controlledBy .you])),
        .exists (.inZones .battlefield (.all #[.hasSubtype (.literal .powerstone), .controlledBy .you])),
        .exists (.inZones .battlefield (.all #[.hasSubtype (.literal .treasure), .controlledBy .you])),
        .playerPred .you .isMonarch,
        .playerPred .you (.hasDesignation .citysBlessing),
        .playerPred .you (.hasDesignation .initiative)
      ]),
    ("one of that creature's creature types is on your buddy list",
      .exists (.filter .triggerSubject .hasSubtypeOnBuddyList)),
    ("it shares a mana value with one or more uncrossed digits in the chosen number",
      .matchesUncrossedDigit .triggerSubject),
    ("this permanent is not harnessed", .not (Condition.thisMatches (.hasDesignation .harnessed))),
    ("this artifact isn't harnessed", .not (Condition.thisMatches (.hasDesignation .harnessed))),
    ("this artifact is not harnessed", .not (Condition.thisMatches (.hasDesignation .harnessed))),
    ("this creature isn't harnessed", .not (Condition.thisMatches (.hasDesignation .harnessed))),
    ("this creature is not harnessed", .not (Condition.thisMatches (.hasDesignation .harnessed))),
    ("this enchantment isn't harnessed", .not (Condition.thisMatches (.hasDesignation .harnessed))),
    ("this enchantment is not harnessed", .not (Condition.thisMatches (.hasDesignation .harnessed))),
    ("it isn't harnessed", .not (Condition.thisMatches (.hasDesignation .harnessed))),
    ("it is not harnessed", .not (Condition.thisMatches (.hasDesignation .harnessed))),
    ("this creature is monstrous", Condition.thisMatches (.hasDesignation .monstrous)),
    ("this permanent is monstrous", Condition.thisMatches (.hasDesignation .monstrous)),
    ("this artifact is monstrous", Condition.thisMatches (.hasDesignation .monstrous)),
    ("this enchantment is monstrous", Condition.thisMatches (.hasDesignation .monstrous)),
    ("it is monstrous", Condition.thisMatches (.hasDesignation .monstrous)),
    ("it's monstrous", Condition.thisMatches (.hasDesignation .monstrous)),
    ("this creature isn't monstrous", .not (Condition.thisMatches (.hasDesignation .monstrous))),
    ("this creature is not monstrous", .not (Condition.thisMatches (.hasDesignation .monstrous))),
    ("this permanent isn't monstrous", .not (Condition.thisMatches (.hasDesignation .monstrous))),
    ("this permanent is not monstrous", .not (Condition.thisMatches (.hasDesignation .monstrous))),
    ("this artifact isn't monstrous", .not (Condition.thisMatches (.hasDesignation .monstrous))),
    ("this artifact is not monstrous", .not (Condition.thisMatches (.hasDesignation .monstrous))),
    ("this enchantment isn't monstrous", .not (Condition.thisMatches (.hasDesignation .monstrous))),
    ("this enchantment is not monstrous", .not (Condition.thisMatches (.hasDesignation .monstrous))),
    ("it isn't monstrous", .not (Condition.thisMatches (.hasDesignation .monstrous))),
    ("it is not monstrous", .not (Condition.thisMatches (.hasDesignation .monstrous))),
    ("it's not monstrous", .not (Condition.thisMatches (.hasDesignation .monstrous))),
    ("this creature is renowned", Condition.thisMatches (.hasDesignation .renowned)),
    ("this permanent is renowned", Condition.thisMatches (.hasDesignation .renowned)),
    ("this artifact is renowned", Condition.thisMatches (.hasDesignation .renowned)),
    ("this enchantment is renowned", Condition.thisMatches (.hasDesignation .renowned)),
    ("it is renowned", Condition.thisMatches (.hasDesignation .renowned)),
    ("it's renowned", Condition.thisMatches (.hasDesignation .renowned)),
    ("this creature isn't renowned", .not (Condition.thisMatches (.hasDesignation .renowned))),
    ("this creature is not renowned", .not (Condition.thisMatches (.hasDesignation .renowned))),
    ("this permanent isn't renowned", .not (Condition.thisMatches (.hasDesignation .renowned))),
    ("this permanent is not renowned", .not (Condition.thisMatches (.hasDesignation .renowned))),
    ("this artifact isn't renowned", .not (Condition.thisMatches (.hasDesignation .renowned))),
    ("this artifact is not renowned", .not (Condition.thisMatches (.hasDesignation .renowned))),
    ("this enchantment isn't renowned", .not (Condition.thisMatches (.hasDesignation .renowned))),
    ("this enchantment is not renowned", .not (Condition.thisMatches (.hasDesignation .renowned))),
    ("it isn't renowned", .not (Condition.thisMatches (.hasDesignation .renowned))),
    ("it is not renowned", .not (Condition.thisMatches (.hasDesignation .renowned))),
    ("it's not renowned", .not (Condition.thisMatches (.hasDesignation .renowned))),
    ("it isn't a token", .not (.exists (.filter .this .isToken))),
    ("it's not a token", .not (.exists (.filter .this .isToken))),
    ("it is not a token", .not (.exists (.filter .this .isToken))),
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
    ("this creature is in your graveyard", .exists (.inZones .yourGraveyard (.sameAs .this))),
    ("this card is exiled", .exists (.inZones .exile (.sameAs .this))),
    ("this permanent is exiled", .exists (.inZones .exile (.sameAs .this))),
    ("it is exiled", .exists (.inZones .exile (.sameAs .this))),
    ("it's exiled", .exists (.inZones .exile (.sameAs .this))),
    ("this permanent is in the command zone or on the battlefield", .exists (.inZones { zones := #[.battlefield, .command], owner := .any } (.sameAs .this))),
    ("this creature is in the command zone or on the battlefield", .exists (.inZones { zones := #[.battlefield, .command], owner := .any } (.sameAs .this))),
    ("this card is in the command zone or on the battlefield", .exists (.inZones { zones := #[.battlefield, .command], owner := .any } (.sameAs .this))),
    ("you haven't added mana with this ability this turn", .not (.turnHistory .thisAbilityAddedManaThisTurn)),
    ("you've added mana with this ability this turn", .turnHistory .thisAbilityAddedManaThisTurn),
    ("this creature is saddled", Condition.thisMatches (.hasDesignation .saddled)),
    ("this permanent is saddled", Condition.thisMatches (.hasDesignation .saddled)),
    ("this mount is saddled", Condition.thisMatches (.hasDesignation .saddled)),
    ("it is saddled", Condition.thisMatches (.hasDesignation .saddled)),
    ("it's saddled", Condition.thisMatches (.hasDesignation .saddled)),
    ("this creature isn't saddled", .not (Condition.thisMatches (.hasDesignation .saddled))),
    ("this creature is not saddled", .not (Condition.thisMatches (.hasDesignation .saddled))),
    ("this permanent isn't saddled", .not (Condition.thisMatches (.hasDesignation .saddled))),
    ("this permanent is not saddled", .not (Condition.thisMatches (.hasDesignation .saddled))),
    ("this mount isn't saddled", .not (Condition.thisMatches (.hasDesignation .saddled))),
    ("it isn't saddled", .not (Condition.thisMatches (.hasDesignation .saddled))),
    ("it is not saddled", .not (Condition.thisMatches (.hasDesignation .saddled))),
    ("it's not saddled", .not (Condition.thisMatches (.hasDesignation .saddled))),
    ("it's your combat phase", .all #[.isYourTurn, .duringPhase .combat]),
    ("it is your combat phase", .all #[.isYourTurn, .duringPhase .combat]),
    ("this spacecraft isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("this permanent isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("this artifact isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("this enchantment isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("this enchantment is not a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("this land isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("it isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("this permanent is a creature", .exists (.filter .this (.hasType .creature))),
    ("this creature is a creature", .exists (.filter .this (.hasType .creature))),
    ("this artifact is a creature", .exists (.filter .this (.hasType .creature))),
    ("this enchantment is a creature", .exists (.filter .this (.hasType .creature))),
    ("this land is a creature", .exists (.filter .this (.hasType .creature))),
    ("it is a creature", .exists (.filter .this (.hasType .creature))),
    ("it's a creature", .exists (.filter .this (.hasType .creature))),
    ("this creature is modified", .exists (.filter .this .isModified)),
    ("this permanent is modified", .exists (.filter .this .isModified)),
    ("it is modified", .exists (.filter .this .isModified)),
    ("it's modified", .exists (.filter .this .isModified)),
    ("it's equipped", .exists (.filter .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }))),
    ("this creature is equipped", .exists (.filter .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }))),
    ("this permanent is equipped", .exists (.filter .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }))),
    ("it's fortified", .exists (.filter .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .fortification) }))),
    ("this land is fortified", .exists (.filter .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .fortification) }))),
    ("this permanent is fortified", .exists (.filter .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .fortification) }))),
    ("this permanent is attached to a land", .exists (.filter .attachedHost (.hasType .land))),
    ("this fortification is attached to a land", .exists (.filter .attachedHost (.hasType .land))),
    ("this permanent is attached to a creature", .exists (.filter .attachedHost (.hasType .creature))),
    ("this permanent is attached to a creature you control", .exists (.filter .attachedHost (.all #[.hasType .creature, .controlledBy .you]))),
    ("this equipment is attached to a creature", .exists (.filter .attachedHost (.hasType .creature))),
    ("it's attacking", .exists (.filter .this (.combatRole .attacking))),
    ("this creature is attacking", .exists (.filter .this (.combatRole .attacking))),
    ("this permanent is attacking", .exists (.filter .this (.combatRole .attacking))),
    ("this creature attacked a battle this turn", .exists (.filter .this (.history .attackedBattleThisTurn))),
    ("this permanent attacked a battle this turn", .exists (.filter .this (.history .attackedBattleThisTurn))),
    ("it attacked a battle this turn", .exists (.filter .this (.history .attackedBattleThisTurn))),
    ("you haven't been dealt combat damage since your last turn", .not (.turnHistory (.dealtCombatDamageSinceLastTurn .you))),
    ("not (you've been dealt combat damage since your last turn)", .not (.turnHistory (.dealtCombatDamageSinceLastTurn .you))),
    ("you've been dealt combat damage since your last turn", .turnHistory (.dealtCombatDamageSinceLastTurn .you)),
    ("an artifact or creature was put into a graveyard from the battlefield this turn",
      .turnHistory (.eventOccurredThisTurn .any (.permanentDied (.any #[.hasType .artifact, .hasType .creature])))),
    ("an artifact or creature died this turn",
      .turnHistory (.eventOccurredThisTurn .any (.permanentDied (.any #[.hasType .artifact, .hasType .creature])))),
    ("a permanent was put into a graveyard from the battlefield this turn",
      .turnHistory (.eventOccurredThisTurn .any (.permanentDied .anyObject))),
    ("a permanent was put into your hand from the battlefield this turn",
      .turnHistory (.eventOccurredThisTurn .you (.permanentReturnedToHand .anyObject true))),
    ("a permanent died this turn",
      .turnHistory (.eventOccurredThisTurn .any (.permanentDied .anyObject))),
    ("it's attacking or blocking", .exists (.filter .this (.any #[.combatRole .attacking, .combatRole .blocking]))),
    ("it is attacking or blocking", .exists (.filter .this (.any #[.combatRole .attacking, .combatRole .blocking]))),
    ("this creature is attacking or blocking", .exists (.filter .this (.any #[.combatRole .attacking, .combatRole .blocking]))),
    ("this permanent is attacking or blocking", .exists (.filter .this (.any #[.combatRole .attacking, .combatRole .blocking]))),
    ("it isn't attacking or blocking", .not (.exists (.filter .this (.any #[.combatRole .attacking, .combatRole .blocking])))),
    ("this creature isn't attacking or blocking", .not (.exists (.filter .this (.any #[.combatRole .attacking, .combatRole .blocking])))),
    ("this permanent isn't attacking or blocking", .not (.exists (.filter .this (.any #[.combatRole .attacking, .combatRole .blocking])))),
    ("equipped creature is attacking", .exists (.filter .attachedHost (.combatRole .attacking))),
    ("enchanted creature is attacking", .exists (.filter .attachedHost (.combatRole .attacking))),
    ("enchanted creature is face down", .exists (.filter .attachedHost (.isFaceDown true))),
    ("enchanted permanent is face down", .exists (.filter .attachedHost (.isFaceDown true))),
    ("this creature is face down", .exists (.filter .this (.isFaceDown true))),
    ("this permanent is face down", .exists (.filter .this (.isFaceDown true))),
    ("it is face down", .exists (.filter .this (.isFaceDown true))),
    ("it's face down", .exists (.filter .this (.isFaceDown true))),
    ("another player controls enchanted creature", .exists (.filter .attachedHost (.not (.controlledBy .you)))),
    ("another player controls enchanted permanent", .exists (.filter .attachedHost (.not (.controlledBy .you)))),
    ("another player doesn't control enchanted creature", .not (.exists (.filter .attachedHost (.not (.controlledBy .you))))),
    ("another player doesn't control enchanted permanent", .not (.exists (.filter .attachedHost (.not (.controlledBy .you))))),
    ("you control enchanted creature", .exists (.filter .attachedHost (.controlledBy .you))),
    ("you control enchanted permanent", .exists (.filter .attachedHost (.controlledBy .you))),
    ("you played a card from exile this turn", .turnHistory (.eventOccurredThisTurn .you (.playedCardFromZone .exile))),
    ("you didn't play a card from exile this turn", .not (.turnHistory (.eventOccurredThisTurn .you (.playedCardFromZone .exile)))),
    ("a creature is attacking you", .exists (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.attackingPlayer .you)]))),
    ("that player has another opponent who isn't being attacked",
      .cmp .ge (.playerMetric .one (.matching .anyPlayer (.all #[.not (.matchesExpr .you), .isOpponentOf .activePlayer, .not .beingAttacked]))) (.const 1)),
    ("one or more players being attacked are poisoned",
      .cmp .ge (.playerMetric .one (.matching .anyPlayer (.all #[.beingAttacked, .metric .poisonCounters .ge (.const 1)]))) (.const 1)),
    ("a creature is attacking", .exists (.inZones .battlefield (.all #[.hasType .creature, .combatRole .attacking]))),
    ("a creature is blocking", .exists (.inZones .battlefield (.all #[.hasType .creature, .combatRole .blocking]))),
    ("there is an attacking creature", .exists (.inZones .battlefield (.all #[.hasType .creature, .combatRole .attacking]))),
    ("there is a blocking creature", .exists (.inZones .battlefield (.all #[.hasType .creature, .combatRole .blocking]))),
    ("an opponent's life total is less than half their starting life total", .playerPred (.matching .opponent (.lifeLeHalfStarting true)) .any),
    ("an opponent's life total is less than or equal to half their starting life total", .playerPred (.matching .opponent (.lifeLeHalfStarting false)) .any),
    ("two or more players have lost the game", .cmp .ge .playersWhoLostCount (.const 2)),
    ("this spell is the first spell you've cast this game", .cmp .eq (.playerMetric .spellsCastThisGame .you) (.const 1)),
    ("it is the first spell you've cast this game", .cmp .eq (.playerMetric .spellsCastThisGame .you) (.const 1)),
    ("you haven't begun an extra turn this game", .cmp .eq (.playerMetric .extraTurnsBegunThisGame .you) (.const 0)),
    ("you have not begun an extra turn this game", .cmp .eq (.playerMetric .extraTurnsBegunThisGame .you) (.const 0)),
    ("haven't begun an extra turn this game", .cmp .eq (.playerMetric .extraTurnsBegunThisGame .you) (.const 0)),
    ("have not begun an extra turn this game", .cmp .eq (.playerMetric .extraTurnsBegunThisGame .you) (.const 0)),
    ("it had a counter on it", Condition.triggerSubjectMatches (.counterCount none .ge (.const 1))),
    ("it had counters on it", Condition.triggerSubjectMatches (.counterCount none .ge (.const 1))),
    ("it had one or more counters on it", Condition.triggerSubjectMatches (.counterCount none .ge (.const 1))),
    ("an opponent has more cards in hand than you", .playerPred (.matching .opponent (.metric .handSize .gt (.playerMetric .handSize .you))) .any),
    ("an opponent has more life than you", .playerPred (.matching .opponent (.metric .life .gt (.playerMetric .life .you))) .any),
    ("an opponent controls more creatures than you", .playerPred (.matching .opponent (.controlsMoreThan .you (.hasType .creature))) .any),
    ("you put a counter on this creature this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none (some .you))))),
    ("you put a counter on this permanent this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none (some .you))))),
    ("a counter was put on this creature this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none none)))),
    ("a counter was put on this permanent this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none none)))),
    ("a counter was put on it this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none none)))),
    ("there is this permanent that had one or more counters put on it this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none none)))),
    ("there is this permanent matching that had one or more counters put on it this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none none)))),
    ("you put a counter on a creature this turn", .turnHistory (.eventOccurredThisTurn .you (.putCounter (.hasType .creature)))),
    ("you put a counter on a permanent this turn", .turnHistory (.eventOccurredThisTurn .you (.putCounter .anyObject))),
    ("you put one or more counters on this creature this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none (some .you))))),
    ("you put one or more counters on this permanent this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none (some .you))))),
    ("you've put a counter on this creature this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none (some .you))))),
    ("you've put one or more counters on this permanent this turn", .exists (.filter .this (.history (.receivedCounterThisTurn none (some .you))))),
    ("this permanent has counters on it", Condition.thisMatches (.counterCount none .ge (.const 1))),
    ("this artifact has counters on it", Condition.thisMatches (.counterCount none .ge (.const 1))),
    ("it has an even number of counters on it", .exists (.filter .this (.counterParity none .even))),
    ("this permanent has an even number of counters on it", .exists (.filter .this (.counterParity none .even))),
    ("this creature has an even number of counters on it", .exists (.filter .this (.counterParity none .even))),
    ("it has an odd number of counters on it", .exists (.filter .this (.counterParity none .odd))),
    ("this permanent has an odd number of counters on it", .exists (.filter .this (.counterParity none .odd))),
    ("this creature has an odd number of counters on it", .exists (.filter .this (.counterParity none .odd))),
    ("this creature has counters on it", Condition.thisMatches (.counterCount none .ge (.const 1))),
    ("your library has no cards in it", .cmp .eq (.playerMetric .librarySize .you) (.const 0)),
    ("you didn't cast a spell this turn", .not (.turnHistory (.eventOccurredThisTurn .you (.castSpell .anyObject)))),
    ("you didn't activate a loyalty ability of a planeswalker this turn", .not (.turnHistory (.eventOccurredThisTurn .you .activatedLoyalty))),
    ("you haven't activated a loyalty ability of a planeswalker this turn", .not (.turnHistory (.eventOccurredThisTurn .you .activatedLoyalty))),
    ("you didn't activate a loyalty ability this turn", .not (.turnHistory (.eventOccurredThisTurn .you .activatedLoyalty))),
    ("you haven't activated a loyalty ability this turn", .not (.turnHistory (.eventOccurredThisTurn .you .activatedLoyalty))),
    ("you haven't cast a spell this turn", .not (.turnHistory (.eventOccurredThisTurn .you (.castSpell .anyObject)))),
    ("you haven't cast a spell from your hand this turn", .not (.turnHistory (.eventOccurredThisTurn .you (.castSpell .anyObject none false (some .hand))))),
    ("you didn't cast a spell from your hand this turn", .not (.turnHistory (.eventOccurredThisTurn .you (.castSpell .anyObject none false (some .hand))))),
    ("you have not cast a spell from your hand this turn", .not (.turnHistory (.eventOccurredThisTurn .you (.castSpell .anyObject none false (some .hand))))),
    ("you've committed a crime this turn", .turnHistory (.eventOccurredThisTurn .you .committedCrime)),
    ("you committed a crime this turn", .turnHistory (.eventOccurredThisTurn .you .committedCrime)),
    ("you have committed a crime this turn", .turnHistory (.eventOccurredThisTurn .you .committedCrime)),
    ("you've cast a spell this turn", .turnHistory (.eventOccurredThisTurn .you (.castSpell .anyObject))),
    ("you cast a spell this turn", .turnHistory (.eventOccurredThisTurn .you (.castSpell .anyObject))),
    ("it wasn't cast", .not (.exists (.filter .triggerSubject .wasCast))),
    ("none of them were cast", .not (.exists (.filter .triggerSubject .wasCast))),
    ("that creature wasn't cast", .not (.exists (.filter .triggerSubject .wasCast))),
    ("that permanent wasn't cast", .not (.exists (.filter .triggerSubject .wasCast))),
    ("that object wasn't cast", .not (.exists (.filter .triggerSubject .wasCast))),
    ("it wasn't put onto the battlefield with this ability", .not (.exists (.filter .triggerSubject (.history .enteredByThisAbility)))),
    ("that permanent wasn't put onto the battlefield with this ability", .not (.exists (.filter .triggerSubject (.history .enteredByThisAbility)))),
    ("that object wasn't put onto the battlefield with this ability", .not (.exists (.filter .triggerSubject (.history .enteredByThisAbility)))),
    ("this is the first or second time this ability has resolved this turn",
      .any #[.turnHistory (.nthResolutionThisTurn 1), .turnHistory (.nthResolutionThisTurn 2)]),
    ("there is no monarch", .not (.playerPred (.matching .anyPlayer .isMonarch) .any)),
    ("an opponent is the monarch", .cmp .ge (.playerMetric .one (.matching .opponent .isMonarch)) (.const 1)),
    ("that player is the monarch", .playerPred (.triggerPlayer .actor) .isMonarch),
    ("that player is the active player", .playerPred (.triggerPlayer .actor) .isActivePlayer),
    ("it isn't that player's turn", .not (.playerPred (.triggerPlayer .actor) .isActivePlayer)),
    ("it's not that player's turn", .not (.playerPred (.triggerPlayer .actor) .isActivePlayer)),
    ("you control your commander", .exists (.inZones .battlefield (.all #[.isCommander, .controlledBy .you, .ownedBy .you]))),
    ("you control a commander", .exists (.inZones .battlefield (.all #[.isCommander, .controlledBy .you]))),
    ("that opponent has more life than another of your opponents", .playerPred (.triggerPlayer .defendingPlayer) .moreLifeThanAnotherOpponent),
    ("defending player has more life than another of your opponents", .playerPred (.triggerPlayer .defendingPlayer) .moreLifeThanAnotherOpponent),
    ("the defending player has more life than another of your opponents", .playerPred (.triggerPlayer .defendingPlayer) .moreLifeThanAnotherOpponent),
    ("defending player has a rad counter", .playerPred .defendingPlayer (.metric (.counterCount .rad) .ge (.const 1))),
    ("the defending player has a rad counter", .playerPred .defendingPlayer (.metric (.counterCount .rad) .ge (.const 1))),
    ("it enlisted a creature this combat", .exists (.filter .triggerSubject (.history .enlistedThisCombat))),
    ("this creature enlisted a creature this combat", .exists (.filter .this (.history .enlistedThisCombat))),
    ("its power was different from its base power", .cmp .ne (.objectStat .power .triggerSubject) (.objectBaseStat .power .triggerSubject)),
    ("that creature's power was different from its base power", .cmp .ne (.objectStat .power .triggerSubject) (.objectBaseStat .power .triggerSubject)),
    ("it was enchanted or equipped", .exists (.filter .triggerSubject (.any #[.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .aura) }, .hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }]))),
    ("it was equipped or enchanted", .exists (.filter .triggerSubject (.any #[.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .aura) }, .hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }]))),
    ("there is that object matching permanent that's enchanted or equipped", .exists (.filter .triggerSubject (.any #[.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .aura) }, .hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }]))),
    ("none of those creatures attacked you", .not (.exists (.filter (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.attackingPlayer .you)])) (.sameAs .triggerSubject)))),
    ("two or more of those creatures are attacking you and/or planeswalkers you control",
      .cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .opponent, .combatRole (.attackingPlayerOrPlaneswalker .you)]))) (.const 2)),
    ("it's attacking one of your opponents", .exists (.filter .attachedHost (.combatRole (.attackingPlayer .opponents)))),
    ("it is attacking one of your opponents", .exists (.filter .attachedHost (.combatRole (.attackingPlayer .opponents)))),
    ("it's before the declare attackers step of your first combat phase", .beforeFirstCombatAttackers),
    ("during your turn, before attackers are declared", .all #[.isYourTurn, .beforeFirstCombatAttackers]),
    ("this spell's additional cost was paid", .castPred (.additionalCostPaid .this)),
    ("evidence was collected", .castPred (.additionalCostPaid .this)),
    ("you've drawn more than one card this turn", .cmp .gt (.playerMetric .cardsDrawnThisTurn .you) (.const 1)),
    ("you drew more than one card this turn", .cmp .gt (.playerMetric .cardsDrawnThisTurn .you) (.const 1)),
    ("this permanent attacked this combat", .turnHistory (.eventOccurredThisTurn .you (.attackedWith (.sameAs .this) 1 true))),
    ("this creature attacked this combat", .turnHistory (.eventOccurredThisTurn .you (.attackedWith (.sameAs .this) 1 true))),
    ("three or more sources you controlled dealt damage this turn", .cmp .ge (.countTurnEvents .distinctDamageSources .you .anyObject) (.const 3)),
    ("three or more creatures attacked this turn", .cmp .ge (.countTurnEvents .attacked .any (.hasType .creature)) (.const 3)),
    ("three or more creature cards were put into graveyards from anywhere this turn", .cmp .ge (.countTurnEvents .cardPutIntoGraveyardFromAnywhere .any (.hasType .creature)) (.const 3)),
    ("a creature card was put into your graveyard from anywhere this turn", .cmp .ge (.countTurnEvents .cardPutIntoGraveyardFromAnywhere .you (.hasType .creature)) (.const 1)),
    ("three or more cards were put into your graveyard from anywhere other than the battlefield this turn", .cmp .ge (.countTurnEvents .cardPutIntoGraveyardFromOtherThanBattlefield .you .anyObject) (.const 3)),
    ("its additional cost was paid", .castPred (.additionalCostPaid .this)),
    ("its alternative cost was paid", .castPred (.selfAltCostPaid .this)),
    ("this spell's alternative cost was paid", .castPred (.selfAltCostPaid .this)),
    ("her additional cost was paid", .castPred (.additionalCostPaid .this)),
    ("his additional cost was paid", .castPred (.additionalCostPaid .this)),
    ("their additional cost was paid", .castPred (.additionalCostPaid .this)),
    ("it's cast using teamwork", .castPred (.teamworkPaid .this)),
    ("this spell's mayhem cost was paid", .castPred (.mayhemPaid .this)),
    ("its mayhem cost was paid", .castPred (.mayhemPaid .this)),
    ("this spell was cast for its mayhem cost", .castPred (.mayhemPaid .this)),
    ("this spell was cast using web-slinging", .castPred (.webSlingingPaid .this)),
    ("this permanent was cast using web-slinging", .castPred (.webSlingingPaid .this)),
    ("this creature was cast using web-slinging", .castPred (.webSlingingPaid .this)),
    ("it was cast using web-slinging", .castPred (.webSlingingPaid .this)),
    ("they were cast using web-slinging", .castPred (.webSlingingPaid .this)),
    ("he was cast using web-slinging", .castPred (.webSlingingPaid .this)),
    ("she was cast using web-slinging", .castPred (.webSlingingPaid .this)),
    ("this spell was cast using enweb", .castPred (.webSlingingPaid .this)),
    ("this spell's warp cost was paid", .castPred (.warpPaid .this)),
    ("this permanent's warp cost was paid", .castPred (.warpPaid .this)),
    ("this creature's warp cost was paid", .castPred (.warpPaid .this)),
    ("its warp cost was paid", .castPred (.warpPaid .this)),
    ("this spell was cast for its warp cost", .castPred (.warpPaid .this)),
    ("this permanent was cast for its warp cost", .castPred (.warpPaid .this)),
    ("this creature was cast for its warp cost", .castPred (.warpPaid .this)),
    ("it was cast for its warp cost", .castPred (.warpPaid .this)),
    ("this spell's freerunning cost was paid", .castPred (.freerunningPaid .this)),
    ("this permanent's freerunning cost was paid", .castPred (.freerunningPaid .this)),
    ("this creature's freerunning cost was paid", .castPred (.freerunningPaid .this)),
    ("its freerunning cost was paid", .castPred (.freerunningPaid .this)),
    ("this spell was cast for its freerunning cost", .castPred (.freerunningPaid .this)),
    ("this permanent was cast for its freerunning cost", .castPred (.freerunningPaid .this)),
    ("this creature was cast for its freerunning cost", .castPred (.freerunningPaid .this)),
    ("it was cast for its freerunning cost", .castPred (.freerunningPaid .this)),
    ("this spell's surge cost was paid", .castPred (.surgePaid .this)),
    ("this permanent's surge cost was paid", .castPred (.surgePaid .this)),
    ("this creature's surge cost was paid", .castPred (.surgePaid .this)),
    ("its surge cost was paid", .castPred (.surgePaid .this)),
    ("this spell was cast for its surge cost", .castPred (.surgePaid .this)),
    ("this permanent was cast for its surge cost", .castPred (.surgePaid .this)),
    ("this creature was cast for its surge cost", .castPred (.surgePaid .this)),
    ("it was cast for its surge cost", .castPred (.surgePaid .this)),
    ("this spell's prowl cost was paid", .castPred (.prowlPaid .this)),
    ("this permanent's prowl cost was paid", .castPred (.prowlPaid .this)),
    ("this creature's prowl cost was paid", .castPred (.prowlPaid .this)),
    ("its prowl cost was paid", .castPred (.prowlPaid .this)),
    ("this spell was cast for its prowl cost", .castPred (.prowlPaid .this)),
    ("this permanent was cast for its prowl cost", .castPred (.prowlPaid .this)),
    ("this creature was cast for its prowl cost", .castPred (.prowlPaid .this)),
    ("it was cast for its prowl cost", .castPred (.prowlPaid .this)),
    ("this spell's emerge cost was paid", .castPred (.emergePaid .this)),
    ("this permanent's emerge cost was paid", .castPred (.emergePaid .this)),
    ("this creature's emerge cost was paid", .castPred (.emergePaid .this)),
    ("its emerge cost was paid", .castPred (.emergePaid .this)),
    ("this spell was cast for its emerge cost", .castPred (.emergePaid .this)),
    ("this permanent was cast for its emerge cost", .castPred (.emergePaid .this)),
    ("this creature was cast for its emerge cost", .castPred (.emergePaid .this)),
    ("it was cast for its emerge cost", .castPred (.emergePaid .this)),
    ("it emerged", .castPred (.emergePaid .this)),
    ("this creature emerged", .castPred (.emergePaid .this)),
    ("this permanent emerged", .castPred (.emergePaid .this)),
    ("this spell was cast using its jump-start ability", .castPred (.jumpStartPaid .this)),
    ("this card was cast using its jump-start ability", .castPred (.jumpStartPaid .this)),
    ("it was cast using its jump-start ability", .castPred (.jumpStartPaid .this)),
    ("this spell was cast using jump-start", .castPred (.jumpStartPaid .this)),
    ("it was cast using jump-start", .castPred (.jumpStartPaid .this)),
    ("this spell was cast for its flashback cost", .castPred (.flashbackPaid .this)),
    ("it was cast for its flashback cost", .castPred (.flashbackPaid .this)),
    ("this spell's madness cost was paid", .castPred (.madnessPaid .this)),
    ("its madness cost was paid", .castPred (.madnessPaid .this)),
    ("this spell was cast for its madness cost", .castPred (.madnessPaid .this)),
    ("it was cast for its madness cost", .castPred (.madnessPaid .this)),
    ("they aren't attacking you", .not (.playerPred .attackingPlayer .attackingYouDirectly)),
    ("that player isn't attacking you", .not (.playerPred .attackingPlayer .attackingYouDirectly)),
    ("the attacking player isn't attacking you", .not (.playerPred .attackingPlayer .attackingYouDirectly)),
    ("not (the attacking player is attacking you)", .not (.playerPred .attackingPlayer .attackingYouDirectly)),
    ("the attacking player is attacking you", .playerPred .attackingPlayer .attackingYouDirectly),
    ("this permanent was cast using enweb", .castPred (.webSlingingPaid .this)),
    ("this creature was cast using enweb", .castPred (.webSlingingPaid .this)),
    ("it was cast using enweb", .castPred (.webSlingingPaid .this)),
    ("they were cast using enweb", .castPred (.webSlingingPaid .this)),
    ("he was cast using enweb", .castPred (.webSlingingPaid .this)),
    ("she was cast using enweb", .castPred (.webSlingingPaid .this)),
    ("you've played a land or cast a spell this turn from anywhere other than your hand",
      .any #[.turnHistory (.eventOccurredThisTurn .you (.playedLand (.hasType .land) (some .hand))),
             .turnHistory (.eventOccurredThisTurn .you (.castSpell .anyObject (some .hand)))]),
    ("you played a land or cast a spell this turn from anywhere other than your hand",
      .any #[.turnHistory (.eventOccurredThisTurn .you (.playedLand (.hasType .land) (some .hand))),
             .turnHistory (.eventOccurredThisTurn .you (.castSpell .anyObject (some .hand)))]),
    ("you cast this spell from anywhere other than your hand", .castPred (.castByYouFromOtherThanHand .this)),
    ("this spell was cast from anywhere other than your hand", .castPred (.castByYouFromOtherThanHand .this)),
    ("you cast it from anywhere other than your hand", .castPred (.castByYouFromOtherThanHand .triggerSubject)),
    ("this permanent dealt damage to it this turn", Condition.triggerSubjectMatches (.history .wasDealtDamageByThisThisTurn)),
    ("this creature dealt damage to it this turn", Condition.triggerSubjectMatches (.history .wasDealtDamageByThisThisTurn)),
    ("you've cast them", .all #[.exists .this, .forAll .this .wasCast]),
    ("you cast them", .all #[.exists .this, .forAll .this .wasCast]),
    ("you've done all four this turn", .all #[
      .turnHistory (.eventOccurredThisTurn .you (.bent .waterbend)),
      .turnHistory (.eventOccurredThisTurn .you (.bent .earthbend)),
      .turnHistory (.eventOccurredThisTurn .you (.bent .firebend)),
      .turnHistory (.eventOccurredThisTurn .you (.bent .airbend))
    ]),
    ("you've waterbent, earthbent, firebent, and airbent this turn", .all #[
      .turnHistory (.eventOccurredThisTurn .you (.bent .waterbend)),
      .turnHistory (.eventOccurredThisTurn .you (.bent .earthbend)),
      .turnHistory (.eventOccurredThisTurn .you (.bent .firebend)),
      .turnHistory (.eventOccurredThisTurn .you (.bent .airbend))
    ]),
    ("you've waterbent this turn", .turnHistory (.eventOccurredThisTurn .you (.bent .waterbend))),
    ("you waterbent this turn", .turnHistory (.eventOccurredThisTurn .you (.bent .waterbend))),
    ("you've earthbent this turn", .turnHistory (.eventOccurredThisTurn .you (.bent .earthbend))),
    ("you earthbent this turn", .turnHistory (.eventOccurredThisTurn .you (.bent .earthbend))),
    ("you've firebent this turn", .turnHistory (.eventOccurredThisTurn .you (.bent .firebend))),
    ("you firebent this turn", .turnHistory (.eventOccurredThisTurn .you (.bent .firebend))),
    ("a permanent with an oil counter on it was put into a graveyard this turn",
      .turnHistory (.eventOccurredThisTurn .any (.permanentDied (.counterCount (some .oil) .ge (.const 1))))),
    ("an oil counter was removed from a permanent you controlled this turn",
      .turnHistory (.counterRemovedFromControlledThisTurn .you .oil)),
    ("there are nine or more lands with different names among the basic, sphere, and locus lands you control",
      .cmp .ge (.aggregate .countDistinct .name (.inZones .battlefield (.all #[.hasType .land, .any #[.hasSupertype .basic, .hasSubtype (.literal .sphere), .hasSubtype (.literal .locus)], .controlledBy .you]))) (.const 9)),
    ("the number of differently named lands you control basic permanents or spheres or locus is 9 or greater",
      .cmp .ge (.aggregate .countDistinct .name (.inZones .battlefield (.all #[.hasType .land, .any #[.hasSupertype .basic, .hasSubtype (.literal .sphere), .hasSubtype (.literal .locus)], .controlledBy .you]))) (.const 9)),
    ("you've airbent this turn", .turnHistory (.eventOccurredThisTurn .you (.bent .airbend))),
    ("you airbent this turn", .turnHistory (.eventOccurredThisTurn .you (.bent .airbend))),
    ("this artifact is untapped", .exists (.filter .this (.tapped false))),
    ("this permanent is untapped", .exists (.filter .this (.tapped false))),
    ("this creature is untapped", .exists (.filter .this (.tapped false))),
    ("it is untapped", .exists (.filter .this (.tapped false))),
    ("it's untapped", .exists (.filter .this (.tapped false))),
    ("it has greater power than this permanent", .all #[.exists .triggerSubject, .cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this)]),
    ("it has greater power than this creature", .all #[.exists .triggerSubject, .cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this)]),
    ("it has greater power or toughness than this permanent", .all #[.exists .triggerSubject, .any #[.cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this), .cmp .gt (.objectStat .toughness .triggerSubject) (.objectStat .toughness .this)]]),
    ("it has greater power or toughness than this creature", .all #[.exists .triggerSubject, .any #[.cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this), .cmp .gt (.objectStat .toughness .triggerSubject) (.objectStat .toughness .this)]]),
    ("that creature has greater power or toughness than this permanent", .all #[.exists .triggerSubject, .any #[.cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this), .cmp .gt (.objectStat .toughness .triggerSubject) (.objectStat .toughness .this)]]),
    ("that creature has greater power or toughness than this creature", .all #[.exists .triggerSubject, .any #[.cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this), .cmp .gt (.objectStat .toughness .triggerSubject) (.objectStat .toughness .this)]]),
    ("it doesn't have the same name as another creature you control or a creature card in your graveyard", .not (.any #[.exists (.inZones .battlefield (.all #[.otherThan .triggerSubject, .hasType .creature, .controlledBy .you, .shares .name .triggerSubject])), .exists (.inZones .yourGraveyard (.all #[.hasType .creature, .isKind .card, .shares .name .triggerSubject]))])),
    ("it's your turn", .isYourTurn),
    ("it is your turn", .isYourTurn),
    ("it's not your turn", .not .isYourTurn),
    ("it is not your turn", .not .isYourTurn),
    ("it's not their turn", .not (.playerPred (.triggerPlayer .caster) .isActivePlayer)),
    ("it is not their turn", .not (.playerPred (.triggerPlayer .caster) .isActivePlayer)),
    ("you haven't activated an exhaust ability this turn", .not (.turnHistory (.eventOccurredThisTurn .you .activatedExhaust))),
    ("you have not activated an exhaust ability this turn", .not (.turnHistory (.eventOccurredThisTurn .you .activatedExhaust))),
    ("it's your main phase", .all #[.isYourTurn, .any #[.duringPhase .precombatMain, .duringPhase .postcombatMain]]),
    ("it is your main phase", .all #[.isYourTurn, .any #[.duringPhase .precombatMain, .duringPhase .postcombatMain]]),
    ("it isn't your main phase", .not (.all #[.isYourTurn, .any #[.duringPhase .precombatMain, .duringPhase .postcombatMain]])),
    ("it's not your main phase", .not (.all #[.isYourTurn, .any #[.duringPhase .precombatMain, .duringPhase .postcombatMain]])),
    ("it is not your main phase", .not (.all #[.isYourTurn, .any #[.duringPhase .precombatMain, .duringPhase .postcombatMain]])),
    ("it's night", .isNight),
    ("it is night", .isNight),
    ("it's day", .not .isNight),
    ("it is day", .not .isNight),
    ("you do", .stepSucceeded ⟨0⟩),
    ("it's the first combat phase of the turn", .isFirstCombatPhaseOfTurn),
    ("it is the first combat phase of the turn", .isFirstCombatPhaseOfTurn),
    ("it's the first combat phase of your turn", .all #[.isYourTurn, .isFirstCombatPhaseOfTurn]),
    ("it is the first combat phase of your turn", .all #[.isYourTurn, .isFirstCombatPhaseOfTurn]),
    ("it had one or more counters on it", .exists (.filter .this (.counterCount none .ge (.const 1)))),
    ("it has one or more counters on it", .exists (.filter .this (.counterCount none .ge (.const 1)))),
    ("it's a combat phase", .duringPhase .combat),
    ("it is a combat phase", .duringPhase .combat),
    ("it's the combat phase", .duringPhase .combat),
    ("it is the combat phase", .duringPhase .combat),
    ("during the combat phase", .duringPhase .combat),
    ("it's during the combat phase", .duringPhase .combat),
    ("you have the city's blessing", .playerPred .you (.hasDesignation .citysBlessing)),
    ("you have an enduring story", .playerPred .you (.hasDesignation .enduringStory)),
    ("you have a full party", .playerPred .you .hasFullParty),
    ("you don't have a full party", .not (.playerPred .you .hasFullParty)),
    ("an opponent has a full party", .playerPred (.matching .opponent .hasFullParty) .any),
    ("a player has a full party", .playerPred (.matching .anyPlayer .hasFullParty) .any),
    ("no player has a full party", .not (.playerPred (.matching .anyPlayer .hasFullParty) .any)),
    ("no opponent has a full party", .not (.playerPred (.matching .opponent .hasFullParty) .any)),
    ("its blitz cost was paid", .castPred (.blitzPaid .this)),
    ("that creature was blitzed", .castPred (.blitzPaid .triggerSubject)),
    ("any of those creatures have power or toughness equal to the chosen number",
      .exists (.filter .triggerSubject (.any #[.stat .power .eq .chosenNumberOnSource false, .stat .toughness .eq .chosenNumberOnSource false]))),
    ("there is that object matching permanent with power or toughness the chosen number",
      .exists (.filter .triggerSubject (.any #[.stat .power .eq .chosenNumberOnSource false, .stat .toughness .eq .chosenNumberOnSource false]))),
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
    ("this creature was kicked", .castPred (.wasKicked .this)),
    ("this permanent was kicked", .castPred (.wasKicked .this)),
    ("it was kicked", .castPred (.wasKicked .this)),
    ("this spell was bargained", .castPred (.wasBargained .this)),
    ("this creature was bargained", .castPred (.wasBargained .this)),
    ("this permanent was bargained", .castPred (.wasBargained .this)),
    ("it was bargained", .castPred (.wasBargained .this)),
    ("it's bargained", .castPred (.wasBargained .this)),
    ("it is bargained", .castPred (.wasBargained .this)),
    ("this spell is bargained", .castPred (.wasBargained .this)),
    ("this spell wasn't bargained", .not (.castPred (.wasBargained .this))),
    ("it wasn't bargained", .not (.castPred (.wasBargained .this))),
    ("it isn't bargained", .not (.castPred (.wasBargained .this))),
    ("this spell was foretold", .castPred (.wasForetold .this)),
    ("it was foretold", .castPred (.wasForetold .this)),
    ("its power is greater than each other creature's power",
      .forAll (.inZones .battlefield (.all #[.hasType .creature, .otherThan .triggerSubject]))
        (.stat .power .lt (.objectStat .power .triggerSubject))),
    ("the gift was promised", .castPred (.giftPromised .this)),
    ("its gift was promised", .castPred (.giftPromised .this)),
    ("the gift wasn't promised", .not (.castPred (.giftPromised .this))),
    ("its gift wasn't promised", .not (.castPred (.giftPromised .this))),
    ("its offspring cost was paid", .castPred (.offspringPaid .this)),
    ("this creature's offspring cost was paid", .castPred (.offspringPaid .this)),
    ("this spell's offspring cost was paid", .castPred (.offspringPaid .this)),
    ("offspring was paid", .castPred (.offspringPaid .this)),
    ("you gained or lost life this turn",
      .any #[.turnHistory (.eventOccurredThisTurn .you (.gainedLife 1)),
             .turnHistory (.eventOccurredThisTurn .you (.lostLife 1))]),
    ("you gained and lost life this turn",
      .all #[.turnHistory (.eventOccurredThisTurn .you (.gainedLife 1)),
             .turnHistory (.eventOccurredThisTurn .you (.lostLife 1))]),
    ("its impending cost was paid", .castPred (.impendingPaid .this)),
    ("this permanent's impending cost was paid", .castPred (.impendingPaid .this)),
    ("its teamwork cost was paid", .castPred (.teamworkPaid .this)),
    ("this spell's teamwork cost was paid", .castPred (.teamworkPaid .this)),
    ("teamwork was paid", .castPred (.teamworkPaid .this)),
    ("this spell was cast using teamwork", .castPred (.teamworkPaid .this)),
    ("it was cast using teamwork", .castPred (.teamworkPaid .this)),
    ("its sneak cost was paid", .castPred (.sneakPaid .this false)),
    ("its sneak cost was paid this turn", .castPred (.sneakPaid .this true)),
    ("this spell's sneak cost was paid", .castPred (.sneakPaid .this false)),
    ("this creature's sneak cost was paid", .castPred (.sneakPaid .this false)),
    ("this permanent's sneak cost was paid", .castPred (.sneakPaid .this false)),
    ("sneak was paid", .castPred (.sneakPaid .this false)),
    ("the amount of mana spent to cast it was less than its mana value",
      .cmp .lt (.manaSpent .triggerSubject false) (.objectStat .manaValue .triggerSubject)),
    ("the amount of mana spent to cast that spell was less than its mana value",
      .cmp .lt (.manaSpent .triggerSubject false) (.objectStat .manaValue .triggerSubject)),
    ("the amount of mana spent to cast that object was less than its mana value",
      .cmp .lt (.manaSpent .triggerSubject false) (.objectStat .manaValue .triggerSubject)),
    ("the amount of mana spent to cast that object is less than that object's mana value",
      .cmp .lt (.manaSpent .triggerSubject false) (.objectStat .manaValue .triggerSubject)),
    ("mana spent to cast that object is less than that object's mana value",
      .cmp .lt (.manaSpent .triggerSubject false) (.objectStat .manaValue .triggerSubject)),
    ("its beam me up cost was paid", .castPred (.beamMeUpPaid .this)),
    ("beam me up was paid", .castPred (.beamMeUpPaid .this)),
    ("this spell was cast using beam me up", .castPred (.beamMeUpPaid .this)),
    ("it was cast using beam me up", .castPred (.beamMeUpPaid .this)),
    ("mana from a treasure was spent to cast this spell", .castPred (.manaSpentMatches .fromTreasure .this)),
    ("mana from a treasure was spent to cast it", .castPred (.manaSpentMatches .fromTreasure .this)),
    ("{s} was spent to cast this spell", .castPred (.manaSpentMatches .fromSnow .this)),
    ("{s} was spent to cast it", .castPred (.manaSpentMatches .fromSnow .this)),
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
    ("your speed is 4", .cmp .ge (.playerMetric .speed .you) (.const 4)),
    ("your speed is 4 or greater", .cmp .ge (.playerMetric .speed .you) (.const 4)),
    ("you don't have max speed", .not (.cmp .ge (.playerMetric .speed .you) (.const 4))),
    ("your speed isn't 4", .not (.cmp .ge (.playerMetric .speed .you) (.const 4))),
    ("your speed is not 4", .not (.cmp .ge (.playerMetric .speed .you) (.const 4))),
    ("another player spent mana to cast it", .castPred (.manaSpentMatches .byAnotherPlayer .this)),
    ("another player spent mana to cast this spell", .castPred (.manaSpentMatches .byAnotherPlayer .this)),
    ("this spell has {x} in its mana cost", .castPred (.hasXInManaCost .this)),
    ("a card is exiled with this land", .exists (.linkedExile .this)),
    ("a card is exiled with this permanent", .exists (.linkedExile .this)),
    ("a card is exiled with it", .exists (.linkedExile .this)),
    ("the modified creature was sacrificed", .exists (.filter .costPaidObjects .isModified)),
    ("the sacrificed creature was modified", .exists (.filter .costPaidObjects .isModified)),
    ("this optional effect hasn't been used this turn", .not (.turnHistory (.nthResolutionThisTurn 1))),
    ("this is the first time this ability has resolved this turn", .turnHistory (.nthResolutionThisTurn 1)),
    ("this is the second time this ability has resolved this turn", .turnHistory (.nthResolutionThisTurn 2)),
    ("it's the second time", .turnHistory (.nthResolutionThisTurn 2)),
    ("this is the third time this ability has resolved this turn", .turnHistory (.nthResolutionThisTurn 3)),
    ("it's the third time", .turnHistory (.nthResolutionThisTurn 3)),
    ("this is the fourth time this ability has resolved this turn", .turnHistory (.nthResolutionThisTurn 4)),
    ("it's the fourth time", .turnHistory (.nthResolutionThisTurn 4)),
    ("it's the first end step of the turn", .isFirstStepOfTurn .end),
    ("it's your first, second, or third turn of the game", .cmp .le (.playerMetric .turnsTakenThisGame .you) (.const 3)),
    ("a player's life total is less than or equal to half their starting life total",
      .playerPred (.matching .anyPlayer (.lifeLeHalfStarting false)) .any),
    ("a player has life total less than or equal to half their starting life total",
      .playerPred (.matching .anyPlayer (.lifeLeHalfStarting false)) .any),
    ("a player's life total is less than half their starting life total",
      .playerPred (.matching .anyPlayer (.lifeLeHalfStarting true)) .any),
    ("a player has life total less than half their starting life total",
      .playerPred (.matching .anyPlayer (.lifeLeHalfStarting true)) .any),
    ("that player has less than half their starting life total",
      .playerPred .activePlayer (.lifeLeHalfStarting true)),
    ("the active player has life total less than half their starting life total",
      .playerPred .activePlayer (.lifeLeHalfStarting true)),
    ("you control a creature with the greatest power among creatures on the battlefield",
      .exists (.filter (.extremum .max .power (.inZones .battlefield (.hasType .creature))) (.controlledBy .you))),
    ("you control the creature with the greatest power or tied for the greatest power",
      .exists (.filter (.extremum .max .power (.inZones .battlefield (.hasType .creature))) (.controlledBy .you))),
    ("you've cast both a creature spell and a noncreature spell this turn",
      .all #[.turnHistory (.eventOccurredThisTurn .you (.castSpell (.hasType .creature))),
             .turnHistory (.eventOccurredThisTurn .you (.castSpell (.not (.hasType .creature))))]),
    ("a card left your graveyard this turn",
      .turnHistory (.eventOccurredThisTurn .you (.cardLeftGraveyard (.isKind .card)))),
    ("you created a token this turn",
      .cmp .ge (.countTurnEvents .createdTokens .you .anyObject) (.const 1)),
    ("you created one or more tokens this turn",
      .cmp .ge (.countTurnEvents .createdTokens .you .anyObject) (.const 1)),
    ("you attacked with a commander this turn",
      .cmp .ge (.countTurnEvents .attacked .you .isCommander) (.const 1)),
    ("it's attacking the player with the most life or tied for most life",
      .exists (.filter .this (.combatRole (.attackingPlayer (.matching .anyPlayer .mostLife))))),
    ("it is attacking the player with the most life or tied for most life",
      .exists (.filter .this (.combatRole (.attackingPlayer (.matching .anyPlayer .mostLife))))),
    ("it targets a permanent or player",
      .any #[.exists (.filter .triggerSubject (.targets (.object (.inZones .battlefield .anyObject)))),
             .exists (.filter .triggerSubject (.targets (.player (.matching .anyPlayer .any))))]),
    ("it's the first time counters have been put on that creature this turn",
      .exists (.filter .triggerSubject (.history .firstCounterPutThisTurn))),
    ("it is the first time counters have been put on that creature this turn",
      .exists (.filter .triggerSubject (.history .firstCounterPutThisTurn))),
    ("no spells were cast last turn", .turnHistory .noSpellsCastLastTurn),
    ("a player cast two or more spells last turn", .turnHistory (.anyPlayerCastMinSpellsLastTurn 2)),
    ("that player has no cards in hand", .cmp .eq (.playerMetric .handSize (.triggerPlayer .actor)) (.const 0)),
    ("that player has no cards in their hand", .cmp .eq (.playerMetric .handSize (.triggerPlayer .actor)) (.const 0)),
    ("this creature is paired with another creature", .thisMatches .isPaired),
    ("this permanent is paired with another creature", .thisMatches .isPaired),
    ("it is paired with another creature", .thisMatches .isPaired),
    ("it's paired with another creature", .thisMatches .isPaired),
    ("you are way behind", .playerPred .you .isWayBehind),
    ("you're way behind", .playerPred .you .isWayBehind),
    ("you is way behind", .playerPred .you .isWayBehind),
    ("you are the starting player", .playerPred .you .isStartingPlayer),
    ("you're the starting player", .playerPred .you .isStartingPlayer),
    ("you were the starting player", .playerPred .you .isStartingPlayer),
    ("you is the starting player", .playerPred .you .isStartingPlayer),
    ("you weren't the starting player", .not (.playerPred .you .isStartingPlayer)),
    ("you aren't the starting player", .not (.playerPred .you .isStartingPlayer)),
    ("you're not the starting player", .not (.playerPred .you .isStartingPlayer)),
    ("you have the initiative", .playerPred .you (.hasDesignation .initiative)),
    ("you don't have the city's blessing", .not (.playerPred .you (.hasDesignation .citysBlessing))),
    ("you have an {e}", .cmp .ge (.playerMetric (.counterCount .energy) .you) (.const 1)),
    ("you have {e}", .cmp .ge (.playerMetric (.counterCount .energy) .you) (.const 1)),
    ("it was played from your hand", .exists (.filter .this (.history .playedFromHand))),
    ("this land was played from your hand", .exists (.filter .this (.history .playedFromHand))),
    ("this permanent was played from your hand", .exists (.filter .this (.history .playedFromHand))),
    ("it escaped", .castPred (.escapePaid .this)),
    ("this creature escaped", .castPred (.escapePaid .this)),
    ("this permanent escaped", .castPred (.escapePaid .this)),
    ("this spell escaped", .castPred (.escapePaid .this)),
    ("this artifact escaped", .castPred (.escapePaid .this)),
    ("this enchantment escaped", .castPred (.escapePaid .this)),
    ("this planeswalker escaped", .castPred (.escapePaid .this)),
    ("it didn't escape", .not (.castPred (.escapePaid .this))),
    ("this creature didn't escape", .not (.castPred (.escapePaid .this))),
    ("this permanent didn't escape", .not (.castPred (.escapePaid .this))),
    ("no mana was spent to cast it", .cmp .eq (.manaSpent .triggerSubject false) (.const 0)),
    ("no mana was spent to cast them", .cmp .eq (.manaSpent .triggerSubject false) (.const 0)),
    ("no mana was spent to cast that spell", .cmp .eq (.manaSpent .triggerSubject false) (.const 0)),
    ("no mana was spent to cast that object", .cmp .eq (.manaSpent .triggerSubject false) (.const 0)),
    ("that player attacked you during their last turn", .turnHistory .playerAttackedYouLastTurn),
    ("it has any abilities other than keywords", .exists (.filter (.target 0) (.isKind .hasNonKeywordAbility))),
    ("it has an ability that isn't a keyword ability", .exists (.filter (.target 0) (.isKind .hasNonKeywordAbility))),
    ("it shares a mana value with one or more uncrossed digits in the chosen number", .matchesUncrossedDigit .triggerSubject),
    ("you own a card in exile that has an adventure", .exists (.inZones .exile (.all #[.isKind .card, .ownedBy .you, .hasAdventure]))),
    ("you were the monarch as the turn began", .turnHistory (.wasMonarchAtTurnStart .you)),
    ("you planeswalked to this permanent this turn", .turnHistory (.planeswalkedToThisThisTurn .you)),
    ("you planeswalked to this plane this turn", .turnHistory (.planeswalkedToThisThisTurn .you)),
    ("you planeswalked to ~ this turn", .turnHistory (.planeswalkedToThisThisTurn .you))
  ]

@[noinline] private def parseGeneralMidCond? (s : String) (sl : LowerSlice) : Option Condition := Id.run do
  if let some rest := sl.dropPrefixLow? "it had " then
    if let some ctrStr := dropSuffixCI? rest " on it" then
      let ws := (splitWords ctrStr).toList.map lower
      match CounterKind.matchPhrase ws with
      | some (1, k, consumed) =>
        if consumed == ws.length then
          return some (Condition.triggerSubjectMatches (.counterCount (some k) .ge (.const 1)))
      | _ => pure ()
  if let some rest := sl.dropPrefixLow? "there are " then
    if let some (cntStr, objsStr) := splitFirstCI? rest " or more different kinds of counters among " then
      match parseNatWord? cntStr, parseObjectExpr? objsStr with
      | some n, some objs => return some (.cmp .ge (.counterKindCount objs) (.const (Int.ofNat n)))
      | _, _ => pure ()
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
      if let some (cntStr, ctrTail) := splitFirstCI? hasRest " or fewer " then
        if let some ctrStr := (dropSuffixCI? ctrTail " counters on it").orElse
            (fun _ => dropSuffixCI? ctrTail " counters") then
          let ctrWords := (splitWords ctrStr).toList.map lower
          match parseValueExpr cntStr, CounterKind.ofPrefix ctrWords with
          | some v, some (k, consumed) =>
            if consumed == ctrWords.length then
              return some (.cmp .le (.counterCount (some k) .this) v)
          | _, _ => pure ()
      if let some afterFewer := dropPrefixCI? hasRest "fewer than " then
        if let some ctrTail := (dropSuffixCI? afterFewer " counters on it").orElse
            (fun _ => dropSuffixCI? afterFewer " counters") then
          let ws := (splitWords ctrTail).toList
          match ws with
          | cntW :: ctrRest =>
            let ctrWords := ctrRest.map lower
            match parseValueExpr cntW, CounterKind.ofPrefix ctrWords with
            | some v, some (k, consumed) =>
              if consumed == ctrWords.length then
                return some (.cmp .lt (.counterCount (some k) .this) v)
            | _, _ => pure ()
          | _ => pure ()
  if let some (cntStr, afterEx) := sl.splitFirstLow? " or more cards have been exiled with " false then
    if parseSimpleObjectExpr? afterEx == some .this then
      if let some v := parseValueExpr cntStr then
        return some (.cmp .ge (.aggregate .count .one (.linkedExile .this)) v)
  if let some rest := sl.dropPrefixLow? "all " then
    for (sfx, ch) in [
        (" share a card type", SharedCharacteristic.cardType),
        (" share a permanent type", SharedCharacteristic.permanentType),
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
  if let some rest := sl.dropPrefixLow? "a player cast " then
    if let some nStr := dropSuffixCI? rest " or more spells last turn" then
      if let some n := parseNatWord? nStr then
        return some (.turnHistory (.anyPlayerCastMinSpellsLastTurn n))
  if let some rest := sl.dropPrefixLow? "each player has " then
    if let some boundStr := dropSuffixCI? rest " life" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.playerPred .eachPlayer (.metric .life op v))
  if let some rest := sl.dropPrefixLow? "you've cycled a card named " then
    if let some (nmStr, timesPart) := splitFirstCI? rest " " then
      -- Match `"<name> <N> or more times this game"` (scanning from the right for `" or more times this game"`)
      if let some preTimes := dropSuffixCI? rest " or more times this game" then
        let tws := splitWords preTimes
        if htws : tws.size >= 2 then
          if let some n := parseNatWord? tws[tws.size - 1] then
            let cardNm := String.intercalate " " (tws.extract 0 (tws.size - 1)).toList
            return some (.cmp .ge (.cycledNamedCountThisGame .you (.literal (cleanClause cardNm))) (.const (Int.ofNat n)))
      let _ := (nmStr, timesPart)
  if let some rest := sl.dropPrefixLow? "you have fewer than " then
    if let some nStr := (dropSuffixCI? rest " cards in hand").orElse (fun _ => dropSuffixCI? rest " cards in your hand") then
      if let some n := parseNatWord? nStr then
        return some (.cmp .lt (.playerMetric .handSize .you) (.const (Int.ofNat n)))
  -- Step / phase checks.
  for pfx in #["it's after the ", "after the ", "after their "] do
    if let some rest := sl.dropPrefixLow? pfx then
      if let some st := parseStep? rest then
        return some (.afterStep st)
  if let some (objStr, _) := sl.splitFirstLow? "'s mana value matches an uncrossed digit on " false then
    let objLow := lower (cleanClause objStr)
    if objLow == "that object" || objLow == "that permanent" || objLow == "that spell" || objLow == "that card" then
      return some (.matchesUncrossedDigit .triggerSubject)
    if let some obj := parseObjectExpr? objStr then
      return some (.matchesUncrossedDigit obj)
  if let some objStr := sl.dropSuffixLow? " are the exact same colors" then
    if let some objs := parseObjectExpr? objStr then
      return some (.sameColorSet objs)
  if let some rest := sl.dropPrefixLow? "cleave bracket " then
    if let some idxStr := dropSuffixCI? rest " was removed" then
      if let some idx := idxStr.trimAscii.copy.toNat? then
        return some (.castPred (.cleaveBracketRemoved idx .this))
  for pfx in #["it's the ", "during the ", "during "] do
    if let some rest := sl.dropPrefixLow? pfx then
      match parseStepOrPhase? rest with
      | some (.step st) => return some (.duringStep st)
      | some (.phase ph) => return some (.duringPhase ph)
      | none => pure ()
  -- Baleful Mastery: `"the {1}{B} cost was paid"`
  if let some preCost := sl.dropPrefixLow? "the " then
    if let some mcStr := dropSuffixCI? preCost " cost was paid" then
      let mcClean := mcStr.trimAscii.copy
      if mcClean.startsWith "{" && mcClean.endsWith "}" then
        return some (.castPred (.selfAltCostPaid .this))
  -- Cast context (`<color> mana was spent to cast this spell`, `{W}{W} was spent to cast it`, `{C} wasn't spent to cast it`, `kicked with its {cost} kicker`, `cast from <zone>`).
  if let some pre := (sl.dropPrefixLow? "it was kicked with its ").orElse
      (fun _ => sl.dropPrefixLow? "this spell was kicked with its ") then
    if let some mcStr := dropSuffixCI? pre " kicker" then
      let mcClean := mcStr.trimAscii.copy
      if mcClean.startsWith "{" && mcClean.endsWith "}" then
        -- Parse concrete mana cost without importing CostGrammar (ExprConditionGeneral is below CostGrammar).
        let rec parseSimpleMc (left : String) (acc : Array ManaSymbol) : Option ManaCost :=
          if left.isEmpty then if acc.isEmpty then none else some { symbols := acc }
          else if !left.startsWith "{" then none
          else
            match (left.drop 1).copy.splitOn "}" with
            | head :: rest =>
              let sym := head.trimAscii.copy.map Char.toUpper
              let after := (String.intercalate "}" rest).trimAscii.copy
              let s? : Option ManaSymbol :=
                match sym with
                | "W" => some (.colored .white) | "U" => some (.colored .blue)
                | "B" => some (.colored .black) | "R" => some (.colored .red)
                | "G" => some (.colored .green) | "C" => some .colorless
                | "X" => some .x | "S" => some .snow
                | _ => if !sym.isEmpty && sym.all Char.isDigit then sym.toNat?.map .generic else none
              match s? with
              | some ms => if after.length < left.length then parseSimpleMc after (acc.push ms) else none
              | none => none
            | [] => none
        termination_by left.length
        if let some mc := parseSimpleMc mcClean #[] then
          return some (.castPred (.wasKickedWith mc .this))
  if let some pre := (sl.dropPrefixLow? "you've paid or lost ").orElse
      (fun _ => sl.dropPrefixLow? "you paid or lost ") then
    if let some nStr := dropSuffixCI? pre " or more {e} this turn" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.playerMetric (.countersLostThisTurn .energy) .you) (.const (Int.ofNat n)))
  if let some pre := (sl.dropSuffixLow? " wasn't spent to cast it").orElse
      (fun _ => sl.dropSuffixLow? " wasn't spent to cast this spell") then
    let preTrim := pre.trimAscii.copy
    if preTrim.startsWith "{" && preTrim.endsWith "}" then
      let mut left := preTrim
      let mut mts : Array ManaType := #[]
      let mut ok := true
      while !left.isEmpty && ok do
        if !left.startsWith "{" then ok := false
        else
          match (left.drop 1).copy.splitOn "}" with
          | head :: rest =>
            let mt? : Option ManaType :=
              match head.trimAscii.copy.map Char.toUpper with
              | "W" => some (.colored .white) | "U" => some (.colored .blue)
              | "B" => some (.colored .black) | "R" => some (.colored .red)
              | "G" => some (.colored .green) | "C" => some .colorless | _ => none
            match mt? with
            | some mt => mts := mts.push mt; left := (String.intercalate "}" rest).trimAscii.copy
            | none => ok := false
          | [] => ok := false
      if ok && !mts.isEmpty then
        return some (.not (.castPred (.manaSpentMatches (.manaTypes mts) .this)))
  if let some pre := (sl.dropSuffixLow? " was spent to cast it").orElse
      (fun _ => sl.dropSuffixLow? " was spent to cast this spell") then
    let preTrim := pre.trimAscii.copy
    if preTrim.startsWith "{" && preTrim.endsWith "}" then
      let mut left := preTrim
      let mut mts : Array ManaType := #[]
      let mut ok := true
      while !left.isEmpty && ok do
        if !left.startsWith "{" then
          ok := false
        else
          match (left.drop 1).copy.splitOn "}" with
          | head :: rest =>
            let mt? : Option ManaType :=
              match head.trimAscii.copy.map Char.toUpper with
              | "W" => some (.colored .white)
              | "U" => some (.colored .blue)
              | "B" => some (.colored .black)
              | "R" => some (.colored .red)
              | "G" => some (.colored .green)
              | "C" => some .colorless
              | _ => none
            match mt? with
            | some mt =>
              mts := mts.push mt
              left := (String.intercalate "}" rest).trimAscii.copy
            | none => ok := false
          | [] => ok := false
      if ok && !mts.isEmpty then
        return some (.castPred (.manaSpentMatches (.manaTypes mts) .this))
  if let some pre := (sl.dropSuffixLow? " {e} was paid this way").orElse
      (fun _ => sl.dropSuffixLow? " {e} were paid this way") then
    if let some (op, v) := parseCmpBound? pre then
      return some (.cmp op .eventAmount v)
  if let some pre := (sl.dropSuffixLow? " colors of mana were spent to cast it").orElse
      (fun _ => (sl.dropSuffixLow? " colors of mana were spent to cast this spell").orElse
      (fun _ => (sl.dropSuffixLow? " colors of mana were spent to cast this permanent").orElse
      (fun _ => sl.dropSuffixLow? " colors of mana were spent to cast this creature"))) then
    if let some (op, v) := parseCmpBound? pre then
      return some (.cmp op (.manaSpent .this true) v)
  if let some pre := sl.dropSuffixLow? " mana was spent to cast this spell" then
    if let some atLeastRest := dropPrefixCI? pre "at least " then
      let aws := splitWords atLeastRest
      if haws : aws.size = 2 then
        if let some n := parseNatWord? aws[0] then
          let kindW := lower aws[1]
          if kindW == "colorless" then
            return some (.castPred (.manaSpentMatches (.manaTypes (Array.replicate n .colorless)) .this))
          else if let some col := parseColorWord? kindW then
            return some (.castPred (.manaSpentMatches (.manaTypes (Array.replicate n (.colored col))) .this))
    if let some c := parseColorWord? pre then
      return some (.castPred (.manaSpentMatches (.ofColor c) .this))
    if let some (op, v) := parseCmpBound? pre then
      return some (.cmp op (.manaSpent .this false) v)
  if let some pre := (sl.dropSuffixLow? " mana from creatures was spent to cast that spell").orElse
      (fun _ => (sl.dropSuffixLow? " mana from creatures was spent to cast that object").orElse
      (fun _ => sl.dropSuffixLow? " mana from creatures was spent to cast it")) then
    if let some (op, v) := parseCmpBound? pre then
      return some (.cmp op (.manaSpent .triggerSubject false false none true) v)
  if let some pre := sl.dropSuffixLow? " mana from creatures was spent to cast this spell" then
    if let some (op, v) := parseCmpBound? pre then
      return some (.cmp op (.manaSpent .this false false none true) v)
  if let some rest := sl.dropPrefixLow? "it's the first time " then
    if let some ctrStr := (dropSuffixCI? rest " counters have been put on that permanent this turn").orElse
        (fun _ => dropSuffixCI? rest " counters have been put on that creature this turn") then
      let kWords := (splitWords ctrStr).toList.map lower
      if let some (k, consumed) := CounterKind.ofPrefix kWords then
        if consumed == kWords.length then
          return some (.exists (.filter .triggerSubject (.history (.firstCounterPutThisTurn (some k)))))
  if let some prePut := (sl.dropSuffixLow? " was put on a permanent under your control this turn").orElse
      (fun _ => sl.dropSuffixLow? " was put on a permanent you control this turn") then
    let kWords := (splitWords prePut).toList.map lower
    if let some (_, k, consumed) := CounterKind.matchPhrase kWords then
      if consumed == kWords.length then
        return some (.turnHistory (.eventOccurredThisTurn .any (.putCounter (.controlledBy .you) (some k))))
  if let some pre := (sl.dropSuffixLow? " mana was spent to cast that spell").orElse
      (fun _ => (sl.dropSuffixLow? " mana was spent to cast that object").orElse
      (fun _ => sl.dropSuffixLow? " mana was spent to cast it")) then
    if let some (op, v) := parseCmpBound? pre then
      return some (.cmp op (.manaSpent .triggerSubject false) v)
  if let some zStr0 := (sl.dropPrefixLow? "they entered or were cast from ").orElse
      (fun _ => sl.dropPrefixLow? "one or more of them entered from ") then
    let zStr1 :=
      match splitFirstCI? zStr0 " or was cast from " with
      | some (z1, _) => z1
      | none =>
        match splitFirstCI? zStr0 " or were cast from " with
        | some (z1, _) => z1
        | none => zStr0
    let (zStr, yourZ) :=
      match dropPrefixCI? zStr1 "your " with
      | some r => (r, true)
      | none =>
        ((dropPrefixCI? zStr1 "a ").orElse (fun _ =>
         (dropPrefixCI? zStr1 "an ").orElse (fun _ =>
         dropPrefixCI? zStr1 "the ")) |>.getD zStr1, false)
    if let some z := parseZoneKind? zStr then
      return some (.any #[
        .exists (.filter .triggerSubject (.history (.enteredFrom z yourZ))),
        .castPred (.castFrom z .triggerSubject yourZ)
      ])
  -- Grist, Voracious Larva (`"it entered from your graveyard or you cast it from your graveyard"`):
  if let some zStr0 := sl.dropPrefixLow? "it entered from " then
    if let some (z1Raw, z2Raw) := (splitFirstCI? zStr0 " or you cast it from ").orElse
        (fun _ => splitFirstCI? zStr0 " or was cast from ") then
      let parseZ (raw : String) : Option (ZoneKind × Bool) :=
        let (zs, yz) :=
          match dropPrefixCI? raw "your " with
          | some r => (r, true)
          | none =>
            ((dropPrefixCI? raw "a ").orElse (fun _ =>
             (dropPrefixCI? raw "an ").orElse (fun _ =>
             dropPrefixCI? raw "the ")) |>.getD raw, false)
        (parseZoneKind? zs).map (·, yz)
      if let (some (z1, yz1), some (z2, yz2)) := (parseZ z1Raw, parseZ z2Raw) then
        if (lower zStr0).contains " or you cast it from " then
          return some (.any #[
            .exists (.filter .triggerSubject (.history (.enteredFrom z1 yz1))),
            .castPred (.castFrom z2 .triggerSubject yz2)
          ])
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
      (fun _ => (sl.dropPrefixLow? "you cast it from ").orElse
      (fun _ => sl.dropPrefixLow? "was cast from "))) then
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
  if let some preCrew := (sl.dropSuffixLow? " crewed it this turn").orElse
      (fun _ => (sl.dropSuffixLow? " crewed this permanent this turn").orElse
        (fun _ => sl.dropSuffixLow? " crewed this vehicle this turn")) then
    if let some np := parseNounPhrase preCrew then
      return some (.exists (.filter .this (.history (.wasCrewedByMatchingThisTurn np.filter.pred))))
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
  if let some (body0, isLastTurn) :=
      match sl.dropSuffixLow? " last turn" with
      | some b => some (b, true)
      | none => (sl.dropSuffixLow? " this turn").map (·, false) then
    let bSl := LowerSlice.of body0
    let wrapDesc (pf : PlayerFilter) : Condition :=
      .not (.turnHistory (if isLastTurn then .eventOccurredLastTurn pf (.descended 1)
        else .eventOccurredThisTurn pf (.descended 1)))
    if bSl.low == "no player descended" || bSl.low == "neither player descended" then
      return some (wrapDesc .any)
    if bSl.low == "no opponent descended" then
      return some (wrapDesc .opponent)
    if let some whoStr :=
        (bSl.dropSuffixLow? " didn't descend").orElse fun _ =>
        (bSl.dropSuffixLow? " did not descend").orElse fun _ =>
        (bSl.dropSuffixLow? " haven't descended").orElse fun _ =>
        (bSl.dropSuffixLow? " have not descended").orElse fun _ =>
        (bSl.dropSuffixLow? " hasn't descended").orElse fun _ =>
        bSl.dropSuffixLow? " has not descended" then
      if parsePlayerFilter? whoStr == some .you then
        return some (wrapDesc .you)
  if let some hp := parseTurnHistory? s then
    return some (.turnHistory hp)
  return none

@[noinline] private def parseGeneralControlCond? (sl : LowerSlice) : Option Condition := Id.run do
  if let some rest := (sl.dropPrefixLow? "defending player controls no ").orElse
      (fun _ => sl.dropPrefixLow? "the defending player controls no ") then
    if let some np := parseNounPhrase s!"{rest} defending player controls" then
      return some (.not (.exists np.filter.toExpr))
  if let some rest := (sl.dropPrefixLow? "defending player controls ").orElse
      (fun _ => sl.dropPrefixLow? "the defending player controls ") then
    if let some np := parseNounPhrase s!"{rest} defending player controls" then
      return some (.exists np.filter.toExpr)
  if let some rest := sl.dropPrefixLow? "you don't control " then
    if let some np := parseNounPhrase s!"{rest} you control" then
      return some (.not (.exists np.filter.toExpr))
  if let some rest := sl.dropPrefixLow? "you control no " then
    if let some np := parseNounPhrase s!"{rest} you control" then
      return some (.not (.exists np.filter.toExpr))
  if let some rest := sl.dropPrefixLow? "you control a prime number of " then
    if let some np := parseNounPhrase s!"{rest} you control" then
      return some (.isPrime (.aggregate .count .one np.filter.toExpr))
  if let some preAtkMeld := sl.dropSuffixLow? " are attacking, and you both own and control them" then
    if let some (selfStr, partnerStr) := splitFirstCI? preAtkMeld " and " then
      if isSelfObjectPhrase selfStr then
        if let some np := parseNounPhrase partnerStr then
          let partnerPred := ObjectPred.andAll (rankObjectPreds #[.combatRole .attacking, np.filter.pred, .ownedBy .you, .controlledBy .you])
          return some (.all #[
            Condition.thisMatches (ObjectPred.andAll (rankObjectPreds #[.combatRole .attacking, .ownedBy .you, .controlledBy .you])),
            .exists (.inZones .battlefield partnerPred)
          ])
  if let some rest := sl.dropPrefixLow? "you both own and control " then
    if let some (selfStr, partnerStr) := splitFirstCI? rest " and " then
      if isSelfObjectPhrase selfStr then
        if let some np := parseNounPhrase partnerStr then
          let partnerPred := ObjectPred.andAll (rankObjectPreds #[np.filter.pred, .ownedBy .you, .controlledBy .you])
          return some (.all #[
            Condition.thisMatches (.all #[.ownedBy .you, .controlledBy .you]),
            .exists (.inZones .battlefield partnerPred)
          ])
  if let some rest := sl.dropPrefixLow? "you control " then
    if let some (headStr, tailStr) := splitFirstCI? rest " with the greatest " then
      if let some (statStr, _) := splitFirstCI? tailStr " or tied for the greatest " then
        let hLow := lower headStr
        let ct? : Option CardType :=
          if hLow == "the artifact" || hLow == "an artifact" then some .artifact
          else if hLow == "the creature" || hLow == "a creature" then some .creature
          else if hLow == "the enchantment" || hLow == "an enchantment" then some .enchantment
          else if hLow == "the land" || hLow == "a land" then some .land
          else if hLow == "the planeswalker" || hLow == "a planeswalker" then some .planeswalker
          else none
        let sk? : Option StatKind :=
          match lower statStr with
          | "power" => some .power
          | "toughness" => some .toughness
          | "mana value" => some .manaValue
          | _ => none
        if let (some ct, some sk) := (ct?, sk?) then
          return some (.exists (.inZones .battlefield (.all #[.hasType ct, .controlledBy .you, .greatestStatAmongControllers sk true ct])))
    if let some exactRest := dropPrefixCI? rest "exactly " then
      let ews := splitWords exactRest
      if hews : ews.size >= 2 then
        if let some v := parseValueExpr ews[0] then
          let npStr := String.intercalate " " (ews.extract 1 ews.size).toList
          if let some np := parseNounPhrase s!"{npStr} you control" then
            return some (.cmp .eq (.aggregate .count .one np.filter.toExpr) v)
    if let some atLeastRest := dropPrefixCI? rest "at least " then
      let aws := splitWords atLeastRest
      if haws : aws.size >= 2 then
        if let some v := parseValueExpr aws[0] then
          let npStr0 := String.intercalate " " (aws.extract 1 aws.size).toList
          if let some npCore := dropSuffixCI? npStr0 " that share a creature type" then
            if let some np := parseNounPhrase s!"{npCore} you control" then
              return some (.cmp .ge (.maxSharingCreatureType np.filter.toExpr) v)
          if let some np := parseNounPhrase s!"{npStr0} you control" then
            return some (.cmp .ge (.aggregate .count .one np.filter.toExpr) v)
    if let some (cntStr, tailPow) := splitFirstCI? rest " or more " then
      if let some npStr := dropSuffixCI? tailPow " that share a creature type" then
        match parseValueExpr cntStr, parseNounPhrase s!"{npStr} you control" with
        | some v, some np => return some (.cmp .ge (.maxSharingCreatureType np.filter.toExpr) v)
        | _, _ => pure ()
      if let some npStr := dropSuffixCI? tailPow " with different powers" then
        match parseValueExpr cntStr, parseNounPhrase s!"{npStr} you control" with
        | some v, some np => return some (.cmp .ge (.aggregate .countDistinct (.stat .power) np.filter.toExpr) v)
        | _, _ => pure ()
      if let some npStr := dropSuffixCI? tailPow " with different names" then
        match parseValueExpr cntStr, parseNounPhrase s!"{npStr} you control" with
        | some v, some np => return some (.cmp .ge (.aggregate .countDistinct .name np.filter.toExpr) v)
        | _, _ => pure ()
      if let some npStr := (dropSuffixCI? tailPow " with the same name as one another").orElse
          (fun _ => dropSuffixCI? tailPow " with the same name") then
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
    if let some (lhs, rhs) := splitFirstCI? rest " and " then
      if let some (nounPre, firstNm) := splitFirstCI? lhs " named " then
        let np1? := parseNounPhrase s!"{nounPre} named {firstNm} you control"
        let np2? := parseNounPhrase s!"{nounPre} named {rhs} you control"
        match np1?, np2? with
        | some np1, some np2 =>
          return some (.all #[.exists np1.filter.toExpr, .exists np2.filter.toExpr])
        | _, _ => pure ()
      let lLow := lower lhs
      let rLow := lower rhs
      if (lLow.startsWith "a " || lLow.startsWith "an ") && (rLow.startsWith "a " || rLow.startsWith "an ") then
        match parseNounPhrase s!"{lhs} you control", parseNounPhrase s!"{rhs} you control" with
        | some np1, some np2 =>
          return some (.all #[.exists np1.filter.toExpr, .exists np2.filter.toExpr])
        | _, _ => pure ()
    if let some np := parseNounPhrase s!"{rest} you control" then
      return some (.exists np.filter.toExpr)
  if let some rest := sl.dropPrefixLow? "your opponents control " then
    if let some (cntStr, npStr) := splitFirstCI? rest " or more " then
      match parseValueExpr cntStr, parseNounPhrase s!"{npStr} your opponents control" with
      | some v, some np =>
        return some (.cmp .ge (.aggregate .count .one np.filter.toExpr) v)
      | _, _ => pure ()
    if let some np := parseNounPhrase s!"{rest} your opponents control" then
      return some (.exists np.filter.toExpr)
  if let some rest := sl.dropPrefixLow? "a player controls no " then
    if let some np := parseNounPhrase rest then
      return some (.playerPred (.matching .anyPlayer (.not (.controls np.filter (.const 1)))) .any)
  if let some rest := sl.dropPrefixLow? "any player controls " then
    if (lower rest).contains "exiled with " then
      if let some oe := parseObjectExpr? rest then
        return some (.exists oe)
    if let some np := parseNounPhrase rest then
      return some (.exists np.filter.toExpr)
  if let some rest := sl.dropPrefixLow? "an opponent controls " then
    if let some (cntStr, npStr) := splitFirstCI? rest " or more " then
      match parseValueExpr cntStr, parseNounPhrase npStr with
      | some v, some np =>
        return some (.playerPred (.matching .opponent (.controls np.filter v)) .any)
      | _, _ => pure ()
    if let some np := parseNounPhrase rest then
      return some (.playerPred (.matching .opponent (.controls np.filter (.const 1))) .any)
  return none

@[noinline] private def parseGeneralExistsAndHasCond? (sl : LowerSlice) : Option Condition := Id.run do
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
    if let some fewerRest := dropPrefixCI? rest "fewer than " then
      if let some nStr := dropSuffixCI? fewerRest " cards in your graveyard" then
        if let some n := parseNatWord? nStr then
          return some (.cmp .lt (.playerMetric .graveyardSize .you) (.const (Int.ofNat n)))
      let fws := splitWords fewerRest
      if hfws : fws.size >= 2 then
        if let some v := parseValueExpr fws[0] then
          let npStr := String.intercalate " " (fws.extract 1 fws.size).toList
          if let some np := parseNounPhrase npStr then
            return some (.cmp .lt (.aggregate .count .one np.filter.toExpr) v)
    if let some (cntStr, objsStr) := splitFirstCI? rest " colors among " then
      let (cntCore, isOrMore) :=
        match dropSuffixCI? cntStr " or more" with
        | some c => (c, true)
        | none => (cntStr, false)
      match parseValueExpr cntCore, parseObjectExpr? objsStr with
      | some v, some objs =>
        let op : CmpOp := if isOrMore || v == .const 5 then .ge else .eq
        return some (.cmp op (.colorCountAmong objs) v)
      | _, _ => pure ()
    if let some (cntStr, tail) := splitFirstCI? rest " or more " then
      let tLow := lower (cleanClause tail)
      if tLow == "unlocked doors among rooms you control" then
        if let some v := parseValueExpr cntStr then
          return some (.cmp .ge (.unlockedDoorCount .you) v)
      if tLow == "different names among unlocked doors of rooms you control" ||
          tLow == "unlocked doors with different names among rooms you control" then
        if let some v := parseValueExpr cntStr then
          return some (.cmp .ge (.distinctUnlockedDoorNames .you) v)
      if let some objsStr := dropPrefixCI? tail "card types among " then
        match parseValueExpr cntStr, parseObjectExpr? objsStr with
        | some v, some objs =>
          return some (.cmp .ge (.cardTypeCount objs) v)
        | _, _ => pure ()
      if let some objsStr := dropPrefixCI? tail "permanent types among " then
        match parseValueExpr cntStr, parseObjectExpr? objsStr with
        | some v, some objs =>
          return some (.cmp .ge (.permanentTypeCount objs) v)
        | _, _ => pure ()
      if let some objStr := dropPrefixCI? tail "counters on " then
        let ol := lower objStr
        let obj? := if ol == "it" || ol == "this" || ol.startsWith "this " then some ObjectExpr.this else parseObjectExpr? objStr
        match parseValueExpr cntStr, obj? with
        | some v, some obj =>
          return some (.cmp .ge (.counterCount none obj) v)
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
      if let some objsStr := dropPrefixCI? tail "counters among " then
        match parseValueExpr cntStr, parseObjectExpr? objsStr with
        | some v, some objs =>
          return some (.cmp .ge (.aggregate .sum (.counterCount none) objs) v)
        | _, _ => pure ()
      if let some (ctrStr, objsStr) := splitFirstCI? tail " counters among " then
        let ctrWords := (splitWords ctrStr).toList.map lower
        match parseValueExpr cntStr, CounterKind.ofPrefix ctrWords, parseObjectExpr? objsStr with
        | some v, some (k, consumed), some objs =>
          if consumed == ctrWords.length then
            return some (.cmp .ge (.aggregate .sum (.counterCount (some k)) objs) v)
        | _, _, _ => pure ()
      let tailNp? :=
        if (lower tail).contains " exiled with " then none
        else parseNounPhrase tail
      match parseValueExpr cntStr, tailNp? with
      | some v, some np =>
        if np.filter.zones == .yourGraveyard &&
            (np.filter.pred == .isKind .card || np.filter.pred == .anyObject) then
          return some (.cmp .ge (.playerMetric .graveyardSize .you) v)
        return some (.cmp .ge (.aggregate .count .one np.filter.toExpr) v)
      | _, _ =>
        match parseValueExpr cntStr, parseObjectExpr? tail with
        | some v, some oe => return some (.cmp .ge (.aggregate .count .one oe) v)
        | _, _ => pure ()
    if (lower rest).contains "exiled with " then
      if let some oe := parseObjectExpr? rest then
        return some (.exists oe)
    if let some np := parseNounPhrase rest then
      return some (.exists np.filter.toExpr)
  if let some rest := (sl.dropPrefixLow? "there is ").orElse (fun _ => sl.dropPrefixLow? "there's ") then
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
  if let some (cntStr, tail) := sl.splitFirstLow? " or more " false then
    if let some (nounPart, zonePart) := splitFirstCI? tail " are " then
      match parseValueExpr cntStr, parseNounPhrase (nounPart ++ " " ++ zonePart) with
      | some v, some np =>
        if np.filter.zones == .yourGraveyard &&
            (np.filter.pred == .isKind .card || np.filter.pred == .anyObject) then
          return some (.cmp .ge (.playerMetric .graveyardSize .you) v)
        return some (.cmp .ge (.aggregate .count .one np.filter.toExpr) v)
      | _, _ => pure ()
  if let some (objStr, ctrRest) := (sl.splitFirstLow? " has " false).orElse
      (fun _ => sl.splitFirstLow? " had " false) then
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
      if let some aRest := (dropPrefixCI? core "a ").orElse (fun _ => dropPrefixCI? core "an ") then
        if (lower aRest).contains "counter" then
          let cWords := (splitWords ((dropSuffixCI? aRest " counters").orElse (fun _ => dropSuffixCI? aRest " counter") |>.getD aRest)).toList.map lower
          let kind? := (CounterKind.ofPrefix cWords).map Prod.fst
          let obj? := if isSelfOrIt then some ObjectExpr.this else parseObjectExpr? objStr
          if let some obj := obj? then
            return some (.cmp .ge (.counterCount kind? obj) (.const 1))
      if let some (nStr, kRest) := splitFirstCI? core " or more " then
        if let some n := parseNatWord? nStr then
          let cWords := (splitWords ((dropSuffixCI? kRest " counters").orElse (fun _ => dropSuffixCI? kRest " counter") |>.getD kRest)).toList.map lower
          let kind? := (CounterKind.ofPrefix cWords).map Prod.fst
          let obj? := if isSelfOrIt then some ObjectExpr.this else parseObjectExpr? objStr
          if let some obj := obj? then
            return some (.cmp .ge (.counterCount kind? obj) (.const (Int.ofNat n)))
      if let some kCore := dropSuffixCI? core " counters" then
        let cWords := (splitWords kCore).toList.map lower
        if let some (k, consumed) := CounterKind.ofPrefix cWords then
          if consumed == cWords.length then
            let obj? := if isSelfOrIt then some ObjectExpr.this else parseObjectExpr? objStr
            if let some obj := obj? then
              return some (.cmp .ge (.counterCount (some k) obj) (.const 1))
  if let some (objStr, ctrRest) := (sl.splitFirstLow? " doesn't have " false).orElse
      (fun _ => sl.splitFirstLow? " does not have " false) then
    if let some core := (dropSuffixCI? ctrRest " on it").orElse (fun _ => some ctrRest) then
      let ol := lower objStr
      let isSelfOrIt := ol == "this" || ol == "it" || ol.startsWith "this "
      if let some aRest := (dropPrefixCI? core "a ").orElse (fun _ => dropPrefixCI? core "an ") then
        if (lower aRest).contains "counter" then
          let cWords := (splitWords ((dropSuffixCI? aRest " counters").orElse (fun _ => dropSuffixCI? aRest " counter") |>.getD aRest)).toList.map lower
          let kind? := (CounterKind.ofPrefix cWords).map Prod.fst
          let obj? := if isSelfOrIt then some ObjectExpr.this else parseObjectExpr? objStr
          if let some obj := obj? then
            return some (.cmp .eq (.counterCount kind? obj) (.const 0))
      if let some tag := KeywordTag.ofOracle? (cleanClause core) then
        let obj? := if isSelfOrIt then some ObjectExpr.this else parseObjectExpr? objStr
        if let some obj := obj? then
          return some (.not (.exists (.filter obj (.hasKeyword tag))))
  return none

@[noinline] private def parseGeneralPlayerAndCmpCond? (sl : LowerSlice) : Option Condition := Id.run do
  -- Player shortcuts (`you have N or less life`, `you had N or more cards in your starting deck`, etc.).
  if let some encRest := (sl.dropPrefixLow? "this creature is enchanted by ").orElse
      (fun _ => sl.dropPrefixLow? "this permanent is enchanted by ") then
    if let some boundStr := (dropSuffixCI? encRest " auras").orElse
        (fun _ => dropSuffixCI? encRest " aura") then
      let auraCount : ValueExpr := .aggregate .count .one
        (.inZones .battlefield (.all #[.hasSubtype (.literal .aura), .attachedTo .this]))
      if let some exactStr := dropPrefixCI? boundStr "exactly " then
        if let some n := parseNatWord? exactStr then
          return some (.cmp .eq auraCount (.const (Int.ofNat n)))
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op auraCount v)
  if let some rest := sl.dropPrefixLow? "the ring has tempted you " then
    if let some boundStr := (dropSuffixCI? rest " times this game").orElse
        (fun _ => dropSuffixCI? rest " time this game") then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .timesRingTemptedThisGame .you) v)
  if let some rest := (sl.dropPrefixLow? "equipped creature is blocking or blocked by ").orElse
      (fun _ => (sl.dropPrefixLow? "enchanted creature is blocking or blocked by ").orElse
        (fun _ => sl.dropPrefixLow? "it's blocking or blocked by ")) then
    if let some np := parseNounPhrase rest then
      return some (.exists (.inZones .battlefield (.all #[np.filter.pred,
        .any #[.combatRole (.blockingObject .attachedHost), .combatRole (.blockedByObject .attachedHost)]])))
  if let some pre := (sl.dropSuffixLow? " attacked you this turn").orElse
      (fun _ => sl.dropSuffixLow? " attacked you that turn") then
    if let some pe := parsePlayerExpr? pre then
      return some (.playerPred pe .attackedYouThisTurn)
  if let some pre := (sl.dropSuffixLow? " didn't attack you this turn").orElse
      (fun _ => sl.dropSuffixLow? " didn't attack you that turn") then
    if let some pe := parsePlayerExpr? pre then
      return some (.not (.playerPred pe .attackedYouThisTurn))
  if let some rest := sl.dropPrefixLow? "you had " then
    if let some boundStr := dropSuffixCI? rest " cards in your starting deck" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .startingDeckSize .you) v)
  if let some rest := sl.dropPrefixLow? "your life total is at least " then
    if let some nStr := dropSuffixCI? rest " greater than your starting life total" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.playerMetric .life .you) (.binary .add (.playerMetric .startingLife .you) (.const (Int.ofNat n))))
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
    if let some boundStr := rSl.dropSuffixLow? " unspent mana" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .unspentMana .you) v)
    if let some boundStr := rSl.dropSuffixLow? " cards in your graveyard" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .graveyardSize .you) v)
      if let some (cntStr, predStr) := splitFirstCI? boundStr " or more " then
        match parseValueExpr cntStr, parseNounPhrase (predStr ++ " cards in your graveyard") with
        | some v, some np => return some (.cmp .ge (.aggregate .count .one np.filter.toExpr) v)
        | _, _ => pure ()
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
      if let some (cntStr, predStr) := splitFirstCI? boundStr " or more " then
        match parseValueExpr cntStr, parseNounPhrase (predStr ++ " spells") with
        | some v, some np =>
          let spPred : ObjectPred := match np.filter.pred with
            | .isKind .spell => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
            | other => other
          return some (.cmp .ge (.aggregate .count .one (.filter (.spellsCastThisTurn .you) spPred)) v)
        | _, _ => pure ()
  if let some rest := (sl.dropPrefixLow? "an opponent has cast ").orElse (fun _ => sl.dropPrefixLow? "an opponent cast ") then
    if let some boundStr := (dropSuffixCI? rest " spells this turn").orElse
        (fun _ => dropSuffixCI? rest " spell this turn") then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.playerPred (.matching .opponent (.metric .spellsCastThisTurn op v)) .any)
      let predStr := ((dropPrefixCI? boundStr "an ").orElse fun _ => dropPrefixCI? boundStr "a ") |>.getD boundStr
      if let some np := parseNounPhrase (predStr ++ " spell") then
        let spPred : ObjectPred := match np.filter.pred with
          | .isKind .spell => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
          | other => other
        return some (.turnHistory (.eventOccurredThisTurn .opponent (.castSpell spPred)))
  if let some rest := sl.dropPrefixLow? "you revealed " then
    if let some (subPart, chosePart) := splitFirstCI? rest " card or chose " then
      let sub1 := ((dropPrefixCI? subPart "an ").orElse fun _ => dropPrefixCI? subPart "a ") |>.getD subPart
      let sub2 := ((dropPrefixCI? chosePart "an ").orElse fun _ => dropPrefixCI? chosePart "a ") |>.getD chosePart
      if let (some s1, some s2) := (CardSubtype.ofOracle? sub1, CardSubtype.ofOracle? sub2) then
        if s1 == s2 then
          return some (.castPred (.beheld s1 .this))
  -- Cast beheld check (`you beheld a <Sub>` / `a <Sub> was beheld`).
  if let some rest := sl.dropPrefixLow? "you beheld " then
    let subStr := ((dropPrefixCI? rest "an ").orElse fun _ => dropPrefixCI? rest "a ") |>.getD rest
    let subStr := (dropSuffixCI? subStr " creature").getD subStr
    if let some sub := CardSubtype.ofOracle? subStr then
      return some (.castPred (.beheld sub .this))
  if let some pre := sl.dropSuffixLow? " attacked this combat" then
    if let some (lhs, rhs) := splitFirstCI? pre " and " then
      match parseNounPhrase lhs, parseNounPhrase rhs with
      | some np1, some np2 =>
        return some (.all #[
          .turnHistory (.eventOccurredThisTurn .any (.attackedWith np1.filter.pred 1 true)),
          .turnHistory (.eventOccurredThisTurn .any (.attackedWith np2.filter.pred 1 true))
        ])
      | _, _ => pure ()
    if let some np := parseNounPhrase pre then
      return some (.turnHistory (.eventOccurredThisTurn .any (.attackedWith np.filter.pred 1 true)))
  if let some pre := sl.dropSuffixLow? " was beheld" then
    let subStr := ((dropPrefixCI? pre "an ").orElse fun _ => dropPrefixCI? pre "a ") |>.getD pre
    let subStr := (dropSuffixCI? subStr " creature").getD subStr
    if let some sub := CardSubtype.ofOracle? subStr then
      return some (.castPred (.beheld sub .this))
  if let some rest := (sl.dropPrefixLow? "its controller has ").orElse
      (fun _ => (sl.dropPrefixLow? "enchanted creature's controller has ").orElse
        (fun _ => sl.dropPrefixLow? "enchanted permanent's controller has ")) then
    if let some boundStr := (dropSuffixCI? rest " cards in their graveyard").orElse
        (fun _ => dropSuffixCI? rest " card in their graveyard") then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .graveyardSize (.controllerOf .attachedHost)) v)
  if let some rest := sl.dropPrefixLow? "an opponent has " then
    let rSl := LowerSlice.of rest
    if let some boundStr := rSl.dropSuffixLow? " life" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.playerPred (.matching .opponent (.metric .life op v)) .any)
    if let some boundStr := (rSl.dropSuffixLow? " cards in hand").orElse (fun _ => rSl.dropSuffixLow? " cards in their hand") then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.playerPred (.matching .opponent (.metric .handSize op v)) .any)
    if let some boundStr := (rSl.dropSuffixLow? " cards in graveyard").orElse (fun _ => rSl.dropSuffixLow? " cards in their graveyard") then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.playerPred (.matching .opponent (.metric .graveyardSize op v)) .any)
  if let some rest := sl.dropPrefixLow? "a graveyard has " then
    if let some boundStr := (dropSuffixCI? rest " cards in it").orElse (fun _ => dropSuffixCI? rest " card in it") then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.playerPred (.matching .anyPlayer (.metric .graveyardSize op v)) .any)
  if let some rest := sl.dropPrefixLow? "a player has " then
    let rSl := LowerSlice.of rest
    if let some boundStr := (rSl.dropSuffixLow? " cards in hand").orElse (fun _ => rSl.dropSuffixLow? " card in hand") then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.playerPred (.matching .anyPlayer (.metric .handSize op v)) .any)
    if let some boundStr := rSl.dropSuffixLow? " life" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.playerPred (.matching .anyPlayer (.metric .life op v)) .any)
  if let some rest := (sl.dropPrefixLow? "that player has ").orElse (fun _ => sl.dropPrefixLow? "that opponent has ") then
    let rSl := LowerSlice.of rest
    if let some boundStr := (rSl.dropSuffixLow? " cards in hand").orElse (fun _ => rSl.dropSuffixLow? " card in hand") then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .handSize (.triggerPlayer .actor)) v)
    if let some boundStr := rSl.dropSuffixLow? " life" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .life (.triggerPlayer .actor)) v)
  if let some (lhs, rhs) := sl.splitFirstLow? " controls more " false then
    if let some predStr := dropSuffixCI? rhs " than you" then
      if let some np := parseNounPhrase predStr then
        let lLow := lower lhs
        if lLow == "that player" || lLow == "that opponent" then
          return some (.playerPred (.triggerPlayer .actor) (.controlsMoreThan .you np.filter.pred))
        else if let some pe := parsePlayerExpr? lhs then
          return some (.playerPred pe (.controlsMoreThan .you np.filter.pred))
  if let some pre := sl.dropSuffixLow? " has a full party" then
    if let some pe := parsePlayerExpr? pre then
      return some (.playerPred pe .hasFullParty)
  if let some pre := sl.dropSuffixLow? " doesn't have a full party" then
    if let some pe := parsePlayerExpr? pre then
      return some (.not (.playerPred pe .hasFullParty))
  if let some rest := sl.dropPrefixLow? "there are " then
    if let some (boundStr, whoPre) := (splitFirstCI? rest " creatures in ").orElse
        (fun _ => splitFirstCI? rest " creature in ") then
      if let some whoRaw := dropSuffixCI? whoPre " party" then
        let whoStr := (dropSuffixCI? whoRaw "'s").getD whoRaw
        if let (some (op, vr), some pe) := (parseCmpBound? boundStr, parsePlayerExpr? whoStr) then
          return some (.cmp op (.playerMetric .partySize pe) vr)
  if let some pre := sl.dropSuffixLow? " is a prime number" then
    if let some v := parseValueExpr pre then
      return some (.isPrime v)
  -- General numeric comparison (`<lhs> is/was <cmpBound>`).
  if let some (srcWho, dmgRest) := sl.splitFirstLow? " dealt " false then
    if let some dmgCore := dropSuffixCI? dmgRest " this turn" then
      let (amtPart?, combatOnly, noncombatOnly) : Option String × Bool × Bool :=
        match dropSuffixCI? dmgCore " or more noncombat damage" with
        | some a => (some a, false, true)
        | none =>
          match dropSuffixCI? dmgCore " or more combat damage" with
          | some a => (some a, true, false)
          | none =>
            match dropSuffixCI? dmgCore " or more damage" with
            | some a => (some a, false, false)
            | none => (none, false, false)
      if let some amtStr := amtPart? then
        if let some v := parseValueExpr amtStr then
          let (srcPart, who) : String × PlayerFilter :=
            match (dropSuffixCI? srcWho " you controlled").orElse (fun _ => dropSuffixCI? srcWho " you control") with
            | some sp => (sp, .you)
            | none =>
              match (dropSuffixCI? srcWho " opponents controlled").orElse (fun _ => dropSuffixCI? srcWho " an opponent controlled") with
              | some sp => (sp, .opponent)
              | none => (srcWho, .any)
          let spLow := lower (cleanClause srcPart)
          if spLow == "sources" || spLow == "source" then
            return some (.cmp .ge (.damageDealtBySourcesThisTurn who .anyObject combatOnly noncombatOnly) v)
          else if let some np := parseNounPhrase srcPart then
            return some (.cmp .ge (.damageDealtBySourcesThisTurn who np.filter.pred combatOnly noncombatOnly) v)
  if let some preEnt := (sl.dropSuffixLow? " entered the battlefield under your control this turn").orElse
      (fun _ => sl.dropSuffixLow? " entered under your control this turn") then
    if let some (_, rhsStr) := splitFirstCI? preEnt " or another " then
      if let some np := parseNounPhrase rhsStr then
        return some (.turnHistory (.eventOccurredThisTurn .you (.permanentEntered np.filter.pred 1)))
  if let some (lhs, rhs) := (sl.splitFirstLow? " is " false).orElse (fun _ => sl.splitFirstLow? " was " false) then
    match parseValueExpr lhs, parseCmpBound? rhs with
    | some vl, some (op, vr) => return some (.cmp op vl vr)
    | _, _ => pure ()
  return none

/-- General condition grammar (shared fallback across all modes). -/
partial def parseGeneralCondition? (raw : String) : Option Condition := Id.run do
  let s0 := cleanClause raw
  if s0.isEmpty then return none
  let mut s := s0
  if let some rest := dropPrefixCI? s "unless " then
    return (parseGeneralCondition? rest).map Condition.not
  if let some rest := dropPrefixCI? s "if " then s := rest
  else if let some rest := dropPrefixCI? s "as long as " then s := rest
  if let some preCast := dropSuffixCI? s " as you cast this spell" then
    if let some ctrlRest := dropPrefixCI? preCast "you controlled " then
      let subStr := ((dropPrefixCI? ctrlRest "an ").orElse fun _ => dropPrefixCI? ctrlRest "a ") |>.getD ctrlRest
      if let some sub := CardSubtype.ofOracle? (cleanClause subStr) then
        return some (.castPred (.controlledSubtypeWhenCast sub .this))
    s := preCast

  let sl := LowerSlice.of s
  if let some rest := sl.dropPrefixLow? "not (" then
    if rest.endsWith ")" then
      let inner := (rest.take (rest.length - 1)).trimAscii.copy
      return (parseGeneralCondition? inner).map Condition.not

  let low := sl.low
  if let some restFirst := sl.dropPrefixLow? "it's the first instant spell, the first sorcery spell, or the first " then
    if let some (subStr, _) := (splitFirstCI? restFirst " spell other than ").orElse
        (fun _ => splitFirstCI? restFirst " spell you've cast this turn") then
      if (lower restFirst).endsWith " you've cast this turn" then
        if let some sub := CardSubtype.ofOracle? (cleanClause subStr) then
          return some (.any #[
            .all #[.exists (.filter .triggerSubject (.hasType .instant)),
                   .not (.exists (.filter (.spellsCastThisTurn .you true) (.hasType .instant)))],
            .all #[.exists (.filter .triggerSubject (.hasType .sorcery)),
                   .not (.exists (.filter (.spellsCastThisTurn .you true) (.hasType .sorcery)))],
            .all #[.exists (.filter .triggerSubject (.all #[.otherThan .this, .hasSubtype (.literal sub)])),
                   .not (.exists (.filter (.spellsCastThisTurn .you true) (.all #[.otherThan .this, .hasSubtype (.literal sub)])))]])
  if low == "you've scried or surveilled this turn" ||
      low == "you have scried or surveilled this turn" then
    return some condScriedOrSurveilled

  -- Top-level `" and "` / `" or "` splitting at paren depth 0.
  let isAtomicAllCond : Condition → Bool
    | .all #[.exists .this, .forAll .this (.hasDesignation .solved)] => true
    | .all #[.exists .this, .forAll .this (.hasDesignation .harnessed)] => true
    | .all #[.exists .this, .forAll .this (.hasDesignation .monstrous)] => true
    | .all #[.exists .this, .forAll .this (.hasDesignation .renowned)] => true
    | _ => false
  if let some (lhs, rhs) := sl.splitTopLevelParenLow? " and " then
    match parseGeneralCondition? lhs, parseGeneralCondition? rhs with
    | some c1, some c2 =>
      let flat1 := if isAtomicAllCond c1 then #[c1] else match c1 with | .all a => a | _ => #[c1]
      let flat2 := if isAtomicAllCond c2 then #[c2] else match c2 with | .all b => b | _ => #[c2]
      return some (.all (flat1 ++ flat2))
    | _, _ => pure ()
  if let some (lhs, rhs) := sl.splitTopLevelParenLow? " or if " then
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
  if !low.startsWith "one or more of them " then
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
    | _, _ =>
      for (lhs2, rhs2) in splitAllCI s " or " do
        if lhs2 != lhs then
          match parseGeneralCondition? lhs2, parseGeneralCondition? rhs2 with
          | some c1, some c2 =>
            let flat :=
              match c1, c2 with
              | .any a, .any b => a ++ b
              | .any a, b => a.push b
              | a, .any b => #[a] ++ b
              | a, b => #[a, b]
            return some (.any flat)
          | _, _ => pure ()

  -- `O(1)` exact-string condition table (covers general idioms).
  if let some c := generalExactCondMap.get? low then
    return some c
  -- Aegar, the Freezing Flame: `"a Giant, Wizard, or spell you controlled dealt damage to it this turn"`
  if let some srcRaw := sl.dropSuffixLow? " dealt damage to it this turn" then
    let srcClean := cleanClause srcRaw
    let srcClean := ((dropPrefixCI? srcClean "an ").orElse fun _ => dropPrefixCI? srcClean "a ") |>.getD srcClean
    let (srcCore, ctrlPred?) : String × Option ObjectPred :=
      match (dropSuffixCI? srcClean " you controlled").orElse (fun _ => dropSuffixCI? srcClean " you control") with
      | some pre => (pre, some (.controlledBy .you))
      | none =>
        match (dropSuffixCI? srcClean " an opponent controlled").orElse (fun _ => dropSuffixCI? srcClean " an opponent controls") with
        | some pre => (pre, some (.controlledBy .opponent))
        | none => (srcClean, none)
    let normParts := ((srcCore.replace ", or " ",").replace " or " ",").splitOn ","
      |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    if normParts.length >= 2 then
      let branchPreds := normParts.filterMap fun p =>
        let pl := lower p
        if pl == "spell" || pl == "a spell" then some (.isKind .spell)
        else if let some sub := CardSubtype.ofOracle? p then some (.hasSubtype (.literal sub))
        else if let some ty := CardType.ofOracle? pl then some (.hasType ty)
        else (parseNounPhrase p).map (·.filter.pred)
      if branchPreds.length == normParts.length then
        let dis := ObjectPred.orAny branchPreds.toArray
        let finalP := match ctrlPred? with
          | some cp => ObjectPred.andAll #[dis, cp]
          | none => dis
        return some (Condition.triggerSubjectMatches (.history (.wasDealtDamageByMatchingThisTurn finalP)))
    let srcAsPresent :=
      if (lower srcRaw).endsWith " you controlled" then
        (srcRaw.dropEnd " you controlled".length).copy ++ " you control"
      else srcRaw
    if let some np := parseNounPhrase srcAsPresent then
      return some (Condition.triggerSubjectMatches (.history (.wasDealtDamageByMatchingThisTurn np.filter.pred)))
  if let some restNot := (sl.dropPrefixLow? "it's not ").orElse
      (fun _ => (sl.dropPrefixLow? "it isn't ").orElse
      (fun _ => sl.dropPrefixLow? "it is not ")) then
    let subStr := ((dropPrefixCI? restNot "an ").orElse fun _ => dropPrefixCI? restNot "a ") |>.getD restNot
    if let some sub := CardSubtype.ofOracle? subStr then
      return some (.not (.exists (.filter .triggerSubject (.hasSubtype (.literal sub)))))
  if let some restWasnt := (sl.dropPrefixLow? "it wasn't ").orElse
      (fun _ => (sl.dropPrefixLow? "it was not ").orElse
      (fun _ => (sl.dropPrefixLow? "this permanent wasn't ").orElse
      (fun _ => sl.dropPrefixLow? "this creature wasn't "))) then
    let subStr := ((dropPrefixCI? restWasnt "an ").orElse fun _ => dropPrefixCI? restWasnt "a ") |>.getD restWasnt
    if let some sub := CardSubtype.ofOracle? subStr then
      return some (.not (.exists (.filter .this (.hasSubtype (.literal sub)))))
    else if let some np := parseNounPhrase restWasnt then
      return some (.not (.exists (.filter .this np.filter.pred)))
  if low == "there is that object matching permanent whose creature type is on your buddy list" then
    return some (.exists (.filter .triggerSubject .hasSubtypeOnBuddyList))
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
  if let some kwRest := (sl.dropPrefixLow? "this creature has ").orElse
      (fun _ => (sl.dropPrefixLow? "this permanent has ").orElse
        (fun _ => (sl.dropPrefixLow? "this enchantment has ").orElse
          (fun _ => sl.dropPrefixLow? "it has "))) then
    if let some kw := KeywordTag.ofOracle? (cleanClause kwRest) then
      return some (Condition.thisMatches (.hasKeyword kw))

  if let some c := parseGeneralMidCond? s sl then return some c
  if let some c := parseGeneralControlCond? sl then return some c
  if let some c := parseGeneralExistsAndHasCond? sl then return some c
  parseGeneralPlayerAndCmpCond? sl

end Mtg.Engine.Parser
