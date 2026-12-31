import Std.Data.HashMap
import Mtg.Engine.Card.Parser.ExprAtoms

/-!
# Stage-4 Value-Expression Helper Sub-Parsers (`ExprValueHelpers`)

Decoupled exact-string table and `@[noinline]` compositional sub-parsers for
`parseValueExpr` (`ExprNounValue`), parameterized over `parseVal`/`parseObj`
callbacks so `ExprValueHelpers` and `ExprNounValue` compile as smaller,
parallel `-O1` C compilation units.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-- `O(1)` exact-string value-expression lookup table shared by `parseValueExpr`. -/
def exactValueMap : Std.HashMap String ValueExpr :=
  Std.HashMap.ofList [
    ("x", .chosenX),
    ("that amount", .eventAmount),
    ("that much", .eventAmount),
    ("the amount of damage those creatures dealt to that player", .eventAmount),
    ("the amount of damage that creature dealt to that player", .eventAmount),
    ("twice that much", .binary .mul (.const 2) .eventAmount),
    ("the number of cards moved this way", .stepMetric .movedCount ⟨0⟩),
    ("the number of cards that changed zones this way", .stepMetric .movedCardsCount ⟨0⟩),
    ("the number of cards drawn this way", .stepMetric .movedCardsCount ⟨0⟩),
    ("the number of creatures returned to your hand this way", .stepMetric .movedCount ⟨0⟩),
    ("the number of cards exiled this way", .stepMetric .movedCardsCount ⟨0⟩),
    ("the number of players affected this way", .stepMetric .distinctPlayersAffected ⟨0⟩),
    ("for each opponent who drew a card this way", .stepMetric .distinctPlayersAffected ⟨0⟩),
    ("the number of tokens created this way", .stepMetric .createdCount ⟨0⟩),
    ("the amount of damage dealt this way", .stepMetric .damageDealt ⟨0⟩),
    ("the excess damage dealt this way", .stepMetric .excessDamage ⟨0⟩),
    ("that excess damage", .stepMetric .excessDamage ⟨0⟩),
    ("that much life", .stepMetric .lifeChanged ⟨0⟩),
    ("the number of counters modified this way", .stepMetric .countersChanged ⟨0⟩),
    ("the total power of creatures affected this way", .stepMetric .sumPower ⟨0⟩),
    ("the result", .stepMetric .dieResult ⟨0⟩),
    ("the sacrificed creature's power", .objectStat .power .costPaidObjects),
    ("sacrificed creature's power", .objectStat .power .costPaidObjects),
    ("the sacrificed creature's toughness", .objectStat .toughness .costPaidObjects),
    ("sacrificed creature's toughness", .objectStat .toughness .costPaidObjects),
    ("the power of the chosen creature or card", .objectStat .power .costPaidObjects),
    ("the power of the creature you chose or the card you revealed", .objectStat .power .costPaidObjects),
    ("the chosen creature or card's power", .objectStat .power .costPaidObjects),
    ("those exiled cards's power", .objectStat .power .costPaidObjects),
    ("those exiled cards's toughness", .objectStat .toughness .costPaidObjects),
    ("the sacrificed creature's mana value", .objectStat .manaValue .costPaidObjects),
    ("sacrificed creature's mana value", .objectStat .manaValue .costPaidObjects),
    ("the mana value of the sacrificed artifact", .objectStat .manaValue .costPaidObjects),
    ("the sacrificed artifact's mana value", .objectStat .manaValue .costPaidObjects),
    ("sacrificed artifact's mana value", .objectStat .manaValue .costPaidObjects),
    ("the amount of mana spent to cast this creature", .manaSpent .this false),
    ("the amount of mana spent to cast this permanent", .manaSpent .this false),
    ("the amount of mana spent to cast this spell", .manaSpent .this false),
    ("the amount of mana spent to cast it", .manaSpent .this false),
    ("the exiled creature's mana value", .objectStat .manaValue .costPaidObjects),
    ("exiled creature's mana value", .objectStat .manaValue .costPaidObjects),
    ("the exiled card's mana value", .objectStat .manaValue .costPaidObjects),
    ("those exiled cards's mana value", .objectStat .manaValue .costPaidObjects),
    ("the mana value of the returned creature", .objectStat .manaValue .costPaidObjects),
    ("the returned creature's mana value", .objectStat .manaValue .costPaidObjects),
    ("the revealed card's mana value", .objectStat .manaValue .costPaidObjects),
    ("the revealed creature card's mana value", .objectStat .manaValue .costPaidObjects),
    ("the revealed card's power", .objectStat .power .costPaidObjects),
    ("the revealed creature card's power", .objectStat .power .costPaidObjects),
    ("the revealed card's toughness", .objectStat .toughness .costPaidObjects),
    ("the revealed creature card's toughness", .objectStat .toughness .costPaidObjects),
    ("that object's mana value", .objectStat .manaValue .triggerSubject),
    ("that spell's mana value", .objectStat .manaValue .triggerSubject),
    ("that permanent's mana value", .objectStat .manaValue .triggerSubject),
    ("target's mana value", .objectStat .manaValue (.target 0)),
    ("the amount of {e} paid this way", .eventAmount),
    ("the amount of {e} you have", .playerMetric (.counterCount .energy) .you),
    ("for each {e} you've paid or lost this turn", .playerMetric (.countersLostThisTurn .energy) .you),
    ("the amount of {e} you've paid or lost this turn", .playerMetric (.countersLostThisTurn .energy) .you),
    ("1 life your opponents have lost this turn", .playerMetric .lifeLostThisTurn (.matching .opponent .any)),
    ("for each 1 life your opponents have lost this turn", .playerMetric .lifeLostThisTurn (.matching .opponent .any)),
    ("life your opponents have lost this turn", .playerMetric .lifeLostThisTurn (.matching .opponent .any)),
    ("for each instant and sorcery spell you've cast this turn",
      .aggregate .count .one (.filter (.spellsCastThisTurn .you) (.any #[.hasType .instant, .hasType .sorcery]))),
    ("for each other instant and sorcery spell you've cast this turn",
      .aggregate .count .one (.filter (.spellsCastThisTurn .you) (.all #[.otherThan .this, .any #[.hasType .instant, .hasType .sorcery]]))),
    ("the number of other instant and sorcery spells you've cast this turn",
      .aggregate .count .one (.filter (.spellsCastThisTurn .you) (.all #[.otherThan .this, .any #[.hasType .instant, .hasType .sorcery]]))),
    ("the number of spells you've cast this turn matching other instants or sorceries",
      .aggregate .count .one (.filter (.spellsCastThisTurn .you) (.all #[.otherThan .this, .any #[.hasType .instant, .hasType .sorcery]]))),
    ("the number of instant and sorcery spells you've cast this turn",
      .aggregate .count .one (.filter (.spellsCastThisTurn .you) (.any #[.hasType .instant, .hasType .sorcery]))),
    ("the number of spells you've cast this turn matching instants or sorceries",
      .aggregate .count .one (.filter (.spellsCastThisTurn .you) (.any #[.hasType .instant, .hasType .sorcery]))),
    ("spells you've cast this turn matching instants or sorceries",
      .aggregate .count .one (.filter (.spellsCastThisTurn .you) (.any #[.hasType .instant, .hasType .sorcery]))),
    ("the greatest mana value among cards in exile",
      .aggregate .max (.stat .manaValue) (.inZones .exile (.isKind .card))),
    ("the greatest mana value of a commander you own on the battlefield or in the command zone",
      .aggregate .max (.stat .manaValue) (.inZones { zones := #[.battlefield, .command], owner := .any } (.all #[.isCommander, .ownedBy .you]))),
    ("the greatest mana value among commanders you own on the battlefield or in the command zone",
      .aggregate .max (.stat .manaValue) (.inZones { zones := #[.battlefield, .command], owner := .any } (.all #[.isCommander, .ownedBy .you]))),
    ("the greatest mana value among a commander you own on the battlefield or in the command zone",
      .aggregate .max (.stat .manaValue) (.inZones { zones := #[.battlefield, .command], owner := .any } (.all #[.isCommander, .ownedBy .you]))),
    ("the greatest mana value among commander cards you own in a battlefield or command",
      .aggregate .max (.stat .manaValue) (.inZones { zones := #[.battlefield, .command], owner := .any } (.all #[.isCommander, .ownedBy .you]))),
    ("their total power", .aggregate .sum (.stat .power) .triggerSubject),
    ("the total power of that object", .aggregate .sum (.stat .power) .triggerSubject),
    ("the total power of those objects", .aggregate .sum (.stat .power) .triggerSubject),
    ("the number of energy counters you've paid or lost this turn", .playerMetric (.countersLostThisTurn .energy) .you),
    ("for each player who has lost the game", .playersWhoLostCount),
    ("the number of players who have lost the game", .playersWhoLostCount),
    ("the amount of mana they paid", .eventAmount),
    ("the amount of mana this creature produced", .eventAmount),
    ("the amount of mana this permanent produced", .eventAmount),
    ("that amount", .eventAmount),
    ("the number of creatures in that band", .aggregate .count .one .triggerBand),
    ("for each creature in that band", .aggregate .count .one .triggerBand),
    ("the number of the other creatures in that band", .aggregate .count .one .triggerBand),
    ("the number of those exiled cards", .aggregate .count .one .costPaidObjects),
    ("the number of colors in your commanders' color identity", .playerMetric .commanderColorIdentityCount .you),
    ("the number of colors in your commander's color identity", .playerMetric .commanderColorIdentityCount .you),
    ("the number of players in the game", .playerMetric .one (.matching .anyPlayer .any)),
    ("the number of players", .playerMetric .one (.matching .anyPlayer .any)),
    ("the greatest power among creatures you controlled as you cast this spell", .castTimeGreatestPower),
    ("the greatest power among creatures you control as you cast this spell", .castTimeGreatestPower),
    ("the number of players who discarded a card this turn",
      .playerMetric .one (.matching .anyPlayer (.metric .cardsDiscardedThisTurn .ge (.const 1)))),
    ("for each player who discarded a card this turn",
      .playerMetric .one (.matching .anyPlayer (.metric .cardsDiscardedThisTurn .ge (.const 1)))),
    ("the chosen number", .chosenNumberOnSource),
    ("the life paid as this permanent entered", .etbLifePaidOnSource),
    ("the life paid as this artifact entered", .etbLifePaidOnSource),
    ("the life paid as this creature entered", .etbLifePaidOnSource),
    ("the number of lands you've played this turn", .playerMetric .landsPlayedThisTurn .you),
    ("the number of spells you've cast this turn", .playerMetric .spellsCastThisTurn .you),
    ("for each spell you've cast this turn", .aggregate .count .one (.spellsCastThisTurn .you false)),
    ("for each spell you cast this turn", .aggregate .count .one (.spellsCastThisTurn .you false)),
    ("for each other spell cast this turn", .aggregate .count .one (.filter (.spellsCastThisTurn .any false) (.otherThan .this))),
    ("the number of other spells cast this turn", .aggregate .count .one (.filter (.spellsCastThisTurn .any false) (.otherThan .this))),
    ("the number of spells you've cast this game", .playerMetric .spellsCastThisGame .you),
    ("the number of extra turns you've begun this game", .playerMetric .extraTurnsBegunThisGame .you),
    ("the number of turns you've taken this game", .playerMetric .turnsTakenThisGame .you),
    ("the number of dilemmas you've faced this turn", .playerMetric .dilemmasFacedThisTurn .you),
    ("for each dilemma you've faced this turn", .playerMetric .dilemmasFacedThisTurn .you),
    ("the number of times you descended this turn", .playerMetric .timesDescendedThisTurn .you),
    ("the number of times you've descended this turn", .playerMetric .timesDescendedThisTurn .you),
    ("the number of times you have descended this turn", .playerMetric .timesDescendedThisTurn .you),
    ("for each time you descended this turn", .playerMetric .timesDescendedThisTurn .you),
    ("for each time you've descended this turn", .playerMetric .timesDescendedThisTurn .you),
    ("for each time you have descended this turn", .playerMetric .timesDescendedThisTurn .you),
    ("the number of players who descended this turn",
      .playerMetric .one (.matching .anyPlayer (.metric .timesDescendedThisTurn .ge (.const 1)))),
    ("for each player who descended this turn",
      .playerMetric .one (.matching .anyPlayer (.metric .timesDescendedThisTurn .ge (.const 1)))),
    ("the number of opponents who descended this turn",
      .playerMetric .one (.matching .opponent (.metric .timesDescendedThisTurn .ge (.const 1)))),
    ("for each opponent who descended this turn",
      .playerMetric .one (.matching .opponent (.metric .timesDescendedThisTurn .ge (.const 1)))),
    ("the number of cards you've drawn this turn", .playerMetric .cardsDrawnThisTurn .you),
    ("for each card you've drawn this turn", .playerMetric .cardsDrawnThisTurn .you),
    ("the number of cards your opponents have drawn this turn", .playerMetric .cardsDrawnThisTurn .opponents),
    ("the number of cards your opponents drew this turn", .playerMetric .cardsDrawnThisTurn .opponents),
    ("the number of cards each opponent has drawn this turn", .playerMetric .cardsDrawnThisTurn .opponents),
    ("the number of cards each opponent drew this turn", .playerMetric .cardsDrawnThisTurn .opponents),
    ("for each card your opponents have drawn this turn", .playerMetric .cardsDrawnThisTurn .opponents),
    ("for each card your opponents drew this turn", .playerMetric .cardsDrawnThisTurn .opponents),
    ("the number of creatures that convoked this creature", .aggregate .count .one .convokedByThis),
    ("the number of creatures that convoked this permanent", .aggregate .count .one .convokedByThis),
    ("the number of creatures that convoked this spell", .aggregate .count .one .convokedByThis),
    ("the number of creatures that convoked it", .aggregate .count .one .convokedByThis),
    ("for each creature that convoked this creature", .aggregate .count .one .convokedByThis),
    ("for each creature that convoked this permanent", .aggregate .count .one .convokedByThis),
    ("for each creature that convoked this spell", .aggregate .count .one .convokedByThis),
    ("for each creature that convoked it", .aggregate .count .one .convokedByThis),
    ("creature that convoked this creature", .aggregate .count .one .convokedByThis),
    ("creature that convoked this permanent", .aggregate .count .one .convokedByThis),
    ("creature that convoked this spell", .aggregate .count .one .convokedByThis),
    ("creature that convoked it", .aggregate .count .one .convokedByThis),
    ("the number of cards you've discarded this turn", .playerMetric .cardsDiscardedThisTurn .you),
    ("for each card you've discarded this turn", .playerMetric .cardsDiscardedThisTurn .you),
    ("for each card you've cycled or discarded this turn", .playerMetric .cardsDiscardedThisTurn .you),
    ("your starting life total", .playerMetric .startingLife .you),
    ("the number of times you've cast your commander from the command zone this game", .playerMetric .commanderCastCount .you),
    ("for each time you've cast your commander from the command zone this game", .playerMetric .commanderCastCount .you),
    ("for each time it has attacked this turn", .aggregate .sum .timesAttackedThisTurn .candidate),
    ("for each time it attacked this turn", .aggregate .sum .timesAttackedThisTurn .candidate),
    ("the amount of life you gained this turn", .playerMetric .lifeGainedThisTurn .you),
    ("the amount of life you gained", .eventAmount),
    ("the amount of life you lost this turn", .playerMetric .lifeLostThisTurn .you),
    ("the amount of unspent mana you have", .playerMetric .unspentMana .you),
    ("the number of poison counters you have", .playerMetric .poisonCounters .you),
    ("the number of opponents you have", .playerMetric .opponentsCount .you),
    ("for each opponent you have", .playerMetric .opponentsCount .you),
    ("the number of creatures in your party", .playerMetric .partySize .you),
    ("for each creature in your party", .playerMetric .partySize .you),
    ("the number of opponents you attacked this turn", .playerMetric .opponentsAttackedThisTurn .you),
    ("for each opponent you attacked this turn", .playerMetric .opponentsAttackedThisTurn .you),
    ("for each opponent you attacked", .playerMetric .opponentsAttackedThisTurn .you),
    ("the number of opponents you attacked this combat", .playerMetric .opponentsAttackedThisCombat .you),
    ("for each opponent you attacked this combat", .playerMetric .opponentsAttackedThisCombat .you),
    ("the number of players being attacked", .playerMetric .one (.matching .anyPlayer .beingAttacked)),
    ("for each player being attacked", .playerMetric .one (.matching .anyPlayer .beingAttacked)),
    ("player being attacked", .playerMetric .one (.matching .anyPlayer .beingAttacked)),
    ("the number of opponents being attacked", .playerMetric .one (.matching .opponent .beingAttacked)),
    ("for each opponent being attacked", .playerMetric .one (.matching .opponent .beingAttacked)),
    ("opponent being attacked", .playerMetric .one (.matching .opponent .beingAttacked)),
    ("the number of cards put into your graveyard from anywhere this turn", .playerMetric .cardsPutIntoGraveyardThisTurn .you),
    ("the number of cards put into their graveyard from anywhere this turn", .playerMetric .cardsPutIntoGraveyardThisTurn .enchantedPlayer),
    ("the number of cards put into enchanted player's graveyard from anywhere this turn", .playerMetric .cardsPutIntoGraveyardThisTurn .enchantedPlayer),
    ("the total number of rad counters among players", .playerMetric (.counterCount .rad) .eachPlayer),
    ("for each rad counter among players", .playerMetric (.counterCount .rad) .eachPlayer),
    ("the number of counters each player has", .playerMetric .totalCounters .eachPlayer),
    ("for each counter among players and permanents",
      .binary .add (.playerMetric .totalCounters .eachPlayer) (.aggregate .sum (.counterCount none) (.inZones .battlefield .anyObject))),
    ("for each even result", .stepMetric .evenCount ⟨0⟩),
    ("for each odd result", .stepMetric .oddCount ⟨0⟩),
    ("the number of times you rolled 6", .stepMetric .rolledSixCount ⟨0⟩),
    ("the number of cards revealed this way that share a mana value with another card revealed this way", .stepMetric .matchingManaValueCount ⟨0⟩),
    ("the number of opponents that were dealt combat damage this turn", .playerMetric .opponentsDealtCombatDamageThisTurn .you),
    ("for each opponent that was dealt combat damage this turn", .playerMetric .opponentsDealtCombatDamageThisTurn .you),
    ("the number of opponents who lost life this turn", .playerMetric .opponentsWhoLostLifeThisTurn .you),
    ("for each opponent who lost life this turn", .playerMetric .opponentsWhoLostLifeThisTurn .you),
    ("the number of opponents that lost life this turn", .playerMetric .opponentsWhoLostLifeThisTurn .you),
    ("for each opponent that lost life this turn", .playerMetric .opponentsWhoLostLifeThisTurn .you),
    ("the number of cards exiled from their hand this way", .stepMetric .movedFromHandCount ⟨0⟩),
    ("for each card exiled from their hand this way", .stepMetric .movedFromHandCount ⟨0⟩),
    ("the number of cards put into your graveyard this way", .stepMetric .movedToGraveyardCount ⟨0⟩),
    ("for each card put into your graveyard this way", .stepMetric .movedToGraveyardCount ⟨0⟩),
    ("the total mana value of the permanents this spell targets", .aggregate .sum (.stat .manaValue) .allTargets),
    ("the total mana value of each target", .aggregate .sum (.stat .manaValue) .allTargets),
    ("the total mana value of the discarded cards", .aggregate .sum (.stat .manaValue) .costPaidDiscards),
    ("the highest life total among all players", .maxPlayerMetric .life .any),
    ("the highest life total among players", .maxPlayerMetric .life .any),
    ("the highest life total among your opponents", .maxPlayerMetric .life .opponent),
    ("the highest life total among opponents", .maxPlayerMetric .life .opponent),
    ("the damage dealt to your opponents this turn", .playerMetric .damageDealtToOpponentsThisTurn .you),
    ("the total amount of damage dealt to your opponents this turn", .playerMetric .damageDealtToOpponentsThisTurn .you),
    ("the number of colors of mana spent to cast this spell", .manaSpent .this true),
    ("the number of colors of mana spent to cast this permanent", .manaSpent .this true),
    ("the number of colors of mana spent to cast this creature", .manaSpent .this true),
    ("the number of colors of mana spent to cast it", .manaSpent .this true),
    ("for each color of mana spent to cast this spell", .manaSpent .this true),
    ("for each color of mana spent to cast this permanent", .manaSpent .this true),
    ("for each color of mana spent to cast this creature", .manaSpent .this true),
    ("for each color of mana spent to cast it", .manaSpent .this true),
    ("the number of colors of mana spent to cast that spell", .manaSpent .triggerSubject true),
    ("the number of colors of mana spent to cast that object", .manaSpent .triggerSubject true),
    ("for each color of mana spent to cast that spell", .manaSpent .triggerSubject true),
    ("for each color of mana spent to cast that object", .manaSpent .triggerSubject true),
    ("the amount of mana spent to cast this spell", .manaSpent .this false),
    ("the amount of mana spent to cast this permanent", .manaSpent .this false),
    ("the amount of mana spent to cast it", .manaSpent .this false),
    ("the amount of mana spent to cast that spell", .manaSpent .triggerSubject false),
    ("the amount of mana spent to cast that object", .manaSpent .triggerSubject false),
    ("the amount of mana spent to cast target", .manaSpent (.target 0) false),
    ("the number of coins that came up heads", .stepMetric .headsCount ⟨0⟩),
    ("your speed", .playerMetric .speed .you),
    ("your starting deck size", .playerMetric .startingDeckSize .you),
    ("the number of cards in your starting deck", .playerMetric .startingDeckSize .you),
    ("the number of times this permanent was kicked", .castCount .kicked .this),
    ("the number of times this spell was kicked", .castCount .kicked .this),
    ("the number of times it was kicked", .castCount .kicked .this),
    ("for each time it was kicked", .castCount .kicked .this),
    ("for each time this permanent was kicked", .castCount .kicked .this),
    ("the number of times this permanent's squad cost was paid", .castCount .squad .this),
    ("the number of times its squad cost was paid", .castCount .squad .this),
    ("the number of times this spell's replicate cost was paid", .castCount .replicate .this),
    ("the number of times this permanent's replicate cost was paid", .castCount .replicate .this),
    ("the number of times its replicate cost was paid", .castCount .replicate .this),
    ("the number of unlocked doors among rooms you control", .unlockedDoorCount .you),
    ("the number of unlocked doors among rooms an opponent controls", .unlockedDoorCount .opponent),
    ("the number of unlocked doors among rooms", .unlockedDoorCount .any),
    ("the number of different names among unlocked doors of rooms you control", .distinctUnlockedDoorNames .you),
    ("the number of unlocked doors with different names among rooms you control", .distinctUnlockedDoorNames .you),
    ("the number of spells you've cast from anywhere other than your hand this turn",
      .aggregate .count .one (.filter (.spellsCastThisTurn .you) (.not (.castFrom .hand)))),
    ("the number of spells you've cast this turn from anywhere other than your hand",
      .aggregate .count .one (.filter (.spellsCastThisTurn .you) (.not (.castFrom .hand)))),
    ("for each spell you've cast from anywhere other than your hand this turn",
      .aggregate .count .one (.filter (.spellsCastThisTurn .you) (.not (.castFrom .hand)))),
    ("for each spell you've cast this turn from anywhere other than your hand",
      .aggregate .count .one (.filter (.spellsCastThisTurn .you) (.not (.castFrom .hand)))),
    ("the number of spells you've cast this turn matching that wasn't cast from your hand",
      .aggregate .count .one (.filter (.spellsCastThisTurn .you) (.not (.castFrom .hand)))),
    ("your devotion to that color",
      .manaSymbols ColorSet.empty (.inZones .battlefield (.controlledBy .you)) (some ⟨0⟩)),
    ("the number of mana symbols of the chosen color in the mana costs of permanents you control",
      .manaSymbols ColorSet.empty (.inZones .battlefield (.controlledBy .you)) (some ⟨0⟩)),
    ("the number of option a votes", .stepMetric .optACount ⟨0⟩),
    ("the number of option b votes", .stepMetric .optBCount ⟨0⟩),
    ("the number of truth votes", .stepMetric .optACount ⟨0⟩),
    ("for each truth vote", .stepMetric .optACount ⟨0⟩),
    ("the number of consequences votes", .stepMetric .optBCount ⟨0⟩),
    ("for each consequences vote", .stepMetric .optBCount ⟨0⟩),
    ("the number of those card types", .cardTypeCount (.inZones .yourGraveyard .isCard))
  ]

@[noinline] def parseValueCombinator? (parseVal : String → Option ValueExpr)
    (sl : LowerSlice) : Option ValueExpr := Id.run do
  -- Infix additive arithmetic (`plus`, `minus`) binds looser than prefix `twice`.
  if !sl.startsWithLow "half " && !sl.startsWithLow "the greater of " &&
      !sl.startsWithLow "the lesser of " && !sl.startsWithLow "the difference between " &&
      !sl.startsWithLow "twice the greater of " && !sl.startsWithLow "twice the lesser of " then
    if let some (a, b) := sl.splitLastLow? " plus " false then
      match parseVal a, parseVal b with
      | some va, some vb => return some (.binary .add va vb)
      | _, _ => pure ()
    if let some (a, b) := sl.splitLastLow? " minus " false then
      match parseVal a, parseVal b with
      | some va, some vb => return some (.binary .sub va vb)
      | _, _ => pure ()
  -- Prefix unary / binary combinators.
  if let some rest := sl.dropPrefixLow? "twice " then
    return (parseVal rest).map fun v => .binary .mul (.const 2) v
  if let some rest := (sl.dropPrefixLow? "a third of ").orElse (fun _ => sl.dropPrefixLow? "one-third of ") then
    if let some inner := (dropSuffixCI? rest ", rounded up").orElse (fun _ => dropSuffixCI? rest " rounded up") then
      return (parseVal inner).map fun v => .binary .divCeil v (.const 3)
    let inner := (dropSuffixCI? rest ", rounded down").getD
      ((dropSuffixCI? rest " rounded down").getD rest)
    return (parseVal inner).map fun v => .binary .divFloor v (.const 3)
  if let some rest := sl.dropPrefixLow? "half " then
    if let some inner := (dropSuffixCI? rest ", rounded up").orElse (fun _ => dropSuffixCI? rest " rounded up") then
      return (parseVal inner).map fun v => .binary .divCeil v (.const 2)
    let inner := (dropSuffixCI? rest ", rounded down").getD
      ((dropSuffixCI? rest " rounded down").getD rest)
    return (parseVal inner).map fun v => .binary .divFloor v (.const 2)
  if let some rest := sl.dropPrefixLow? "the greater of " then
    if let some (a, b) := splitFirstCI? rest " and " then
      match parseVal a, parseVal b with
      | some va, some vb => return some (.binary .max va vb)
      | _, _ => pure ()
  if let some body := sl.dropSuffixLow? ", whichever is greater" then
    if let some (a, b) := splitFirstCI? body " or " then
      match parseVal a, parseVal b with
      | some va, some vb => return some (.binary .max va vb)
      | _, _ => pure ()
  if let some body := (sl.dropSuffixLow? ", whichever is less").orElse
      (fun _ => sl.dropSuffixLow? ", whichever is smaller") then
    if let some (a, b) := splitFirstCI? body " or " then
      match parseVal a, parseVal b with
      | some va, some vb => return some (.binary .min va vb)
      | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "the lesser of " then
    if let some (a, b) := splitFirstCI? rest " and " then
      match parseVal a, parseVal b with
      | some va, some vb => return some (.binary .min va vb)
      | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "the difference between " then
    if let some (a, b) := splitFirstCI? rest " and " then
      match parseVal a, parseVal b with
      | some va, some vb => return some (.binary .absDiff va vb)
      | _, _ => pure ()
  -- Infix arithmetic (`plus`, `minus`, `times`, `divided by`).
  if let some (a, b) := sl.splitLastLow? " plus " false then
    match parseVal a, parseVal b with
    | some va, some vb => return some (.binary .add va vb)
    | _, _ => pure ()
  if let some (a, b) := sl.splitLastLow? " minus " false then
    match parseVal a, parseVal b with
    | some va, some vb => return some (.binary .sub va vb)
    | _, _ => pure ()
  if let some (a, b) := sl.splitLastLow? " times " false then
    match parseVal a, parseVal b with
    | some va, some vb => return some (.binary .mul va vb)
    | _, _ => pure ()
  if let some (a, b) := sl.splitLastLow? " divided by " false then
    if let some bUp := (dropSuffixCI? b ", rounded up").orElse (fun _ => dropSuffixCI? b " rounded up") then
      match parseVal a, parseVal bUp with
      | some va, some vb => return some (.binary .divCeil va vb)
      | _, _ => pure ()
    let b' := (dropSuffixCI? b ", rounded down").getD
      ((dropSuffixCI? b " rounded down").getD b)
    match parseVal a, parseVal b' with
    | some va, some vb => return some (.binary .divFloor va vb)
    | _, _ => pure ()
  if let some (a, b) := sl.splitFirstLow? "^" false then
    match parseVal a, parseVal b with
    | some va, some vb => return some (.binary .pow va vb)
    | _, _ => pure ()
  return none

@[noinline] def parseValuePlayerMetric? (parseObj : String → Option ObjectExpr)
    (sl : LowerSlice) : Option ValueExpr := Id.run do
  -- Devotion shorthand (`your devotion to <color>` / `your devotion to <c1> and <c2>`).
  if let some colStr := sl.dropPrefixLow? "your devotion to " then
    let parts := ((colStr.replace ", and " " and ").splitOn " and ").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    let cols := parts.filterMap parseColorWord?
    if !cols.isEmpty && cols.length == parts.length then
      return some (.manaSymbols (ColorSet.ofList cols) (.inZones .battlefield (.controlledBy .you)))
  -- Modal spell mode-count query (`the number of times you chose a mode for <obj>`).
  if let some objStr := sl.dropPrefixLow? "the number of times you chose a mode for " then
    if let some obj := parseObj objStr then
      return some (.castCount .modesChosen obj)
  -- Player metrics (`<who>'s life total`, `your life`, `the number of cards in <who> hand/library/graveyard`, etc.).
  if sl.low == "your life" then
    return some (.playerMetric .life .you)
  if let some colRest := (sl.dropPrefixLow? "the amount of unspent ").orElse
      (fun _ => sl.dropPrefixLow? "for each unspent ") then
    if let some colStr := dropSuffixCI? colRest " mana you have" then
      if let some col := parseColorWord? colStr then
        return some (.playerMetric (.unspentManaOfColor col) .you)
  if sl.low == "their life" || sl.low == "his or her life" then
    return some (.playerMetric .life (.triggerPlayer .actor))
  if let some pre := sl.dropSuffixLow? " life total" then
    let whoStr := (dropSuffixCI? pre "'s").getD pre
    if let some who := parsePlayerExpr? whoStr then
      return some (.playerMetric .life who)
  if let some rest := (sl.dropPrefixLow? "the number of cards that were put into ").orElse
      (fun _ => sl.dropPrefixLow? "the number of cards put into ") then
    let rLow := lower (cleanClause rest)
    if rLow == "your graveyard from your hand or library this turn" then
      return some (.countTurnEvents .putIntoGraveyardFromHandOrLibrary .you .anyObject)
    if rLow == "your graveyard from anywhere other than the battlefield this turn" then
      return some (.countTurnEvents .cardPutIntoGraveyardFromOtherThanBattlefield .you .anyObject)
    if let some (whoPre, _) := splitFirstCI? rest "'s graveyard from " then
      if let some who := parsePlayerExpr? whoPre then
        return some (.playerMetric .cardsMilledThisTurn who)
  if let some rest := sl.dropPrefixLow? "the number of cards in " then
    if let some whoPre := dropSuffixCI? rest " hand" then
      let whoStr := (dropSuffixCI? whoPre "'s").getD whoPre
      if let some who := parsePlayerExpr? whoStr then
        return some (.playerMetric .handSize who)
    if let some whoPre := dropSuffixCI? rest " library" then
      let whoStr := (dropSuffixCI? whoPre "'s").getD whoPre
      if let some who := parsePlayerExpr? whoStr then
        return some (.playerMetric .librarySize who)
    if let some whoPre := dropSuffixCI? rest " graveyard" then
      let whoStr := (dropSuffixCI? whoPre "'s").getD whoPre
      if let some who := parsePlayerExpr? whoStr then
        return some (.playerMetric .graveyardSize who)
  if let some rest := (sl.dropPrefixLow? "the number of creatures in ").orElse
      (fun _ => sl.dropPrefixLow? "for each creature in ") then
    if let some whoPre := dropSuffixCI? rest " party" then
      let whoStr := (dropSuffixCI? whoPre "'s").getD whoPre
      if let some who := parsePlayerExpr? whoStr then
        return some (.playerMetric .partySize who)
  if let some rest := (sl.dropPrefixLow? "the amount of life ").orElse
      (fun _ => (sl.dropPrefixLow? "the total amount of life ").orElse
        (fun _ => (sl.dropPrefixLow? "for each 1 life ").orElse
          (fun _ => sl.dropPrefixLow? "the life "))) then
    if let some whoStr := (dropSuffixCI? rest " have gained this turn").orElse
        (fun _ => dropSuffixCI? rest " gained this turn") then
      if let some who := parsePlayerExpr? whoStr then
        return some (.playerMetric .lifeGainedThisTurn who)
    if let some whoStr := (dropSuffixCI? rest " have lost this turn").orElse
        (fun _ => dropSuffixCI? rest " lost this turn") then
      if let some who := parsePlayerExpr? whoStr then
        return some (.playerMetric .lifeLostThisTurn who)
  if let some rest := (sl.dropPrefixLow? "the number of times ").orElse
      (fun _ => sl.dropPrefixLow? "for each time ") then
    if let some cycRest := rest.dropPrefix? "you've cycled a card named " |>.map (·.copy) then
      if let some nmStr := dropSuffixCI? cycRest " this game" then
        let nm := cleanClause nmStr
        if !nm.isEmpty then
          return some (.cycledNamedCountThisGame .you (.literal nm))
    if let some (whoPre, nmTail) := (splitFirstCI? rest "'ve cycled a card named ").orElse
        (fun _ => (splitFirstCI? rest " cycled a card named ").orElse
          (fun _ => splitFirstCI? rest " has cycled a card named ")) then
      if let some nmStr := dropSuffixCI? nmTail " this game" then
        let nm := cleanClause nmStr
        if !nm.isEmpty then
          if let some who := parsePlayerExpr? whoPre then
            return some (.cycledNamedCountThisGame who (.literal nm))
    if let some whoPre := (dropSuffixCI? rest " descended this turn").orElse
        (fun _ => (dropSuffixCI? rest " have descended this turn").orElse
          (fun _ => (dropSuffixCI? rest " has descended this turn").orElse
            (fun _ => dropSuffixCI? rest "'ve descended this turn"))) then
      if let some who := parsePlayerExpr? whoPre then
        return some (.playerMetric .timesDescendedThisTurn who)
    if let some whoPre := (dropSuffixCI? rest " cast their commander from the command zone this game").orElse
        (fun _ => (dropSuffixCI? rest "'ve cast a commander from the command zone this game").orElse
          (fun _ => dropSuffixCI? rest " cast a commander from the command zone this game")) then
      if let some who := parsePlayerExpr? whoPre then
        return some (.playerMetric .commanderCastCount who)
  if let some objStr := sl.dropPrefixLow? "the value of x of " then
    if let some obj := parseObj objStr then
      return some (.spellChosenX obj)
  if let some rest := sl.dropPrefixLow? "the excess damage dealt to " then
    if let some objStr := dropSuffixCI? rest " this turn" then
      if let some obj := parseObj objStr then
        return some (.excessDamageDealtThisTurn obj)
  if let some rest := (sl.dropPrefixLow? "the amount of damage dealt to ").orElse
      (fun _ => sl.dropPrefixLow? "the damage dealt to ") then
    if let some whoStr := dropSuffixCI? rest " this turn" then
      if let some who := parsePlayerExpr? whoStr then
        return some (.playerMetric .damageDealtThisTurn who)
  -- Double-pip colored mana spent (`Clay Champion` / `Bladecoil Serpent`: `"for each {G}{G} spent to cast it"`).
  if let some manaRest := sl.dropPrefixLow? "for each " then
    if let some (symStr, objRaw) := splitFirstCI? manaRest " spent to cast " then
      let col? : Option Color :=
        match lower (cleanClause symStr) with
        | "{w}{w}" => some .white
        | "{u}{u}" => some .blue
        | "{b}{b}" => some .black
        | "{r}{r}" => some .red
        | "{g}{g}" => some .green
        | _ => none
      if let some col := col? then
        let oLow := lower (cleanClause objRaw)
        let obj? : Option ObjectExpr :=
          if oLow == "this spell" || oLow == "it" || oLow == "this permanent" || oLow == "this creature" then some .this
          else if oLow == "that spell" || oLow == "that object" || oLow == "that creature" then some .triggerSubject
          else parseObj objRaw
        if let some obj := obj? then
          return some (.binary .divFloor (.manaSpent obj false false none false (some (.literal col))) (.const 2))
  -- Colored mana spent (`"the amount of <color> mana spent to cast <obj>"`, round-trip for `ofColor?`).
  if let some rest := sl.dropPrefixLow? "the amount of " then
    if let some (colStr, objRaw) := splitFirstCI? rest " mana spent to cast " then
      if let some col := parseColorWord? (cleanClause colStr) then
        let oLow := lower (cleanClause objRaw)
        let obj? : Option ObjectExpr :=
          if oLow == "this spell" || oLow == "it" || oLow == "this permanent" || oLow == "this creature" then some .this
          else if oLow == "that spell" || oLow == "that object" || oLow == "that creature" then some .triggerSubject
          else parseObj objRaw
        if let some obj := obj? then
          return some (.manaSpent obj false false none false (some (.literal col)))
  -- Mana from a subtype spent to cast a spell (`Cataclysmic Prospecting`: `"for each mana from a Desert spent to cast this spell"`).
  if let some manaRest := (sl.dropPrefixLow? "for each mana from ").orElse
      (fun _ => sl.dropPrefixLow? "the amount of mana from ") then
    if let some (subRaw0, objRaw) := (splitFirstCI? manaRest " spent to cast ").orElse
        (fun _ => splitFirstCI? manaRest " source spent to cast ") then
      let subRaw := ((dropPrefixCI? subRaw0 "an ").orElse fun _ => dropPrefixCI? subRaw0 "a ") |>.getD subRaw0
      if let some sub := CardSubtype.ofOracle? subRaw then
        let oLow := lower (cleanClause objRaw)
        let obj? : Option ObjectExpr :=
          if oLow == "this spell" || oLow == "it" || oLow == "this permanent" || oLow == "this creature" then some .this
          else parseObj objRaw
        if let some obj := obj? then
          return some (.manaSpent obj false false (some (.literal sub)))
  -- Mana spent from creatures (`the amount of mana from creatures spent to cast <obj>`).
  if let some rest := (sl.dropPrefixLow? "the amount of mana from creatures spent to cast ").orElse
      (fun _ => sl.dropPrefixLow? "mana from creatures spent to cast ") then
    let oLow := lower (cleanClause rest)
    let obj? : Option ObjectExpr :=
      if oLow == "this spell" || oLow == "it" || oLow == "this permanent" || oLow == "this creature" then some .this
      else if oLow == "that spell" || oLow == "that object" || oLow == "that creature" then some .triggerSubject
      else parseObj rest
    if let some obj := obj? then
      return some (.manaSpent obj false false none true)
  -- Player counter counts (`the number of <kind> counters you have`, `for each <kind> counter you have`).
  if let some rest := (sl.dropPrefixLow? "the number of ").orElse (fun _ => sl.dropPrefixLow? "for each ") then
    if let some (kindPart, whoPart) := (splitFirstCI? rest " counters ").orElse
        (fun _ => splitFirstCI? rest " counter ") then
      let kWords := (splitWords kindPart).toList.map lower
      if let some (k, consumed) := CounterKind.ofPrefix kWords then
        if consumed == kWords.length then
          let wLow := lower (cleanClause whoPart)
          if wLow == "you have" then
            return some (.playerMetric (.counterCount k) .you)
          if let some whoStr := (dropSuffixCI? whoPart " has").orElse (fun _ => dropSuffixCI? whoPart " have") then
            if let some who := parsePlayerExpr? whoStr then
              return some (.playerMetric (.counterCount k) who)
  return none

@[noinline] private def parseValueAggregateAndCounterA? (parseObj : String → Option ObjectExpr)
    (sl : LowerSlice) : Option ValueExpr := Id.run do
  -- Mana symbols (`the number of [<colors>] mana symbols in the mana costs of <objs>`).
  if let some rest := (sl.dropPrefixLow? "the number of ").orElse (fun _ => sl.dropPrefixLow? "the total number of ") then
    if let some objStr := dropPrefixCI? rest "mana symbols of the chosen color in the mana costs of " then
      if let some objs := parseObj objStr then
        return some (.manaSymbols ColorSet.empty objs (some ⟨0⟩))
    if let some (pre, objStr) := splitFirstCI? rest "mana symbols in the mana costs of " then
      if let some objs := parseObj objStr then
        let preT := pre.trimAscii.copy
        if preT.isEmpty then return some (.manaSymbols ColorSet.empty objs)
        else
          let parts := ((preT.replace ", and " " and ").splitOn " and ").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
          let cols := parts.filterMap parseColorWord?
          if !cols.isEmpty && cols.length == parts.length then
            return some (.manaSymbols (ColorSet.ofList cols) objs)
  -- Domain / Delirium / colors-among / subtype counts.
  if let some rest := (sl.dropPrefixLow? "the number of basic land types among ").orElse
      (fun _ => sl.dropPrefixLow? "for each basic land type among ") then
    return (parseObj rest).map ValueExpr.basicLandTypeCount
  if let some rest := sl.dropPrefixLow? "the largest number of " then
    if let some objsStr := dropSuffixCI? rest " with the same name as one another" then
      return (parseObj objsStr).map ValueExpr.maxSameNameCount
  if let some rest := (sl.dropPrefixLow? "the greatest number of ").orElse
      (fun _ => sl.dropPrefixLow? "the largest number of ") then
    if let some objsStr := (dropSuffixCI? rest " that have a creature type in common").orElse
        (fun _ => dropSuffixCI? rest " that share a creature type") then
      return (parseObj objsStr).map ValueExpr.maxSharingCreatureType
    if let some predStr := dropSuffixCI? rest " a player controls" then
      if let some (.inZones _ pred) := parseObj predStr then
        return some (.maxControlled .any pred)
    if let some predStr := dropSuffixCI? rest " an opponent controls" then
      if let some (.inZones _ pred) := parseObj predStr then
        return some (.maxControlled .opponent pred)
  if let some rest := (sl.dropPrefixLow? "the number of card types among ").orElse
      (fun _ => sl.dropPrefixLow? "for each card type among ") then
    return (parseObj rest).map ValueExpr.cardTypeCount
  if let some rest := (sl.dropPrefixLow? "the number of permanent types among ").orElse
      (fun _ => sl.dropPrefixLow? "for each permanent type among ") then
    return (parseObj rest).map ValueExpr.permanentTypeCount
  if let some rest := (sl.dropPrefixLow? "the amount of noncombat damage ").orElse
      (fun _ => (sl.dropPrefixLow? "the amount of combat damage ").orElse
        (fun _ => sl.dropPrefixLow? "the amount of damage ")) then
    let noncombatOnly := sl.startsWithLow "the amount of noncombat damage "
    let combatOnly := sl.startsWithLow "the amount of combat damage "
    if let some preDealt := dropSuffixCI? rest " dealt this turn" then
      let (srcPart, who) : String × PlayerFilter :=
        match (dropSuffixCI? preDealt " you controlled").orElse (fun _ => dropSuffixCI? preDealt " you control") with
        | some s => (s, .you)
        | none =>
          match (dropSuffixCI? preDealt " opponents controlled").orElse (fun _ => dropSuffixCI? preDealt " an opponent controlled") with
          | some s => (s, .opponent)
          | none => (preDealt, .any)
      let spLow := lower (cleanClause srcPart)
      if spLow == "sources" || spLow == "source" then
        return some (.damageDealtBySourcesThisTurn who .anyObject combatOnly noncombatOnly)
      else if let some (.inZones _ pred) := parseObj srcPart then
        return some (.damageDealtBySourcesThisTurn who pred combatOnly noncombatOnly)
  if let some rest := (sl.dropPrefixLow? "the number of noncreature subtypes among ").orElse
      (fun _ => (sl.dropPrefixLow? "the number of different subtypes other than creature types among ").orElse
        (fun _ => sl.dropPrefixLow? "the number of subtypes other than creature types among ")) then
    return (parseObj rest).map ValueExpr.noncreatureSubtypeCount
  if let some rest := (sl.dropPrefixLow? "the number of colors among ").orElse
      (fun _ => (sl.dropPrefixLow? "the number of color among ").orElse
        (fun _ => sl.dropPrefixLow? "for each color among ")) then
    return (parseObj rest).map ValueExpr.colorCountAmong
  if let some rest := sl.dropPrefixLow? "the number of colors " then
    if let some objStr := (dropSuffixCI? rest " is").orElse (fun _ => dropSuffixCI? rest " are") then
      return (parseObj objStr).map ValueExpr.colorCountAmong
  if let some rest := sl.dropPrefixLow? "the number of differently named " then
    return (parseObj rest).map fun objs => .aggregate .countDistinct .name objs
  if sl.low == "the total number of cards in all players' hands" ||
      sl.low == "the number of cards in all players' hands" ||
      sl.low == "the number of cards in a hand" then
    return some (.aggregate .count .one (.inZones { zones := #[.hand], owner := .any } .isCard))
  if sl.low == "for each spell your opponents have cast this turn" ||
      sl.low == "for each spell your opponents cast this turn" ||
      sl.low == "the number of spells your opponents have cast this turn" ||
      sl.low == "the number of spells your opponents cast this turn" ||
      sl.low == "the number of spells an opponent cast this turn" then
    return some (.aggregate .count .one (.spellsCastThisTurn .opponent))
  if let some rest := (sl.dropPrefixLow? "the number of different mana values among ").orElse
      (fun _ => sl.dropPrefixLow? "for each different mana value among ") then
    return (parseObj rest).map ValueExpr.distinctManaValueCount
  if let some rest := sl.dropPrefixLow? "the number of different " then
    if let some (statStr, objStr) := splitFirstCI? rest " among " then
      match parseStatKind? statStr, parseObj objStr with
      | some sk, some objs => return some (.aggregate .countDistinct (.stat sk) objs)
      | _, _ => pure ()
  if let some rest := (sl.dropPrefixLow? "the number of ").orElse (fun _ => sl.dropPrefixLow? "for each ") then
    if let some (catStr, objStr) := splitFirstCI? rest " among " then
      if let some cat := parseSubtypeCategory? catStr then
        if let some objs := parseObj objStr then
          return some (.subtypeCount cat objs)
  if let some rest := sl.dropPrefixLow? "for every " then
    let ws := splitWords rest
    if hws : ws.size >= 3 then
      if let some n := parseNatWord? ws[0] then
        if n > 0 then
          let tail := String.intercalate " " (ws.extract 1 ws.size).toList
          if let some (catStr, objStr) := splitFirstCI? tail " among " then
            if let some cat := parseSubtypeCategory? catStr then
              if let some objs := parseObj objStr then
                return some (.binary .divFloor (.subtypeCount cat objs) (.const (Int.ofNat n)))
          if let some objs := parseObj tail then
            return some (.binary .divFloor (.aggregate .count .one objs) (.const (Int.ofNat n)))
  return none

@[noinline] private def parseValueAggregateAndCounterB? (parseObj : String → Option ObjectExpr)
    (sl : LowerSlice) : Option ValueExpr := Id.run do
  -- Counters (`the number of [<kind>] counter(s) on/among <obj>`).
  if let some rest := (sl.dropPrefixLow? "the number of counters among ").orElse
      (fun _ => (sl.dropPrefixLow? "the number of counter among ").orElse
        (fun _ => sl.dropPrefixLow? "the total number of counters on ")) then
    return (parseObj rest).map (.aggregate .sum (.counterCount none))
  if let some rest := (sl.dropPrefixLow? "the number of ").orElse
      (fun _ => (sl.dropPrefixLow? "for each ").orElse
        (fun _ => sl.dropPrefixLow? "the total number of ")) then
    if let some (kindStr, objStr) := (splitFirstCI? rest " counters among ").orElse
        (fun _ => splitFirstCI? rest " counter among ") then
      let ws := (splitWords kindStr).toList.map lower
      match CounterKind.ofPrefix ws, parseObj objStr with
      | some (k, n), some obj =>
        if n == ws.length then return some (.aggregate .sum (.counterCount (some k)) obj)
      | _, _ => pure ()
    if sl.startsWithLow "the total number of " then
      if let some (kindStr, objStr) := (splitFirstCI? rest " counters on ").orElse
          (fun _ => splitFirstCI? rest " counter on ") then
        let ws := (splitWords kindStr).toList.map lower
        match CounterKind.ofPrefix ws, parseObj objStr with
        | some (k, n), some obj =>
          if n == ws.length then return some (.aggregate .sum (.counterCount (some k)) obj)
        | _, _ => pure ()
  if let some rest := (sl.dropPrefixLow? "the number of different kinds of counters on ").orElse
      (fun _ => (sl.dropPrefixLow? "the number of different kinds of counters among ").orElse
        (fun _ => (sl.dropPrefixLow? "the number of kinds of counters on ").orElse
          (fun _ => (sl.dropPrefixLow? "the number of kinds of counters among ").orElse
            (fun _ => (sl.dropPrefixLow? "for each kind of counter on ").orElse
              (fun _ => sl.dropPrefixLow? "for each different kind of counter on "))))) then
    return (parseObj rest).map ValueExpr.counterKindCount
  if let some rest := (sl.dropPrefixLow? "the number of counters on ").orElse
      (fun _ => sl.dropPrefixLow? "the number of counter on ") then
    return (parseObj rest).map (.counterCount none)
  if let some rest := (sl.dropPrefixLow? "the number of ").orElse (fun _ => sl.dropPrefixLow? "for each ") then
    if let some (kindStr, putRest) := (splitFirstCI? rest " counters you've put on ").orElse
        (fun _ => (splitFirstCI? rest " counter you've put on ").orElse
          (fun _ => (splitFirstCI? rest " counters you put on ").orElse
            (fun _ => splitFirstCI? rest " counter you put on "))) then
      if let some predRaw0 := dropSuffixCI? putRest " this turn" then
        let predRaw :=
          match (dropSuffixCI? predRaw0 " under your control").orElse
              (fun _ => dropSuffixCI? predRaw0 " you control") with
          | some p => p
          | none => predRaw0
        let kWords := (splitWords kindStr).toList.map lower
        let pred? : Option ObjectPred :=
          let pLow := lower (cleanClause predRaw)
          if pLow == "creatures" || pLow == "a creature" then some (.hasType .creature)
          else if pLow == "permanents" || pLow == "a permanent" then some .anyObject
          else match parseObj predRaw with
            | some (.inZones _ pr) => some pr
            | _ => none
        match CounterKind.ofPrefix kWords, pred? with
        | some (k, n), some pr =>
          if n == kWords.length then return some (.countersPutThisTurn .you (some k) pr)
        | _, _ => pure ()
    if let some (kindStr, objStr) := (splitFirstCI? rest " counters on ").orElse
        (fun _ => splitFirstCI? rest " counter on ") then
      let ws := (splitWords kindStr).toList.map lower
      match CounterKind.ofPrefix ws, parseObj objStr with
      | some (k, n), some obj =>
        if n == ws.length then return some (.counterCount (some k) obj)
      | _, _ => pure ()
  -- Aggregates (`the total <stat> of`, `the greatest/least <stat> among`, `the number of`, `for each`).
  if let some rest := sl.dropPrefixLow? "the total " then
    if let some powRest := dropPrefixCI? rest "power of " then
      if let some diedStr := dropSuffixCI? powRest " that died this turn" then
        if let some (.inZones _ pred) := parseObj diedStr then
          return some (.sumPowerDiedThisTurn pred)
    if let some (statStr, objStr) := splitFirstCI? rest " of " then
      match parseStatKind? statStr, parseObj objStr with
      | some sk, some objs => return some (.aggregate .sum (.stat sk) objs)
      | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "the greatest " then
    if let some (statStr, objStr) := splitFirstCI? rest " among " then
      match parseStatKind? statStr, parseObj objStr with
      | some sk, some objs => return some (.aggregate .max (.stat sk) objs)
      | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "the least " then
    if let some (statStr, objStr) := splitFirstCI? rest " among " then
      match parseStatKind? statStr, parseObj objStr with
      | some sk, some objs => return some (.aggregate .min (.stat sk) objs)
      | _, _ => pure ()
  if let some rest := (sl.dropPrefixLow? "the number of ").orElse (fun _ => (sl.dropPrefixLow? "the total number of ").orElse (fun _ => sl.dropPrefixLow? "for each ")) then
    if let some cpRest := dropPrefixCI? rest "different color pairs among " then
      if let some objStr := (dropSuffixCI? cpRest " that are exactly two colors").orElse (fun _ => some cpRest) then
        if let some objs := parseObj objStr then
          return some (.distinctExactTwoColorPairs objs)
    if lower (cleanClause rest) == "sources you controlled that dealt damage this turn" ||
        lower (cleanClause rest) == "sources you control that dealt damage this turn" then
      return some (.countTurnEvents .distinctDamageSources .you .anyObject)
    if lower (cleanClause rest) == "sources that dealt damage this turn" then
      return some (.countTurnEvents .distinctDamageSources .any .anyObject)
    if let some preGy := (dropSuffixCI? rest " that were put into your graveyard from anywhere this turn").orElse
        (fun _ => dropSuffixCI? rest " put into your graveyard from anywhere this turn") then
      match parseObj preGy with
      | some (.inZones _ pred0) =>
        let pred := match pred0 with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
        return some (.countTurnEvents .cardPutIntoGraveyardFromAnywhere .you pred)
      | _ => pure ()
    if let some preGy := (dropSuffixCI? rest " that were put into graveyards from anywhere this turn").orElse
        (fun _ => dropSuffixCI? rest " put into graveyards from anywhere this turn") then
      match parseObj preGy with
      | some (.inZones _ pred0) =>
        let pred := match pred0 with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
        return some (.countTurnEvents .cardPutIntoGraveyardFromAnywhere .any pred)
      | _ => pure ()
    if lower (cleanClause rest) == "tokens you created this turn" then
      return some (.countTurnEvents .createdTokens .you .anyObject)
    if let some tgtOfObj := dropPrefixCI? rest "targets of " then
      if let some obj := parseObj tgtOfObj then
        return some (.targetCountOf obj)
    if let some preSac := (dropSuffixCI? rest " you've sacrificed this turn").orElse
        (fun _ => dropSuffixCI? rest " you sacrificed this turn") then
      let (predRaw, exclCost) :=
        match dropPrefixCI? preSac "other " with
        | some r => (r, true)
        | none => (preSac, false)
      match parseObj predRaw with
      | some (.inZones _ pred) =>
        return some (.countSacrificedThisTurn .you pred exclCost)
      | _ => pure ()
    if let some preSac := (dropSuffixCI? rest " each player has sacrificed this turn").orElse
        (fun _ => (dropSuffixCI? rest " each player sacrificed this turn").orElse
          (fun _ => dropSuffixCI? rest " sacrificed this turn")) then
      match parseObj preSac with
      | some (.inZones _ pred) =>
        return some (.countSacrificedThisTurn (.matching .anyPlayer .any) pred false)
      | _ => pure ()
    let rLowScry := lower (cleanClause rest)
    if rLowScry == "cards looked at while scrying this way" ||
        rLowScry == "cards you looked at while scrying this way" then
      return some .eventAmount
    if rLowScry == "times the ring has tempted you this game" then
      return some (.playerMetric .timesRingTemptedThisGame .you)
    if let some preEnt := (dropSuffixCI? rest " you had enter the battlefield under your control this turn").orElse
        (fun _ => (dropSuffixCI? rest " that entered the battlefield under your control this turn").orElse
          (fun _ => dropSuffixCI? rest " that entered under your control this turn")) then
      match parseObj preEnt with
      | some (.inZones _ pred) =>
        return some (.countTurnEvents .enteredBattlefield .you pred)
      | _ => pure ()
    if let some preEnt := (dropSuffixCI? rest " that entered the battlefield this turn").orElse
        (fun _ => dropSuffixCI? rest " that entered this turn") then
      match parseObj preEnt with
      | some (.inZones _ pred) =>
        return some (.countTurnEvents .enteredBattlefield .any pred)
      | _ => pure ()
    if let some preLeft := (dropSuffixCI? rest " that left the battlefield under your control this turn").orElse
        (fun _ => dropSuffixCI? rest " that left under your control this turn") then
      match parseObj preLeft with
      | some (.inZones _ pred) =>
        return some (.countTurnEvents .leftBattlefield .you pred)
      | _ => pure ()
    if let some preLeft := dropSuffixCI? rest " that left the battlefield this turn" then
      match parseObj preLeft with
      | some (.inZones _ pred) =>
        return some (.countTurnEvents .leftBattlefield .any pred)
      | _ => pure ()
    if let some preDied := (dropSuffixCI? rest " that died under your control this turn").orElse
        (fun _ => dropSuffixCI? rest " you controlled that died this turn") then
      match parseObj preDied with
      | some (.inZones _ pred) =>
        return some (.countTurnEvents .died .you pred)
      | _ => pure ()
    if let some preDied := (dropSuffixCI? rest " that died this turn").orElse
        (fun _ => (dropSuffixCI? rest " that were put into graveyards from the battlefield this turn").orElse
          (fun _ => dropSuffixCI? rest " put into graveyards from the battlefield this turn")) then
      match parseObj preDied with
      | some (.inZones _ pred) =>
        return some (.countTurnEvents .died .any pred)
      | _ => pure ()
    if let some preEx := (dropSuffixCI? rest " that were exiled under your opponents' control this turn").orElse
        (fun _ => dropSuffixCI? rest " that were exiled under an opponent's control this turn") then
      match parseObj preEx with
      | some (.inZones _ pred) =>
        return some (.countTurnEvents .exiledFromBattlefield .opponent pred)
      | _ => pure ()
    if let some preEx := dropSuffixCI? rest " that were exiled under your control this turn" then
      match parseObj preEx with
      | some (.inZones _ pred) =>
        return some (.countTurnEvents .exiledFromBattlefield .you pred)
      | _ => pure ()
    if let some preEx := dropSuffixCI? rest " that were exiled from the battlefield this turn" then
      match parseObj preEx with
      | some (.inZones _ pred) =>
        return some (.countTurnEvents .exiledFromBattlefield .any pred)
      | _ => pure ()
    if let some preAtk := (dropSuffixCI? rest " you controlled that attacked this turn").orElse
        (fun _ => dropSuffixCI? rest " you attacked with this turn") then
      match parseObj preAtk with
      | some (.inZones _ pred) =>
        return some (.countTurnEvents .attacked .you pred)
      | _ => pure ()
    if let some preAtk := dropSuffixCI? rest " that attacked this turn" then
      match parseObj preAtk with
      | some (.inZones _ pred) =>
        return some (.countTurnEvents .attacked .any pred)
      | _ => pure ()
  if let some rest := sl.dropPrefixLow? "the number of players matching " then
    if let some pf := parsePlayerFilter? rest then
      return some (.playerMetric .one (.matching pf.relation pf.pred))
  if let some rest := (sl.dropPrefixLow? "the number of ").orElse (fun _ => sl.dropPrefixLow? "the total number of ") then
    if let some objs := parseObj rest then
      return some (.aggregate .count .one objs)
    if let some pf := parsePlayerFilter? rest then
      return some (.playerMetric .one (.matching pf.relation pf.pred))
    return none
  if let some rest := sl.dropPrefixLow? "for each " then
    if let some objs := parseObj rest then
      return some (.aggregate .count .one objs)
    if let some pf := parsePlayerFilter? rest then
      return some (.playerMetric .one (.matching pf.relation pf.pred))
    return none
  -- Object stats (`<obj>'s [base] <stat>` or `its [base] <stat>`).
  if let some rest := sl.dropPrefixLow? "its base " then
    if let some sk := parseStatKind? rest then
      return some (.objectBaseStat sk .this)
  if let some rest := sl.dropPrefixLow? "its " then
    if let some sk := parseStatKind? rest then
      return some (.objectStat sk .this)
  if let some (objStr, statStr) := sl.splitLastLow? "'s base " false then
    match parseObj objStr, parseStatKind? statStr with
    | some obj, some sk => return some (.objectBaseStat sk obj)
    | _, _ => pure ()
  if let some (objStr, statStr) := sl.splitLastLow? "'s " false then
    match parseObj objStr, parseStatKind? statStr with
    | some obj, some sk => return some (.objectStat sk obj)
    | _, _ => pure ()
  return none

def parseValueAggregateAndCounter? (parseObj : String → Option ObjectExpr)
    (sl : LowerSlice) : Option ValueExpr :=
  (parseValueAggregateAndCounterA? parseObj sl).orElse fun _ =>
    parseValueAggregateAndCounterB? parseObj sl

end Mtg.Engine.Parser
