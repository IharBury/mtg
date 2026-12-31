import Mtg.Engine.Card.Expr
import Mtg.Engine.Card.Text

/-!
# Canonical `ToOracle` Printers for Layer-1 Expressions

`PrintCtx`, `ToOracle`, `toOracleStr`, and canonical Oracle-text printers for all
Layer-1 expression AST types in `Mtg.Engine.Card.Expr`.
-/

namespace Mtg.Engine

/-! ### Canonical `ToOracle` Printers -/

/-- Rendering context for `ToOracle` (CR 207). -/
structure PrintCtx where
  /-- Self-reference text (`"this creature"`, `"this permanent"`, card name, or `"~"`). -/
  selfRef : String := "this permanent"
  /-- Render noun phrases in plural form when applicable. -/
  plural : Bool := false
  /-- Capitalize the leading character (sentence start). -/
  capitalize : Bool := false
deriving DecidableEq, Repr, Inhabited, BEq

/-- Canonical Oracle-text printer for card expression and ability AST nodes. -/
class ToOracle (α : Type) where
  toOracle : PrintCtx → α → String

/-- Render `x` to canonical Oracle text under `ctx`. -/
def toOracleStr {α : Type} [ToOracle α] (x : α) (ctx : PrintCtx := {}) : String :=
  let s := ToOracle.toOracle ctx x
  if ctx.capitalize then capitalizeAscii s else s

private def applyCap (ctx : PrintCtx) (s : String) : String :=
  if ctx.capitalize then capitalizeAscii s else s

instance : ToOracle SimpleKeyword where
  toOracle ctx kw := applyCap ctx kw.oracleName

private def renderCmpBound (op : CmpOp) (rhs : String) : String :=
  match op with
  | .eq => rhs
  | .ne => s!"not equal to {rhs}"
  | .lt => s!"less than {rhs}"
  | .le => s!"{rhs} or less"
  | .gt => s!"greater than {rhs}"
  | .ge => s!"{rhs} or greater"

private def renderZonePhrase (z : ZoneKind) : String :=
  match z with
  | .battlefield => "the battlefield"
  | .stack => "the stack"
  | .exile => "exile"
  | .command => "the command zone"
  | .ante => "the ante zone"
  | .outside => "outside the game"
  | .graveyard => "a graveyard"
  | .hand => "a hand"
  | .library => "a library"

private def renderPlayerRel (rel : PlayerRelation) (plural : Bool := false) : String :=
  match rel, plural with
  | .you, _ => "you"
  | .opponent, false => "an opponent"
  | .opponent, true => "opponents"
  | .teammate, false => "a teammate"
  | .teammate, true => "teammates"
  | .yourTeam, _ => "your team"
  | .anyPlayer, false => "a player"
  | .anyPlayer, true => "players"

private def renderCountRange (cr : CountRange) : String :=
  match cr with
  | .exact 1 => "one"
  | .exact n => englishNumber n
  | .exactX => "X"
  | .upToX => "up to X"
  | .upTo n => s!"up to {englishNumber n}"
  | .between lo hi => s!"{englishNumber lo} to {englishNumber hi}"
  | .anyNumber => "any number of"

private def pluralSubtypeName (s : CardSubtype) : String :=
  if s == .equipment || s == .spacecraft then s.englishName else s.pluralName

private structure PredPartAcc where
  preMods : List String := []
  colorMods : List String := []
  nonTypeMods : List String := []
  superMods : List String := []
  subtypeMods : List (String × String) := []
  typeWords : List String := []
  ctrlSuffix : List String := []
  withClauses : List String := []
  withoutClauses : List String := []
  thatClauses : List String := []

@[noinline] private def assembleObjectPredParts (ctx : PrintCtx)
    (isBf isStack hasCard hasPermCard hasSpell hasToken hasAbility : Bool)
    (zoneSuffix : List String) (acc : PredPartAcc) : String :=
  let headNoun : List String :=
    if hasAbility then
      acc.typeWords ++ [if ctx.plural then "abilities" else "ability"]
    else if hasSpell then
      if hasPermCard then
        acc.typeWords ++ [if ctx.plural then "permanent spells" else "permanent spell"]
      else
        acc.typeWords ++ [if ctx.plural then "spells" else "spell"]
    else if hasPermCard then
      acc.typeWords ++ [if ctx.plural then "permanent cards" else "permanent card"]
    else if hasCard then
      acc.typeWords ++ [if ctx.plural then "cards" else "card"]
    else if hasToken then
      acc.typeWords ++ [if ctx.plural then "tokens" else "token"]
    else if !acc.typeWords.isEmpty then
      if isStack then acc.typeWords ++ [if ctx.plural then "spells" else "spell"]
      else if !isBf then acc.typeWords ++ [if ctx.plural then "cards" else "card"]
      else acc.typeWords
    else if !acc.subtypeMods.isEmpty then
      if isStack then [if ctx.plural then "spells" else "spell"]
      else if !isBf then [if ctx.plural then "cards" else "card"]
      else []
    else if isStack then
      [if ctx.plural then "spells" else "spell"]
    else if isBf then
      [if ctx.plural then "permanents" else "permanent"]
    else
      [if ctx.plural then "cards" else "card"]
  let withSuffix :=
    if acc.withClauses.isEmpty then []
    else ["with " ++ String.intercalate " and " acc.withClauses]
  let withoutSuffix :=
    if acc.withoutClauses.isEmpty then []
    else ["without " ++ String.intercalate " and " acc.withoutClauses]
  let ctrlParts :=
    if acc.ctrlSuffix == ["you own", "you control"] || acc.ctrlSuffix == ["you control", "you own"] then
      ["you own and control"]
    else acc.ctrlSuffix
  let subtypeParts :=
    if headNoun.isEmpty && ctx.plural then
      match acc.subtypeMods.reverse with
      | [] => []
      | (_, plur) :: revInit => revInit.reverse.map Prod.fst ++ [plur]
    else acc.subtypeMods.map Prod.fst
  let parts :=
    acc.preMods ++ acc.colorMods ++ acc.nonTypeMods ++ acc.superMods ++ subtypeParts ++
      headNoun ++ ctrlParts ++ zoneSuffix ++ withSuffix ++ withoutSuffix ++ acc.thatClauses
  String.intercalate " " (parts.filter (!·.isEmpty))

@[noinline] private def printValueAggregate (op : AggOp) (metric : ObjectMetric)
    (objsS : String) : String :=
  match op, metric with
  | .count, _ => s!"the number of {objsS}"
  | .sum, .stat k => s!"the total {k.oracleWord} of {objsS}"
  | .sum, .counterCount (some k) => s!"the total number of {k.oracleName} counters on {objsS}"
  | .sum, .counterCount none => s!"the number of counters among {objsS}"
  | .sum, .timesAttackedThisTurn => s!"the number of times {objsS} attacked this turn"
  | .sum, _ => s!"the total among {objsS}"
  | .max, .stat k => s!"the greatest {k.oracleWord} among {objsS}"
  | .min, .stat k => s!"the least {k.oracleWord} among {objsS}"
  | .countDistinct, .stat k => s!"the number of different {k.pluralOracleWord} among {objsS}"
  | .countDistinct, .name => s!"the number of differently named {objsS}"
  | .max, _ => s!"the greatest value among {objsS}"
  | .min, _ => s!"the least value among {objsS}"
  | .countDistinct, _ => s!"the number of different values among {objsS}"

@[noinline] private def printValuePlayerMetric (m : PlayerMetric) (isYou : Bool)
    (poss subj : String) : String :=
  match m with
  | .one =>
    if subj == "each player" then "the number of players in the game"
    else if subj == "each player who has number of cards discarded this turn 1 or greater" ||
        subj == "players who has number of cards discarded this turn 1 or greater" then
      "the number of players who discarded a card this turn"
    else if subj == "each player who is being attacked" then "the number of players being attacked"
    else if subj == "each opponent who is being attacked" then "the number of opponents being attacked"
    else if subj.startsWith "each player who controls " then
      s!"the number of players who control {(subj.drop "each player who controls ".length).copy}"
    else if subj.startsWith "each player who " then
      s!"the number of players who {(subj.drop "each player who ".length).copy}"
    else s!"the number of players matching {subj}"
  | .life => s!"{poss} life total"
  | .handSize => s!"the number of cards in {poss} hand"
  | .librarySize => s!"the number of cards in {poss} library"
  | .graveyardSize => s!"the number of cards in {poss} graveyard"
  | .landsPlayedThisTurn =>
    if isYou then "the number of lands you've played this turn"
    else s!"the number of lands {subj} played this turn"
  | .landsEnteredThisTurn =>
    if isYou then "the number of lands that entered the battlefield under your control this turn"
    else s!"the number of lands that entered the battlefield under {poss} control this turn"
  | .timesRingTemptedThisGame =>
    if isYou then "the number of times the Ring has tempted you this game"
    else s!"the number of times the Ring has tempted {subj} this game"
  | .spellsCastThisTurn =>
    if isYou then "the number of spells you've cast this turn"
    else s!"the number of spells {subj} cast this turn"
  | .cardsDrawnThisTurn =>
    if isYou then "the number of cards you've drawn this turn"
    else s!"the number of cards {subj} drew this turn"
  | .cardsDiscardedThisTurn =>
    if isYou then "the number of cards you've discarded this turn"
    else s!"the number of cards {subj} discarded this turn"
  | .cardsMilledThisTurn =>
    if isYou then "the number of cards put into your graveyard from your library this turn"
    else s!"the number of cards put into {poss} graveyard from {poss} library this turn"
  | .otherSpellsManaValueThisTurn =>
    if isYou then "the total mana value of other spells you've cast this turn"
    else s!"the total mana value of other spells {subj} cast this turn"
  | .lifeGainedThisTurn => s!"the amount of life {subj} gained this turn"
  | .lifeLostThisTurn => s!"the amount of life {subj} lost this turn"
  | .unspentMana =>
    if isYou then "the amount of unspent mana you have"
    else s!"the amount of unspent mana {subj} has"
  | .unspentManaOfColor c =>
    if isYou then s!"the amount of unspent {c.englishName} mana you have"
    else s!"the amount of unspent {c.englishName} mana {subj} has"
  | .poisonCounters =>
    if isYou then "the number of poison counters you have"
    else s!"the number of poison counters {subj} has"
  | .opponentsCount =>
    if isYou then "the number of opponents you have"
    else s!"the number of opponents {subj} has"
  | .dilemmasFacedThisTurn =>
    if isYou then "the number of dilemmas you've faced this turn"
    else s!"the number of dilemmas {subj} faced this turn"
  | .timesDescendedThisTurn =>
    s!"the number of times {subj} descended this turn"
  | .spellsCastThisGame =>
    if isYou then "the number of spells you've cast this game"
    else s!"the number of spells {subj} cast this game"
  | .extraTurnsBegunThisGame =>
    if isYou then "the number of extra turns you've begun this game"
    else s!"the number of extra turns {subj} begun this game"
  | .opponentsAttackedThisTurn =>
    if isYou then "the number of opponents you attacked this turn"
    else s!"the number of opponents {subj} attacked this turn"
  | .opponentsAttackedThisCombat =>
    if isYou then "the number of opponents you attacked this combat"
    else s!"the number of opponents {subj} attacked this combat"
  | .opponentsDealtCombatDamageThisTurn =>
    "the number of opponents that were dealt combat damage this turn"
  | .damageDealtToOpponentsThisTurn =>
    if isYou then "the damage dealt to your opponents this turn"
    else s!"the damage dealt to {poss} opponents this turn"
  | .damageDealtThisTurn =>
    if isYou then "the damage dealt to you this turn"
    else s!"the damage dealt to {subj} this turn"
  | .speed =>
    if isYou then "your speed" else s!"{poss} speed"
  | .startingDeckSize =>
    if isYou then "the number of cards in your starting deck"
    else s!"the number of cards in {poss} starting deck"
  | .startingLife =>
    if isYou then "your starting life total"
    else s!"{poss} starting life total"
  | .commanderCastCount =>
    if isYou then "the number of times you've cast your commander from the command zone this game"
    else s!"the number of times {subj} cast their commander from the command zone this game"
  | .commanderColorIdentityCount =>
    if isYou then "the number of colors in your commanders' color identity"
    else s!"the number of colors in {poss} commanders' color identity"
  | .turnsTakenThisGame =>
    if isYou then "the number of turns you've taken this game"
    else s!"the number of turns {subj} took this game"
  | .counterCount k =>
    if isYou then s!"the number of {k.oracleName} counters you have"
    else s!"the number of {k.oracleName} counters {subj} has"
  | .countersLostThisTurn k =>
    if k == .energy then
      if isYou then "the amount of {E} you've paid or lost this turn"
      else s!"the amount of \{E} {subj} paid or lost this turn"
    else
      if isYou then s!"the number of {k.oracleName} counters you've paid or lost this turn"
      else s!"the number of {k.oracleName} counters {subj} paid or lost this turn"
  | .totalCounters =>
    if isYou then "the number of counters you have"
    else s!"the number of counters {subj} has"
  | .cardsPutIntoGraveyardThisTurn =>
    if isYou then "the number of cards put into your graveyard from anywhere this turn"
    else s!"the number of cards put into {poss} graveyard from anywhere this turn"
  | .opponentsWhoLostLifeThisTurn =>
    if isYou then "the number of opponents who lost life this turn"
    else s!"the number of {poss} opponents who lost life this turn"
  | .partySize =>
    s!"the number of creatures in {poss} party"

@[noinline] private def printValueCastCount (k : CastCountKind) (objS : String) : String :=
  match k with
  | .kicked => s!"the number of times {objS} was kicked"
  | .squad => s!"the number of times {objS}'s squad cost was paid"
  | .replicate => s!"the number of times {objS}'s replicate cost was paid"
  | .modesChosen => s!"the number of times you chose a mode for {objS}"
  | .storm => s!"the number of spells cast before {objS} this turn"
  | .casualty => s!"the number of times {objS}'s casualty cost was paid"
  | .conspire => s!"the number of times {objS}'s conspire cost was paid"
  | .offspring => s!"the number of times {objS}'s offspring cost was paid"

@[noinline] private def printValueStepMetric : StepMetric → String
  | .movedCount => "the number of cards moved this way"
  | .movedCardsCount => "the number of cards that changed zones this way"
  | .revealedCardsCount => "the number of cards revealed this way"
  | .movedFromHandCount => "the number of cards exiled from their hand this way"
  | .movedToGraveyardCount => "the number of cards put into your graveyard this way"
  | .createdCount => "the number of tokens created this way"
  | .damageDealt => "the amount of damage dealt this way"
  | .excessDamage => "the excess damage dealt this way"
  | .lifeChanged => "that much life"
  | .countersChanged => "the number of counters modified this way"
  | .sumPower => "the total power of creatures affected this way"
  | .chosenNumber => "the chosen number"
  | .dieResult => "the result"
  | .maxMovedPerPlayer => "the greatest number of cards a player discarded this way"
  | .oddCount => "the number of odd results"
  | .evenCount => "the number of even results"
  | .distinctPlayersAffected => "the number of players affected this way"
  | .headsCount => "the number of coins that came up heads"
  | .powerDiff => "the difference between the chosen creatures' powers"
  | .clashWon => "you win the clash"
  | .controllerLifeLost => "the amount of life you lost this way"
  | .rolledSixCount => "the number of times you rolled 6"
  | .matchingManaValueCount => "the number of cards revealed this way that share a mana value with another card revealed this way"
  | .putOnTopCount => "the number of cards you put on top of your library this way"
  | .optACount => "the number of votes for the first option"
  | .optBCount => "the number of votes for the second option"

private def printCastPred : CastContextPred → String
  | .wasKicked _ => "this spell was kicked"
  | .wasKickedWith cost _ => s!"it was kicked with its {cost} kicker"
  | .wasBargained _ => "this spell was bargained"
  | .giftPromised _ => "the gift was promised"
  | .impendingPaid _ => "its impending cost was paid"
  | .teamworkPaid _ => "its teamwork cost was paid"
  | .sneakPaid _ true => "its sneak cost was paid this turn"
  | .sneakPaid _ false => "its sneak cost was paid"
  | .beamMeUpPaid _ => "its beam me up cost was paid"
  | .evokePaid _ => "its evoke cost was paid"
  | .escapePaid _ => "this creature escaped"
  | .wasForetold _ => "this spell was foretold"
  | .mayhemPaid _ => "this spell's mayhem cost was paid"
  | .webSlingingPaid _ => "this spell was cast using web-slinging"
  | .warpPaid obj =>
    match obj with
    | .target _ | .triggerSubject | .stepVar _ => "that creature was cast for its warp cost"
    | _ => "its warp cost was paid"
  | .blitzPaid obj =>
    match obj with
    | .target _ | .triggerSubject | .stepVar _ => "that creature was blitzed"
    | _ => "its blitz cost was paid"
  | .dashPaid obj =>
    match obj with
    | .target _ | .triggerSubject | .stepVar _ => "that creature was dashed"
    | _ => "its dash cost was paid"
  | .harmonizePaid _ => "this spell's harmonize cost was paid"
  | .freerunningPaid obj =>
    match obj with
    | .target _ | .triggerSubject | .stepVar _ => "that spell's freerunning cost was paid"
    | _ => "this spell's freerunning cost was paid"
  | .surgePaid obj =>
    match obj with
    | .target _ | .triggerSubject | .stepVar _ => "that spell's surge cost was paid"
    | _ => "this spell's surge cost was paid"
  | .prowlPaid obj =>
    match obj with
    | .target _ | .triggerSubject | .stepVar _ => "that spell's prowl cost was paid"
    | _ => "this spell's prowl cost was paid"
  | .emergePaid obj =>
    match obj with
    | .target _ | .triggerSubject | .stepVar _ => "that spell's emerge cost was paid"
    | _ => "this spell's emerge cost was paid"
  | .jumpStartPaid obj =>
    match obj with
    | .target _ | .triggerSubject | .stepVar _ => "that spell was cast using its jump-start ability"
    | _ => "this spell was cast using its jump-start ability"
  | .offspringPaid obj =>
    match obj with
    | .target _ | .triggerSubject | .stepVar _ => "that permanent's offspring cost was paid"
    | _ => "its offspring cost was paid"
  | .controlledSubtypeWhenCast sub _ =>
    s!"you controlled {indefinite sub.englishName} {sub.englishName} as you cast this spell"
  | .castFrom z _ yourZ =>
    let zS := if yourZ then s!"your {z.englishName}" else renderZonePhrase z
    s!"this spell was cast from {zS}"
  | .castDuringYourMainPhase _ => "you cast this spell during your main phase"
  | .manaSpentMatches .fromTreasure _ => "mana from a Treasure was spent to cast this spell"
  | .manaSpentMatches .fromSnow _ => "{S} was spent to cast this spell"
  | .manaSpentMatches .fromSource _ => "mana produced by this permanent was spent to cast this spell"
  | .manaSpentMatches (.ofColor c) _ =>
    s!"{c.englishName} mana was spent to cast this spell"
  | .manaSpentMatches (.amount op n) _ =>
    s!"{renderCmpBound op (toString n)} mana was spent to cast this spell"
  | .manaSpentMatches (.colorCount op n) _ =>
    s!"{renderCmpBound op (toString n)} colors of mana were spent to cast this spell"
  | .manaSpentMatches (.withRider .cantBeCountered) _ =>
    "uncounterable mana was spent to cast this spell"
  | .manaSpentMatches (.withRider (.cantBeCounteredIf pred)) _ =>
    s!"{pred.label} uncounterable mana was spent to cast this spell"
  | .manaSpentMatches (.withRider .gainsHaste) _ =>
    "haste-granting mana was spent to cast this spell"
  | .manaSpentMatches (.withRider (.gainsHasteIf pred)) _ =>
    s!"{pred.label} haste-granting mana was spent to cast this spell"
  | .manaSpentMatches (.withRider (.entersWithPlusOneCounters n)) _ =>
    s!"+{n}/+{n}-counter mana was spent to cast this spell"
  | .manaSpentMatches (.withRider (.entersWithPlusOneCountersIf pred n)) _ =>
    s!"{pred.label} +{n}/+{n}-counter mana was spent to cast this spell"
  | .manaSpentMatches (.withRider .commanderCastCountPlusOneCounters) _ =>
    "commander-counter mana was spent to cast this spell"
  | .manaSpentMatches (.withRider .onCommanderCastScryCount) _ =>
    "commander-scry mana was spent to cast this spell"
  | .manaSpentMatches (.withRider .copySpellOrAbility) _ =>
    "copy-spell mana was spent to cast this spell"
  | .manaSpentMatches (.withRider (.onCastMayExileLinkedToSource pred)) _ =>
    s!"exile-on-resolve ({pred.label}) mana was spent to cast this spell"
  | .manaSpentMatches .byAnotherPlayer _ =>
    "another player spent mana to cast this spell"
  | .manaSpentMatches (.manaTypes ts) _ =>
    s!"{manaSymbolsText ts} was spent to cast it"
  | .hasXInManaCost _ =>
    "this spell has {X} in its mana cost"
  | .additionalCostPaid _ =>
    "this spell's additional cost was paid"
  | .beheld sub _ =>
    s!"you beheld {indefinite sub.englishName} {sub.englishName}"
  | .castByYouFromOtherThanHand .triggerSubject =>
    "you cast it from anywhere other than your hand"
  | .castByYouFromOtherThanHand _ =>
    "you cast this spell from anywhere other than your hand"
  | .cleaveBracketRemoved idx _ =>
    s!"cleave bracket {idx} was removed"
  | .selfAltCostPaid _ =>
    "its alternative cost was paid"
  | .flashbackPaid _ =>
    "this spell was cast for its flashback cost"
  | .madnessPaid _ =>
    "this spell's madness cost was paid"

mutual

private partial def printPlayerFilter (ctx : PrintCtx) (pf : PlayerFilter) : String :=
  let base := renderPlayerRel pf.relation ctx.plural
  match pf.relation, pf.pred with
  | _, .any => base
  | .anyPlayer, .isDefendingPlayer => "defending player"
  | .anyPlayer, .isMonarch => "the monarch"
  | .anyPlayer, .isChosenPlayer => "the chosen player"
  | .anyPlayer, .isSecretChosenPlayer => "the chosen player"
  | .anyPlayer, .mostLife => "the player with the most life or tied for most life"
  | .anyPlayer, .isSeat _ | .anyPlayer, .thatPlayer => "that player"
  | .opponent, .notAttackedByThisLastCombat =>
    s!"{if ctx.plural then "opponents" else "an opponent"} that {ctx.selfRef} didn't attack during your last combat"
  | .anyPlayer, .not (.matchesExpr .you) =>
    if ctx.plural then "other players" else "other player"
  | .anyPlayer, .matchesExpr who => printPlayerExpr { ctx with capitalize := false } who
  | .opponent, .matchesExpr (.target _) => "target opponent"
  | _, p => s!"{base} who {printPlayerPred { ctx with capitalize := false } p}"

private partial def printPlayerPred (ctx : PrintCtx) : PlayerPred → String
  | .any => "is a player"
  | .all ps => String.intercalate " and " (ps.toList.map (printPlayerPred { ctx with capitalize := false }))
  | .anyOf ps => String.intercalate " or " (ps.toList.map (printPlayerPred { ctx with capitalize := false }))
  | .not (.metric .speed .ge (.const 4)) => "doesn't have max speed"
  | .not (.metric .timesDescendedThisTurn .ge (.const 1)) => "didn't descend this turn"
  | .not .hasFullParty => "doesn't have a full party"
  | .not (.controls f (.const 1)) =>
    let noun := printObjectFilter { ctx with plural := false, capitalize := false } f
    s!"doesn't control {indefinite noun} {noun}"
  | .not p => s!"does not ({printPlayerPred { ctx with capitalize := false } p})"
  | .hasDesignation .citysBlessing => "has the city's blessing"
  | .hasDesignation .enduringStory => "has an enduring story"
  | .hasDesignation .initiative => "has the initiative"
  | .isMonarch => "is the monarch"
  | .isActivePlayer => "is the active player"
  | .isDefendingPlayer => "is the defending player"
  | .mostLife => "has the most life or is tied for most life"
  | .mostLifeAmongOpponents => "has the most life or is tied for most life among your opponents"
  | .moreLifeThanAnotherOpponent => "has more life than another of your opponents"
  | .lifeLeHalfStarting false => "has life total less than or equal to half their starting life total"
  | .lifeLeHalfStarting true => "has life total less than half their starting life total"
  | .isChosenPlayer => "is the chosen player"
  | .isSecretChosenPlayer => "is the chosen player"
  | .highestSpeedStrict => "has speed greater than each other player's speed"
  | .strictlyMostLife => "has more life than each other player"
  | .castOrPutNontokenDuringLastTurn => "cast a spell or put a nontoken permanent onto the battlefield during their last turn"
  | .hasFullParty => "has a full party"
  | .wasDealtDamageThisTurn combatOnly sourcePred? minDistinct =>
    let dmg := if combatOnly then "combat damage" else "damage"
    let byS :=
      match sourcePred? with
      | none =>
        if minDistinct > 1 then s!" by {englishNumber minDistinct} or more sources"
        else ""
      | some (.any #[.sameAs .this, inner]) =>
        let pS := printObjectPredParts { ctx with plural := false, capitalize := false } inner .battlefield
        s!" by {ctx.selfRef} or {indefinite pS} {pS}"
      | some (.sameAs .this) => s!" by {ctx.selfRef}"
      | some sp =>
        if minDistinct > 1 then
          let pS := printObjectPredParts { ctx with plural := true, capitalize := false } sp .battlefield
          s!" by {englishNumber minDistinct} or more {pS}"
        else
          let pS := printObjectPredParts { ctx with plural := false, capitalize := false } sp .battlefield
          s!" by {indefinite pS} {pS}"
    s!"was dealt {dmg}{byS} this turn"
  | .metric (.counterCount k) .eq (.const 0) => s!"doesn't have {k.countersPhrase 1}"
  | .metric (.counterCount k) .ge (.const 1) => s!"has {k.countersPhrase 1}"
  | .metric .speed .ge (.const 4) => "has max speed"
  | .metric .timesDescendedThisTurn .ge (.const 1) => "descended this turn"
  | .metric .handSize .gt (.playerMetric .handSize .you) => "has more cards in hand than you"
  | .metric .handSize .le (.const 1) => "has one or fewer cards in hand"
  | .metric .landsEnteredThisTurn .ge (.const n) =>
    s!"had {englishNumber n.toNat} or more lands enter the battlefield under their control this turn"
  | .metric m op rhs =>
    let rhsS := printValueExpr { ctx with capitalize := false } rhs
    let mS :=
      match m with
      | .one => "count"
      | .life => "life total"
      | .handSize => "number of cards in hand"
      | .librarySize => "number of cards in library"
      | .graveyardSize => "number of cards in graveyard"
      | .landsPlayedThisTurn => "number of lands played this turn"
      | .landsEnteredThisTurn => "number of lands that entered the battlefield under their control this turn"
      | .timesRingTemptedThisGame => "number of times the Ring has tempted them this game"
      | .spellsCastThisTurn => "number of spells cast this turn"
      | .cardsDrawnThisTurn => "number of cards drawn this turn"
      | .cardsDiscardedThisTurn => "number of cards discarded this turn"
      | .cardsMilledThisTurn => "number of cards milled this turn"
      | .otherSpellsManaValueThisTurn => "total mana value of other spells cast this turn"
      | .lifeGainedThisTurn => "life gained this turn"
      | .lifeLostThisTurn => "life lost this turn"
      | .unspentMana => "unspent mana"
      | .unspentManaOfColor c => s!"unspent {c.englishName} mana"
      | .poisonCounters => "poison counters"
      | .opponentsCount => "number of opponents"
      | .dilemmasFacedThisTurn => "number of dilemmas faced this turn"
      | .spellsCastThisGame => "number of spells cast this game"
      | .extraTurnsBegunThisGame => "number of extra turns begun this game"
      | .opponentsAttackedThisTurn => "number of opponents attacked this turn"
      | .opponentsAttackedThisCombat => "number of opponents attacked this combat"
      | .opponentsDealtCombatDamageThisTurn => "number of opponents that were dealt combat damage this turn"
      | .damageDealtToOpponentsThisTurn => "damage dealt to opponents this turn"
      | .damageDealtThisTurn => "damage dealt to them this turn"
      | .speed => "speed"
      | .startingDeckSize => "starting deck size"
      | .startingLife => "starting life total"
      | .commanderCastCount => "number of times you've cast your commander from the command zone this game"
      | .commanderColorIdentityCount => "number of colors in commanders' color identity"
      | .turnsTakenThisGame => "number of turns taken this game"
      | .counterCount k => s!"{k.oracleName} counters"
      | .countersLostThisTurn k => s!"{k.oracleName} counters lost this turn"
      | .timesDescendedThisTurn => "number of times descended this turn"
      | .totalCounters => "number of counters"
      | .cardsPutIntoGraveyardThisTurn => "number of cards put into graveyard this turn"
      | .opponentsWhoLostLifeThisTurn => "number of opponents who lost life this turn"
      | .partySize => "number of creatures in party"
    s!"has {mS} {renderCmpBound op rhsS}"
  | .controls f minC =>
    match minC with
    | .const 1 =>
      let noun := printObjectFilter { ctx with plural := false, capitalize := false } f
      s!"controls {indefinite noun} {noun}"
    | _ =>
      let noun := printObjectFilter { ctx with plural := true, capitalize := false } f
      s!"controls {printValueExpr { ctx with capitalize := false } minC} or more {noun}"
  | .controlsMoreThan other pred =>
    let noun := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    let otherS := printPlayerExpr { ctx with capitalize := false } other
    s!"controls more {noun} than {otherS}"
  | .isSeat _ | .thatPlayer => "is that player"
  | .notAttackedByThisLastCombat => s!"wasn't attacked by {ctx.selfRef} during your last combat"
  | .matchesExpr who => s!"is {printPlayerExpr { ctx with capitalize := false } who}"
  | .isOpponentOf who => s!"is an opponent of {printPlayerExpr { ctx with capitalize := false } who}"
  | .isStartingPlayer => "is the starting player"
  | .isWayBehind => "is way behind"
  | .isAfraidOfYou => "is afraid of you"
  | .controlsMost pred =>
    let noun := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    s!"controls the most {noun}"
  | .beingAttacked => "is being attacked"
  | .attackedYouOrPlaneswalkerThisTurn => "attacked you or a planeswalker you control this turn"
  | .attackedYouThisTurn => "attacked you this turn"
  | .wasDealtCombatDamageThisGameBy pred =>
    let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
    s!"dealt combat damage this game by {indefinite noun} {noun}"
  | .attackingYouDirectly => "is attacking you"
  | .votedForYourChoice => "voted for a choice you voted for"
  | .votedAgainstYourChoice => "voted for a choice you didn't vote for"
  | .lastChoseAnchor anchor => s!"last chose {anchor}"

private partial def printPlayerExpr (ctx : PrintCtx) : PlayerExpr → String
  | .you => "you"
  | .activePlayer => "the active player"
  | .attackingPlayer => "the attacking player"
  | .defendingPlayer => "the defending player"
  | .monarch => "the monarch"
  | .playerToRight .you => "the player to your right"
  | .playerToRight who => s!"the player to the right of {printPlayerExpr ctx who}"
  | .playerToLeft .you => "the player to your left"
  | .playerToLeft who => s!"the player to the left of {printPlayerExpr ctx who}"
  | .target _ => "target player"
  | .allTargets => "those players"
  | .targetOrController _ => "that player or that planeswalker's controller"
  | .controllerOf obj => s!"{printObjectExpr { ctx with capitalize := false } obj}'s controller"
  | .ownerOf obj => s!"{printObjectExpr { ctx with capitalize := false } obj}'s owner"
  | .triggerPlayer .actor => "that player"
  | .triggerPlayer .caster => "that spell's controller"
  | .triggerPlayer .damagedPlayer => "that player"
  | .triggerPlayer .controllerOfSubject => "its controller"
  | .triggerPlayer .ownerOfSubject => "its owner"
  | .triggerPlayer .giftOpponent => "the chosen opponent"
  | .triggerPlayer .assistingPlayer => "that player"
  | .triggerPlayer .defendingPlayer => "defending player"
  | .stepPlayers _ => "that player"
  | .stepSecondaryPlayers _ => "each player who didn't choose the lowest number"
  | .enchantedPlayer => "enchanted player"
  | .matching rel .any =>
    match rel with
    | .you => "you"
    | .opponent => "each opponent"
    | .teammate => "each teammate"
    | .yourTeam => "your team"
    | .anyPlayer => "each player"
  | .matching .opponent (.not (.matchesExpr (.triggerPlayer _))) =>
    "each other opponent"
  | .matching .anyPlayer (.not (.matchesExpr p)) =>
    s!"each player other than {printPlayerExpr { ctx with capitalize := false } p}"
  | .matching .opponent (.not (.matchesExpr p)) =>
    s!"each opponent other than {printPlayerExpr { ctx with capitalize := false } p}"
  | .matching .anyPlayer .isChosenPlayer => "the chosen player"
  | .matching .anyPlayer .mostLife => "the player with the most life or tied for most life"
  | .matching .anyPlayer (.metric .life .eq (.const n)) =>
    s!"each player with exactly {n} life"
  | .matching rel pred =>
    let relS :=
      match rel with
      | .you => "you"
      | .opponent => "each opponent"
      | .teammate => "each teammate"
      | .yourTeam => "your team"
      | .anyPlayer => "each player"
    s!"{relS} who {printPlayerPred { ctx with capitalize := false } pred}"
  | .chosenBy .you (.exact 1) { relation := .opponent, pred := .any } =>
    "an opponent of your choice"
  | .chosenBy _ cnt filter =>
    s!"{renderCountRange cnt} chosen {printPlayerFilter { ctx with plural := true, capitalize := false } filter}"
  | .randomPlayer { relation := .opponent, pred := .any } => "a random opponent"
  | .randomPlayer { relation := .anyPlayer, pred := .any } => "a random player"
  | .randomPlayer filter => s!"a random {printPlayerFilter { ctx with capitalize := false } filter}"
  | .otherChosenPlayer => "the other chosen player"

private partial def printZoneSetSuffix (ctx : PrintCtx) (zs : ZoneSetSpec) : Option String :=
  if zs.zones == #[.battlefield] then none
  else if zs.zones == #[.stack] then some "on the stack"
  else if zs.zones == #[.exile] then some "in exile"
  else if zs.zones == #[.command] then some "in the command zone"
  else if zs.zones == #[.library, .hand, .graveyard, .exile, .command] then
    some "in any zone other than the battlefield or the stack"
  else if zs == ZoneSetSpec.allZones then
    some "in any zone"
  else if zs.zones == #[.exile, .graveyard] && zs.owner == .matching .you then
    some "in exile and in your graveyard"
  else
    let ownerPrefix : String :=
      match zs.owner with
      | .any => "a "
      | .matching { relation := .you, pred := .any } => "your "
      | .matching { relation := .opponent, pred := .any } => "an opponent's "
      | .matching pf => s!"{printPlayerFilter { ctx with capitalize := false } pf}'s "
      | .ofPlayer .you => "your "
      | .ofPlayer pe => s!"{printPlayerExpr { ctx with capitalize := false } pe}'s "
    let zoneWords := zs.zones.toList.map ZoneKind.englishName
    some s!"in {ownerPrefix}{orJoin zoneWords}"

@[noinline] private partial def addObjectPredAnyAtom (ctx : PrintCtx) (zones : ZoneSetSpec)
    (typeIsHead hasCard hasSpell hasPermCard hasToken : Bool) (a : ObjectPred)
    (ps : Array ObjectPred) (acc : PredPartAcc) : PredPartAcc :=
  if a == ObjectPred.historic then
    { acc with superMods := acc.superMods ++ ["historic"] }
  else if ps == #[.combatRole .attacking, .combatRole .blocking] then
    { acc with preMods := acc.preMods ++ ["attacking or blocking"] }
  else if ps == #[.combatRole .attacking, .tapped true] then
    { acc with preMods := acc.preMods ++ ["attacking or tapped"] }
  else if ps == #[.combatRole .attacking, .combatRole .blocking, .tapped true] then
    { acc with preMods := acc.preMods ++ ["attacking, blocking, or tapped"] }
  else if ps == #[.hasDesignation .goaded, .hasDesignation .suspected] ||
          ps == #[.hasDesignation .suspected, .hasDesignation .goaded] then
    { acc with preMods := acc.preMods ++ ["goaded and/or suspected"] }
  else if ps == #[.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .aura) },
                  .hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }] ||
          ps == #[.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) },
                  .hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .aura) }] then
    { acc with thatClauses := acc.thatClauses ++ ["that's enchanted or equipped"] }
  else if ps == #[.hasType .instant, .hasType .sorcery, .hasAdventure] then
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then "that are instant cards, sorcery cards, and/or have an Adventure"
         else "that is an instant card, a sorcery card, or has an Adventure"] }
  else if let some (op0, rhs0, base0) :=
      (match ps.toList with
       | .stat _ op0 rhs0 base0 :: rest =>
         if !rest.isEmpty && rest.all (fun | .stat _ op rhs b => op == op0 && rhs == rhs0 && b == base0 | _ => false) then
           some (op0, rhs0, base0)
         else none
       | _ => none) then
    let ks := ps.toList.filterMap (fun | .stat k _ _ _ => some (if base0 then s!"base {k.oracleWord}" else k.oracleWord) | _ => none)
    let rhsS := printValueExpr { ctx with capitalize := false } rhs0
    let cmpS := match op0, rhs0 with | .eq, .const _ => rhsS | .eq, _ => s!"equal to {rhsS}" | _, _ => renderCmpBound op0 rhsS
    { acc with withClauses := acc.withClauses ++ [s!"{orJoin ks} {cmpS}"] }
  else if ps.all (fun | .hasType _ => true | _ => false) then
    let ws := ps.toList.filterMap (fun
      | .hasType t => some (if ctx.plural && typeIsHead then t.pluralName else t.oracleWord)
      | _ => none)
    { acc with typeWords := acc.typeWords ++ [orJoin ws] }
  else if ps.all (fun | .hasColor (.literal _) => true | _ => false) then
    let cs := ps.toList.filterMap (fun
      | .hasColor (.literal c) => some c.englishName
      | _ => none)
    { acc with colorMods := acc.colorMods ++ [orJoin cs] }
  else if ps == #[.hasSubtype (.literal .plains), .hasSubtype (.literal .island),
      .hasSubtype (.literal .swamp), .hasSubtype (.literal .mountain),
      .hasSubtype (.literal .forest)] then
    { acc with withClauses := acc.withClauses ++ ["a basic land type"] }
  else if ps.all (fun | .hasSubtype (.literal _) => true | _ => false) then
    let ssSing := ps.toList.filterMap (fun
      | .hasSubtype (.literal s) => some s.englishName
      | _ => none)
    let ssPlur := ps.toList.filterMap (fun
      | .hasSubtype (.literal s) => some (pluralSubtypeName s)
      | _ => none)
    { acc with subtypeMods := acc.subtypeMods ++ [(orJoin ssSing, orJoin ssPlur)] }
  else if ps.all (fun | .hasKeyword _ => true | _ => false) then
    let ks := ps.toList.filterMap (fun
      | .hasKeyword k => some k.oracleName
      | _ => none)
    { acc with withClauses := acc.withClauses ++ [orJoin ks] }
  else if ps.all (fun | .stat .manaValue .eq (.const _) false => true | _ => false) && ps.size >= 2 then
    let ns := ps.toList.filterMap (fun
      | .stat .manaValue .eq (.const n) false => some (toString n)
      | _ => none)
    { acc with withClauses := acc.withClauses ++ [s!"mana value {orJoin ns}"] }
  else if let [.stat .power op1 rhs1 true, .stat .toughness op2 rhs2 true] := ps.toList then
    if op1 == op2 && rhs1 == rhs2 then
      let rhsS := printValueExpr { ctx with capitalize := false } rhs1
      let cmpS := match op1, rhs1 with | .eq, .const _ => rhsS | .eq, _ => s!"equal to {rhsS}" | _, _ => renderCmpBound op1 rhsS
      { acc with withClauses := acc.withClauses ++ [s!"base power or toughness {cmpS}"] }
    else
      { acc with thatClauses := acc.thatClauses ++
          [String.intercalate " or " (ps.toList.map (printObjectPredParts ctx · zones))] }
  else
    let mixedWord? : ObjectPred → Option String
      | .hasType t => some (if ctx.plural && typeIsHead then t.pluralName else t.oracleWord)
      | .hasSubtype (.literal s) => some (if ctx.plural && typeIsHead then pluralSubtypeName s else s.englishName)
      | .hasSupertype s => some s.oracleWord
      | .all #[.hasType t1, .hasType t2] =>
        some s!"{t1.oracleWord} {if ctx.plural && typeIsHead then t2.pluralName else t2.oracleWord}"
      | .all #[.tapped true, .hasType t]
      | .all #[.hasType t, .tapped true] =>
        some s!"tapped {if ctx.plural && typeIsHead then t.pluralName else t.oracleWord}"
      | .all #[.otherThan .this, .hasType t]
      | .all #[.hasType t, .otherThan .this] =>
        some s!"other {if ctx.plural && typeIsHead then t.pluralName else t.oracleWord}"
      | .all #[.hasSupertype s, .hasType t]
      | .all #[.hasType t, .hasSupertype s] =>
        some s!"{s.oracleWord} {if ctx.plural && typeIsHead then t.pluralName else t.oracleWord}"
      | .all #[.hasSupertype s, .hasSubtype (.literal sub)]
      | .all #[.hasSubtype (.literal sub), .hasSupertype s] =>
        some s!"{s.oracleWord} {if ctx.plural && typeIsHead then pluralSubtypeName sub else sub.englishName}"
      | .all #[.not (.hasSupertype s), .hasType t]
      | .all #[.hasType t, .not (.hasSupertype s)] =>
        some s!"non{s.oracleWord} {if ctx.plural && typeIsHead then t.pluralName else t.oracleWord}"
      | .all #[.not (.hasType neg), .hasType t]
      | .all #[.hasType t, .not (.hasType neg)] =>
        some s!"non{neg.oracleWord} {if ctx.plural && typeIsHead then t.pluralName else t.oracleWord}"
      | .all #[.not (.hasSubtype (.literal s)), .hasType t]
      | .all #[.hasType t, .not (.hasSubtype (.literal s))] =>
        some s!"non-{s.englishName} {if ctx.plural && typeIsHead then t.pluralName else t.oracleWord}"
      | .not (.hasType neg) => some s!"non{neg.oracleWord}"
      | .colorCount .eq 0 => some "colorless"
      | _ => none
    let mixedWords := ps.toList.filterMap mixedWord?
    if mixedWords.length == ps.size && !mixedWords.isEmpty && acc.typeWords.isEmpty then
      { acc with typeWords := acc.typeWords ++ [orJoin mixedWords] }
    else if acc.typeWords.isEmpty && acc.subtypeMods.isEmpty && !hasCard && !hasSpell && !hasPermCard && !hasToken then
      { acc with typeWords := acc.typeWords ++
          [String.intercalate " or " (ps.toList.map (printObjectPredParts ctx · zones))] }
    else
      let isPredNounDisj := !ps.isEmpty && ps.all fun
        | .hasSubtype (.literal _) | .isToken true | .hasType _ => true
        | _ => false
      if isPredNounDisj then
        let rel := if ctx.plural then "that are " else "that is "
        let parts := ps.toList.map fun
          | .hasSubtype (.literal s) => if ctx.plural then pluralSubtypeName s else s!"{indefinite s.englishName} {s.englishName}"
          | .isToken true => if ctx.plural then "tokens" else "a token"
          | .hasType t => if ctx.plural then t.pluralName else s!"{indefinite t.oracleWord} {t.oracleWord}"
          | p => printObjectPredParts ctx p zones
        { acc with thatClauses := acc.thatClauses ++ [rel ++ String.intercalate " or " parts] }
      else if ps == #[.history .discardedThisTurn, .history .putIntoGraveyardFromLibraryThisTurn] then
        { acc with thatClauses := acc.thatClauses ++ ["that was discarded or put there from a library this turn"] }
      else if let [.hasType t, .stat k op rhs baseOnly] := ps.toList then
        let w := if baseOnly then s!"base {k.oracleWord}" else k.oracleWord
        let rhsS := printValueExpr { ctx with capitalize := false } rhs
        let cmpS := match op, rhs with | .eq, .const _ => rhsS | .eq, _ => s!"equal to {rhsS}" | _, _ => renderCmpBound op rhsS
        let tS := if ctx.plural then t.pluralName else s!"{indefinite t.oracleWord} {t.oracleWord}"
        let rel := if ctx.plural then "that are" else "that's"
        let hasW := if ctx.plural then "that have" else "that has"
        { acc with thatClauses := acc.thatClauses ++ [s!"{rel} {tS} or {hasW} {w} {cmpS}"] }
      else
        { acc with thatClauses := acc.thatClauses ++
            [String.intercalate " or " (ps.toList.map (printObjectPredParts ctx · zones))] }

@[noinline] private partial def addObjectPredHistoryAtom (ctx : PrintCtx)
    (h : ObjectHistoryPred) (acc : PredPartAcc) : PredPartAcc :=
  let clause :=
    match h with
    | .enteredThisTurn => "that entered this turn"
    | .enteredFrom z yourZ =>
      let zS := if yourZ then s!"your {z.englishName}" else renderZonePhrase z
      s!"that entered from {zS}"
    | .attackedThisTurn => "that attacked this turn"
    | .dealtDamageThisTurn combatOnly rec? thisTurnOnly =>
      let dmg := if combatOnly then "combat damage" else "damage"
      let recS :=
        match rec? with
        | none | some .any => ""
        | some (.player pf) => s!" to {printPlayerFilter { ctx with capitalize := false } pf}"
        | some (.object f) => s!" to {printObjectFilter { ctx with capitalize := false } f}"
        | some (.playerOrObject pf f) =>
          s!" to {printPlayerFilter { ctx with capitalize := false } pf} or {printObjectFilter { ctx with capitalize := false } f}"
        | some .ownerOfSource => " to its owner"
      let whenS := if thisTurnOnly then " this turn" else ""
      s!"that dealt {dmg}{recS}{whenS}"
    | .wasDealtDamageThisTurn =>
      if ctx.plural then "that were dealt damage this turn" else "that was dealt damage this turn"
    | .wasDealtDamageByThisThisTurn => s!"dealt damage by {ctx.selfRef} this turn"
    | .receivedCounterThisTurn kind? byPlayer? =>
      let kS := match kind? with
        | some k => s!"one or more {k.oracleName} counters"
        | none => "one or more counters"
      let whoS := match byPlayer? with
        | some { relation := .you, pred := .any } => "you've put"
        | some pf => s!"{printPlayerFilter { ctx with capitalize := false } pf} put"
        | none => "had"
      if byPlayer?.isSome then
        s!"that {whoS} {kS} on this turn"
      else
        s!"that had {kS} put on it this turn"
    | .putIntoGraveyardFromBattlefieldThisTurn => "that were put there from the battlefield this turn"
    | .putIntoGraveyardFromAnywhereThisTurn => "that were put there from anywhere this turn"
    | .putIntoGraveyardFromLibraryThisTurn => "that was put there from their library this turn"
    | .putIntoGraveyardFromOtherThanBattlefieldThisTurn =>
      "that was put there from anywhere other than the battlefield this turn"
    | .drawnThisTurn => "drawn this turn"
    | .discardedThisTurn =>
      if ctx.plural then "that were discarded this turn" else "that was discarded this turn"
    | .crewedThisTurn v =>
      let vS := if v == .this then "it" else printObjectExpr { ctx with capitalize := false } v
      s!"that crewed {vS} this turn"
    | .saddledThisTurn v =>
      let vS := if v == .this then "it" else printObjectExpr { ctx with capitalize := false } v
      s!"that saddled {vS} this turn"
    | .wasCrewedByThisTurn v =>
      let vS := if v == .this then "this permanent" else printObjectExpr { ctx with capitalize := false } v
      s!"crewed by {vS} this turn"
    | .wasCrewedByMatchingThisTurn pred =>
      let pS := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      s!"crewed by {indefinite pS} {pS} this turn"
    | .firstCounterPutThisTurn none => "that had counters put on it for the first time this turn"
    | .firstCounterPutThisTurn (some k) => s!"that had {k.oracleName} counters put on it for the first time this turn"
    | .attackedBattleThisTurn =>
      if ctx.plural then "that attacked a battle this turn" else "that attacked a battle this turn"
    | .playedFromHand =>
      if ctx.plural then "that were played from your hand" else "that was played from your hand"
    | .enteredByThisAbility => "that was put onto the battlefield with this ability"
    | .wasDealtExcessDamageThisTurn =>
      if ctx.plural then "that were dealt excess damage this turn" else "that was dealt excess damage this turn"
    | .activatedThisTurn =>
      if ctx.plural then "that were activated this turn" else "that was activated this turn"
    | .milledThisTurn =>
      if ctx.plural then "that were milled this turn" else "that was milled this turn"
    | .enlistedThisCombat => "that enlisted a creature this combat"
    | .turnedFaceUpThisTurn =>
      if ctx.plural then "that were turned face up this turn" else "that was turned face up this turn"
    | .surveilledIntoGraveyardThisTurn => "you've surveilled this turn"
    | .wasDealtDamageByMatchingThisTurn sp =>
      let pS := printObjectPredParts { ctx with plural := false, capitalize := false } sp .battlefield
      s!"dealt damage this turn by {indefinite pS} {pS}"
    | .blockedOrBlockedByMatchingThisTurn p =>
      let pS := printObjectPredParts { ctx with plural := false, capitalize := false } p .battlefield
      s!"that blocked or was blocked by {indefinite pS} {pS} this turn"
  { acc with thatClauses := acc.thatClauses ++ [clause] }

@[noinline] private partial def addObjectPredNotAtom (ctx : PrintCtx) (zones : ZoneSetSpec)
    (inner : ObjectPred) (acc : PredPartAcc) : PredPartAcc :=
  if inner == ObjectPred.historic then
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then "that aren't historic" else "that's not historic"] }
  else if inner == .hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .aura) } then
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then "that aren't enchanted" else "that isn't enchanted"] }
  else match inner with
  | .hasColor (.literal c) => { acc with colorMods := acc.colorMods ++ [s!"non{c.englishName}"] }
  | .colorCount .eq 2 =>
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then "that aren't exactly two colors" else "that isn't exactly two colors"] }
  | .hasSupertype s => { acc with superMods := acc.superMods ++ [s!"non{s.oracleWord}"] }
  | .hasSubtype (.literal s) =>
    { acc with subtypeMods := acc.subtypeMods ++ [(s!"non-{s.englishName}", s!"non-{pluralSubtypeName s}")] }
  | .hasSubtype .chosenOnSource | .hasSubtype (.fromStep _) =>
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then "that aren't of the chosen type" else "that isn't of the chosen type"] }
  | .hasSubtype (.anyFromStep _) =>
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then "that aren't of a type chosen this way" else "that isn't of a type chosen this way"] }
  | .isKind .outlaw => { acc with preMods := acc.preMods ++ ["non-outlaw"] }
  | .hasType t => { acc with nonTypeMods := acc.nonTypeMods ++ [s!"non{t.oracleWord}"] }
  | .controlledBy { relation := .you, pred := .any } =>
    if acc.ctrlSuffix.contains "you own" then
      { acc with ctrlSuffix := acc.ctrlSuffix ++ ["but don't control"] }
    else
      { acc with ctrlSuffix := acc.ctrlSuffix ++ ["you don't control"] }
  | .ownedBy { relation := .you, pred := .any } =>
    if acc.ctrlSuffix.contains "you control" then
      { acc with ctrlSuffix := acc.ctrlSuffix ++ ["but don't own"] }
    else
      { acc with thatClauses := acc.thatClauses ++ ["you don't own"] }
  | .hasKeyword kw => { acc with withoutClauses := acc.withoutClauses ++ [kw.oracleName] }
  | .named (.literal nm) => { acc with thatClauses := acc.thatClauses ++ [s!"not named {nm}"] }
  | .hasDesignation .monstrous => { acc with preMods := acc.preMods ++ ["non-monstrous"] }
  | .hasDesignation .renowned => { acc with preMods := acc.preMods ++ ["non-renowned"] }
  | .castFrom .hand =>
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then "that weren't cast from your hand" else "that wasn't cast from your hand"] }
  | .castFrom z =>
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then s!"that weren't cast from {renderZonePhrase z}"
         else s!"that wasn't cast from {renderZonePhrase z}"] }
  | .history .activatedThisTurn =>
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then "that weren't activated this turn" else "that wasn't activated this turn"] }
  | .history .attackedThisTurn =>
    { acc with thatClauses := acc.thatClauses ++ ["that didn't attack this turn"] }
  | .history .enteredThisTurn =>
    { acc with thatClauses := acc.thatClauses ++ ["that didn't enter this turn"] }
  | .combatRole .attacking =>
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then "that aren't attacking" else "that isn't attacking"] }
  | .any #[.combatRole .attacking, .combatRole .blocking] =>
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then "that aren't attacking or blocking" else "that isn't attacking or blocking"] }
  | .shares .name o _ =>
    let oS := printObjectExpr { ctx with capitalize := false } o
    let oWithArt :=
      match o with
      | .inZones .. => s!"{indefinite oS} {oS}"
      | _ => oS
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then s!"that don't have the same name as {oWithArt}"
         else s!"that doesn't have the same name as {oWithArt}"] }
  | .shares .creatureType o _ =>
    let oS := printObjectExpr { ctx with capitalize := false } o
    let oWithArt :=
      match o with
      | .inZones .. => s!"{indefinite oS} {oS}"
      | _ => oS
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then s!"that don't share a creature type with {oWithArt}"
         else s!"that doesn't share a creature type with {oWithArt}"] }
  | _ =>
    let cop := if ctx.plural then "aren't" else "isn't"
    { acc with thatClauses := acc.thatClauses ++ [s!"that {cop} {printObjectPredParts ctx inner zones}"] }

@[noinline] private partial def addObjectPredAtomRelStat (ctx : PrintCtx)
    (a : ObjectPred) (acc : PredPartAcc) : PredPartAcc :=
  match a with
  | .controlledBy pf =>
    let s :=
      if pf.pred == .any then
        match pf.relation with
        | .you => "you control"
        | .opponent => "an opponent controls"
        | .teammate => "a teammate controls"
        | _ => s!"{printPlayerFilter { ctx with capitalize := false, plural := false } pf} controls"
      else if pf.pred == .matchesExpr .allTargets then
        "those players control"
      else s!"{printPlayerFilter { ctx with capitalize := false, plural := false } pf} controls"
    { acc with ctrlSuffix := acc.ctrlSuffix ++ [s] }
  | .ownedBy pf =>
    if pf == PlayerFilter.you && acc.ctrlSuffix.contains "you don't control" then
      let rest := acc.ctrlSuffix.filter (· != "you don't control")
      { acc with ctrlSuffix := rest ++ ["you own", "but don't control"] }
    else
    let s :=
      if pf.pred == .any then
        match pf.relation with
        | .you => "you own"
        | .opponent => "an opponent owns"
        | _ => s!"{printPlayerFilter { ctx with capitalize := false, plural := false } pf} owns"
      else s!"{printPlayerFilter { ctx with capitalize := false, plural := false } pf} owns"
    { acc with ctrlSuffix := acc.ctrlSuffix ++ [s] }
  | .hasKeyword kw => { acc with withClauses := acc.withClauses ++ [kw.oracleName] }
  | .stat k op rhs baseOnly =>
    let w := if baseOnly then s!"base {k.oracleWord}" else k.oracleWord
    let rhsS := printValueExpr { ctx with capitalize := false } rhs
    let cmpS :=
      match op, rhs with
      | .eq, .const _ => rhsS
      | .eq, _ => s!"equal to {rhsS}"
      | _, _ => renderCmpBound op rhsS
    { acc with withClauses := acc.withClauses ++ [s!"{w} {cmpS}"] }
  | .statParity k parity =>
    let s :=
      match parity with
      | .odd => s!"odd {k.oracleWord}"
      | .even => s!"even {k.oracleWord}"
      | .chosenOnSource | .fromStep _ => s!"{k.oracleWord} of the chosen quality"
    { acc with withClauses := acc.withClauses ++ [s] }
  | .counterCount k? op rhs =>
    let pron := if ctx.plural then "them" else "it"
    let s :=
      match k? with
      | some k =>
        if op == .ge && rhs == .const 1 then s!"{k.countersPhrase 1} on {pron}"
        else if op == .eq && rhs == .const 0 then s!"no {k.oracleName} counters on {pron}"
        else s!"{renderCmpBound op (printValueExpr { ctx with capitalize := false } rhs)} {k.oracleName} counters on {pron}"
      | none =>
        if op == .ge && rhs == .const 1 then s!"a counter on {pron}"
        else if op == .eq && rhs == .const 0 then s!"no counters on {pron}"
        else s!"{renderCmpBound op (printValueExpr { ctx with capitalize := false } rhs)} counters on {pron}"
    { acc with withClauses := acc.withClauses ++ [s] }
  | .counterParity k? parity =>
    let pron := if ctx.plural then "them" else "it"
    let kS := match k? with | some k => s!"{k.oracleName} " | none => ""
    let prS := match parity with | .even => "an even" | .odd => "an odd" | .chosenOnSource | .fromStep _ => "the chosen parity"
    { acc with withClauses := acc.withClauses ++ [s!"{prS} number of {kS}counters on {pron}"] }
  | _ => acc

@[noinline] private partial def addObjectPredAtomTail (ctx : PrintCtx) (zones : ZoneSetSpec)
    (a : ObjectPred) (acc : PredPartAcc) : PredPartAcc :=
  match a with
  | .controlledBy _ | .ownedBy _ | .hasKeyword _ | .stat .. | .statParity .. | .counterCount .. | .counterParity .. =>
    addObjectPredAtomRelStat ctx a acc
  | .named (.literal n) => { acc with thatClauses := acc.thatClauses ++ [s!"named {n}"] }
  | .named .chosenOnSource => { acc with thatClauses := acc.thatClauses ++ ["with the chosen name"] }
  | .named .anyChosenOnSource => { acc with thatClauses := acc.thatClauses ++ ["with a name chosen for this permanent"] }
  | .hasDesignation d =>
    match d with
    | .ringBearer => { acc with thatClauses := acc.thatClauses ++ ["that's a Ring-bearer"] }
    | .goaded => { acc with preMods := acc.preMods ++ ["goaded"] }
    | .prepared => { acc with preMods := acc.preMods ++ ["prepared"] }
    | .harnessed => { acc with preMods := acc.preMods ++ ["harnessed"] }
    | .saddled => { acc with preMods := acc.preMods ++ ["saddled"] }
    | .solved => { acc with preMods := acc.preMods ++ ["solved"] }
    | .suspected => { acc with preMods := acc.preMods ++ ["suspected"] }
    | .monstrous => { acc with preMods := acc.preMods ++ ["monstrous"] }
    | .renowned => { acc with preMods := acc.preMods ++ ["renowned"] }
    | .classLevel n => { acc with thatClauses := acc.thatClauses ++ [s!"that is level {n} or greater"] }
    | .echoUnpaid => { acc with thatClauses := acc.thatClauses ++ ["whose echo cost hasn't been paid"] }
  | .sameAs ref =>
    let s :=
      match ref with
      | .this => s!"that is {ctx.selfRef}"
      | .attachedHost => "that is enchanted or equipped permanent"
      | .stepVar _ => "that is one of those objects"
      | .chosenObject => "that is the chosen creature"
      | _ => "that is that object"
    { acc with thatClauses := acc.thatClauses ++ [s] }
  | .attachedTo host wasLki =>
    let verb :=
      if wasLki then (if ctx.plural then "that were attached to" else "that was attached to")
      else "attached to"
    { acc with thatClauses := acc.thatClauses ++ [s!"{verb} {printObjectExpr { ctx with capitalize := false } host}"] }
  | .attachedToPlayer pf =>
    let s :=
      if pf.relation == .you && pf.pred == .any then "attached to you"
      else s!"attached to {printPlayerFilter { ctx with capitalize := false } pf}"
    { acc with thatClauses := acc.thatClauses ++ [s] }
  | .protectedBy pf =>
    let s :=
      if pf == .you then "you protect"
      else if pf == .opponent then "an opponent protects"
      else if pf.relation == .anyPlayer && pf.pred == .matchesExpr (.triggerPlayer .damagedPlayer) then
        "that player protects"
      else s!"{printPlayerFilter { ctx with capitalize := false } pf} protects"
    { acc with ctrlSuffix := acc.ctrlSuffix ++ [s] }
  | .hasAttachment f =>
    { acc with withClauses := acc.withClauses ++ [s!"{printObjectFilter { ctx with capitalize := false } f} attached to it"] }
  | .targets tgt =>
    let s :=
      match tgt with
      | .object o => s!"that targets {printObjectExpr { ctx with capitalize := false } o}"
      | .player p => s!"that targets {printPlayerExpr { ctx with capitalize := false } p}"
      | .either o p =>
        s!"that targets {printObjectExpr { ctx with capitalize := false } o} or {printPlayerExpr { ctx with capitalize := false } p}"
    { acc with thatClauses := acc.thatClauses ++ [s] }
  | .shares ch o withAll =>
    match ch with
    | .name =>
      let oS := printObjectExpr { ctx with capitalize := false } o
      let oWithArt :=
        match o with
        | .inZones .. => s!"{indefinite oS} {oS}"
        | _ => oS
      { acc with thatClauses := acc.thatClauses ++ [s!"with the same name as {oWithArt}"] }
    | _ =>
      let chS :=
        match ch with
        | .color => "a color"
        | .cardType => "a card type"
        | .permanentType => "a permanent type"
        | .creatureType => "a creature type"
        | .landType => "a land type"
        | .subtype => "a subtype"
        | .name => "a name"
      let withS :=
        if withAll && o == .costPaidObjects then "each creature tapped this way"
        else if withAll then s!"each of {printObjectExpr { ctx with capitalize := false } o}"
        else printObjectExpr { ctx with capitalize := false } o
      { acc with thatClauses := acc.thatClauses ++ [s!"that shares {chS} with {withS}"] }
  | .wasCast =>
    { acc with thatClauses := acc.thatClauses ++ [if ctx.plural then "that were cast" else "that was cast"] }
  | .castFrom z =>
    { acc with thatClauses := acc.thatClauses ++
        [if ctx.plural then s!"that were cast from {renderZonePhrase z}"
         else s!"that was cast from {renderZonePhrase z}"] }
  | .history h => addObjectPredHistoryAtom ctx h acc
  | .chosenAnchorIs anchor =>
    { acc with thatClauses := acc.thatClauses ++ [s!"whose chosen option is {anchor}"] }
  | .greatestStatAmongControllers k allBf scopeType =>
    let noun := scopeType.pluralName
    let scope := if allBf then s!"among all {noun}" else s!"among {noun} that player controls"
    { acc with withClauses := acc.withClauses ++ [s!"the greatest {k.oracleWord} {scope}"] }
  | .not inner => addObjectPredNotAtom ctx zones inner acc
  | .manaCostOneOf costs =>
    let cs := costs.toList.map toString
    { acc with withClauses := acc.withClauses ++ [s!"mana cost {orJoin cs}"] }
  | .hasSubtypeOnBuddyList =>
    { acc with thatClauses := acc.thatClauses ++ ["whose creature type is on your buddy list"] }
  | .adjacentTo ref =>
    let refS := match ref with | .this => ctx.selfRef | _ => "it"
    { acc with thatClauses := acc.thatClauses ++ [s!"adjacent to {refS}"] }
  | .hostedAt realm =>
    let realmS := match realm with | .this => ctx.selfRef | _ => "it"
    { acc with thatClauses := acc.thatClauses ++ [s!"hosted at {realmS}"] }
  | .unlessBracketRemoved idx inner =>
    { acc with thatClauses := acc.thatClauses ++ [s!"[bracket {idx} - {printObjectPredParts ctx inner zones}]"] }
  | .hasNonbasicLandType =>
    { acc with thatClauses := acc.thatClauses ++ ["that has a nonbasic land type"] }
  | .hasCardTypeFromStep _ =>
    { acc with thatClauses := acc.thatClauses ++ ["of the chosen type"] }
  | .couldBeTargetedByTriggerSpell true =>
    { acc with thatClauses := acc.thatClauses ++ ["another opponent controls that spell could target"] }
  | .couldBeTargetedByTriggerSpell false =>
    { acc with thatClauses := acc.thatClauses ++ ["that spell could target"] }
  | .hasActivatedAbility =>
    { acc with thatClauses := acc.thatClauses ++ ["with activated abilities"] }
  | .hasAdventure =>
    { acc with thatClauses := acc.thatClauses ++ [if ctx.plural then "that have an Adventure" else "that has an Adventure"] }
  | .matchesChosenLandOrNonland _ =>
    { acc with thatClauses := acc.thatClauses ++ ["of the chosen kind"] }
  | .inZone z =>
    { acc with thatClauses := acc.thatClauses ++ [s!"in {renderZonePhrase z}"] }
  | _ => acc

@[noinline] private partial def addObjectPredAtomRoleStatus (ctx : PrintCtx)
    (acc : PredPartAcc) (a : ObjectPred) : PredPartAcc :=
  match a with
  | .otherThan .this =>
    { acc with preMods := acc.preMods ++ [if ctx.plural then "other" else "another"] }
  | .otherThan .attachedHost =>
    { acc with thatClauses := acc.thatClauses ++ ["other than enchanted creature"] }
  | .otherThan .chosenObject =>
    { acc with thatClauses := acc.thatClauses ++ ["other than the chosen permanent"] }
  | .otherThan (.target _) =>
    { acc with thatClauses := acc.thatClauses ++ ["other than the chosen creature"] }
  | .otherThan _ =>
    { acc with preMods := acc.preMods ++ [if ctx.plural then "other" else "another"] }
  | .tapped true => { acc with preMods := acc.preMods ++ ["tapped"] }
  | .tapped false => { acc with preMods := acc.preMods ++ ["untapped"] }
  | .combatRole .attacking => { acc with preMods := acc.preMods ++ ["attacking"] }
  | .combatRole .blocking => { acc with preMods := acc.preMods ++ ["blocking"] }
  | .combatRole .blocked => { acc with preMods := acc.preMods ++ ["blocked"] }
  | .combatRole .unblocked => { acc with preMods := acc.preMods ++ ["unblocked"] }
  | .combatRole .attackingAlone => { acc with thatClauses := acc.thatClauses ++ ["that's attacking alone"] }
  | .combatRole .blockingAlone => { acc with thatClauses := acc.thatClauses ++ ["that's blocking alone"] }
  | .combatRole (.attackingPlayer who) =>
    { acc with thatClauses := acc.thatClauses ++ [s!"attacking {printPlayerExpr { ctx with capitalize := false } who}"] }
  | .combatRole (.attackingPlayerOrPlaneswalker .you) =>
    { acc with thatClauses := acc.thatClauses ++ ["attacking you or a planeswalker you control"] }
  | .combatRole (.attackingPlayerOrPlaneswalker who) =>
    { acc with thatClauses := acc.thatClauses ++ [s!"attacking {printPlayerExpr { ctx with capitalize := false } who} or a planeswalker they control"] }
  | .combatRole .attackingBattle =>
    { acc with thatClauses := acc.thatClauses ++ ["attacking a battle"] }
  | .combatRole (.blockingObject o) =>
    { acc with thatClauses := acc.thatClauses ++ [s!"blocking {printObjectExpr { ctx with capitalize := false } o}"] }
  | .combatRole (.blockedByObject o) =>
    { acc with thatClauses := acc.thatClauses ++ [s!"blocked by {printObjectExpr { ctx with capitalize := false } o}"] }
  | .isFaceDown true => { acc with preMods := acc.preMods ++ ["face-down"] }
  | .isFaceDown false => { acc with preMods := acc.preMods ++ ["face-up"] }
  | .isToken true => acc
  | .isToken false => { acc with preMods := acc.preMods ++ ["nontoken"] }
  | .isCommander => { acc with preMods := acc.preMods ++ ["commander"] }
  | .not .isCommander => { acc with preMods := acc.preMods ++ ["noncommander"] }
  | .isModified => { acc with preMods := acc.preMods ++ ["modified"] }
  | .isPaired => { acc with thatClauses := acc.thatClauses ++ ["that's paired with another creature"] }
  | .pairedWith .this => { acc with thatClauses := acc.thatClauses ++ [s!"that's paired with {ctx.selfRef}"] }
  | .pairedWith _ => { acc with thatClauses := acc.thatClauses ++ ["that's paired with it"] }
  | .isCopy true =>
    { acc with thatClauses := acc.thatClauses ++ [if ctx.plural then "that are copies" else "that's a copy"] }
  | .isCopy false =>
    { acc with thatClauses := acc.thatClauses ++ [if ctx.plural then "that aren't copies" else "that isn't a copy"] }
  | .phasedOut true =>
    { acc with thatClauses := acc.thatClauses ++ [if ctx.plural then "that are phased out" else "that's phased out"] }
  | .phasedOut false => acc
  | _ => acc

@[noinline] private partial def addObjectPredAtomColorTypeKind (ctx : PrintCtx)
    (typeIsHead : Bool) (acc : PredPartAcc) (a : ObjectPred) : PredPartAcc :=
  match a with
  | .hasColor (.literal c) => { acc with colorMods := acc.colorMods ++ [c.englishName] }
  | .hasColor .chosenOnSource | .hasColor (.fromStep _) =>
    { acc with thatClauses := acc.thatClauses ++ ["of the chosen color"] }
  | .hasColor .commanderIdentity =>
    { acc with thatClauses := acc.thatClauses ++ ["in your commander's color identity"] }
  | .colorCount .eq 0 => { acc with colorMods := acc.colorMods ++ ["colorless"] }
  | .colorCount .eq 1 => { acc with colorMods := acc.colorMods ++ ["monocolored"] }
  | .colorCount .ge 1 =>
    { acc with thatClauses := acc.thatClauses ++ [if ctx.plural then "that are one or more colors" else "that's one or more colors"] }
  | .colorCount .eq 2 =>
    { acc with thatClauses := acc.thatClauses ++ [if ctx.plural then "that are exactly two colors" else "that's exactly two colors"] }
  | .colorCount .ge 2 => { acc with colorMods := acc.colorMods ++ ["multicolored"] }
  | .colorCount op n =>
    { acc with thatClauses := acc.thatClauses ++ [s!"with {renderCmpBound op (toString n)} colors"] }
  | .cardTypeCount op n =>
    { acc with thatClauses := acc.thatClauses ++ [s!"with {renderCmpBound op (englishNumber n)} card types"] }
  | .hasSupertype s => { acc with superMods := acc.superMods ++ [s.oracleWord] }
  | .hasSubtype (.literal s) => { acc with subtypeMods := acc.subtypeMods ++ [(s.englishName, pluralSubtypeName s)] }
  | .hasSubtype .chosenOnSource | .hasSubtype (.fromStep _) =>
    { acc with thatClauses := acc.thatClauses ++ ["of the chosen type"] }
  | .hasSubtype (.anyFromStep _) =>
    { acc with thatClauses := acc.thatClauses ++ ["of a type chosen this way"] }
  | .hasType t =>
    { acc with typeWords := acc.typeWords ++ [if ctx.plural && typeIsHead then t.pluralName else t.oracleWord] }
  | .isKind .singleTargetSpell => { acc with withClauses := acc.withClauses ++ ["a single target"] }
  | .isKind .noAbilities => { acc with withClauses := acc.withClauses ++ ["no abilities"] }
  | .isKind .hasManaAbility => { acc with withClauses := acc.withClauses ++ ["mana abilities"] }
  | .isKind .ofChosenCardType => { acc with thatClauses := acc.thatClauses ++ ["of the chosen type"] }
  | .isKind .hasXInManaCost => { acc with withClauses := acc.withClauses ++ ["{X} in its mana cost"] }
  | .isKind .exiledWithSource => { acc with thatClauses := acc.thatClauses ++ [s!"exiled with {ctx.selfRef}"] }
  | .isKind .lastChosenBySource => { acc with thatClauses := acc.thatClauses ++ [s!"last chosen with {ctx.selfRef}"] }
  | .isKind .warpedInExile => { acc with preMods := acc.preMods ++ ["warped"] }
  | .isKind .transformed => { acc with preMods := acc.preMods ++ ["transformed"] }
  | .isKind .hasNonManaActivatedAbility => { acc with withClauses := acc.withClauses ++ ["an activated ability that isn't a mana ability"] }
  | .isKind .hasAnotherActivatedAbility => { acc with withClauses := acc.withClauses ++ ["another activated ability"] }
  | .isKind .hasNonKeywordAbility => { acc with withClauses := acc.withClauses ++ ["an ability that isn't a keyword ability"] }
  | .isKind .hasSacrificeAddColorless => { acc with withClauses := acc.withClauses ++ ["\"Sacrifice this permanent: Add {C}.\""] }
  | .isKind .familiar =>
    { acc with thatClauses := acc.thatClauses ++ [if ctx.plural then "that are familiar" else "that's familiar"] }
  | .isKind .outlaw => { acc with subtypeMods := acc.subtypeMods ++ [("outlaw", "outlaws")] }
  | .isKind .nameless =>
    { acc with thatClauses := acc.thatClauses ++ [if ctx.plural then "that don't have a name" else "that doesn't have a name"] }
  | .isKind .hasTapActivatedAbility =>
    { acc with thatClauses := acc.thatClauses ++ [if ctx.plural then "that have an activated ability with {T} in its cost" else "that has an activated ability with {T} in its cost"] }
  | .isKind .doubleFaced =>
    { acc with preMods := acc.preMods ++ ["double-faced"] }
  | .isKind .suspended =>
    { acc with preMods := acc.preMods ++ ["suspended"] }
  | .isKind .foretold =>
    { acc with preMods := acc.preMods ++ ["foretold"] }
  | _ => acc

@[noinline] private partial def addObjectPredAtom (ctx : PrintCtx) (zones : ZoneSetSpec)
    (typeIsHead hasCard hasSpell hasPermCard hasToken : Bool) (acc : PredPartAcc)
    (a : ObjectPred) : PredPartAcc :=
  match a with
  | .otherThan .. | .tapped .. | .combatRole .. | .isFaceDown ..
  | .isToken .. | .isCommander | .not .isCommander | .isModified | .isPaired | .pairedWith .. | .isCopy .. | .phasedOut .. =>
    addObjectPredAtomRoleStatus ctx acc a
  | .hasColor .. | .colorCount .. | .cardTypeCount .. | .hasSupertype .. | .hasSubtype ..
  | .hasType .. | .isKind .. =>
    addObjectPredAtomColorTypeKind ctx typeIsHead acc a
  | .all _ => acc
  | .any ps => addObjectPredAnyAtom ctx zones typeIsHead hasCard hasSpell hasPermCard hasToken a ps acc
  | _ => addObjectPredAtomTail ctx zones a acc

private partial def printObjectPredParts (ctx : PrintCtx) (pred : ObjectPred)
    (zones : ZoneSetSpec) : String :=
  if pred == .all #[.isCommander, .ownedBy .you] && zones == .battlefield then
    "your commander"
  else if pred == .all #[.isCommander, .controlledBy .you, .ownedBy .you] && zones == .battlefield then
    "your commander you control"
  else if let some (sub, nm) :=
      (match pred with
       | .all #[.any #[.hasSubtype (.literal s), .named (.literal n)], .isKind .card, .ownedBy { relation := .you, pred := .any }]
       | .all #[.isKind .card, .ownedBy { relation := .you, pred := .any }, .any #[.hasSubtype (.literal s), .named (.literal n)]] =>
         if zones.zones == #[ZoneKind.exile, .graveyard] then some (s, n) else none
       | _ => none) then
    s!"cards you own in exile and in your graveyard that are {pluralSubtypeName sub} or are named {nm}"
  else if let some (p1, p2) :=
      (match pred with
       | .all #[.any #[a, b], .isKind .card]
       | .all #[.isKind .card, .any #[a, b]] =>
         let hasTrailing (x : ObjectPred) : Bool :=
           match x with
           | .all qs => qs.any fun | .stat .. | .hasKeyword _ | .counterCount .. | .history _ | .hasSubtype _ | .not (.hasSubtype _) => true | _ => false
           | .stat .. | .hasKeyword _ | .counterCount .. | .history _ => true
           | _ => false
         let isDiscOrMill :=
           match a, b with
           | .history .discardedThisTurn, .history .putIntoGraveyardFromLibraryThisTurn => true
           | _, _ => false
         if (hasTrailing a || hasTrailing b) && !isDiscOrMill then some (a, b) else none
       | _ => none) then
    let s1 := printObjectPredParts { ctx with plural := false, capitalize := false } (.all #[p1, .isKind .card]) zones
    let s2 := printObjectPredParts { ctx with plural := false, capitalize := false } (.all #[p2, .isKind .card]) zones
    s!"{s1} or {indefinite s2} {s2}"
  else if let some ps :=
      (match pred with
       | .all #[.any xs, .isKind .card]
       | .all #[.isKind .card, .any xs] =>
         if xs.size ≥ 3 then
           let hasTrailing (x : ObjectPred) : Bool :=
             match x with
             | .all qs => qs.any fun | .stat .. | .hasKeyword _ | .counterCount .. | .history _ | .hasSubtype _ | .not (.hasSubtype _) => true | _ => false
             | .stat .. | .hasKeyword _ | .counterCount .. | .history _ => true
             | _ => false
           if xs.any hasTrailing then some xs else none
         else none
       | _ => none) then
    let items := ps.toList.map fun p =>
      printObjectPredParts { ctx with plural := false, capitalize := false } (.all #[p, .isKind .card]) zones
    match items with
    | first :: rest =>
      match rest.reverse with
      | last :: revMid =>
        let midStrs := revMid.reverse.map fun s => s!"{indefinite s} {s}"
        let parts := first :: midStrs
        s!"{String.intercalate ", " parts}, or {indefinite last} {last}"
      | [] => first
    | [] => ""
  else
  let rec flattenAll : ObjectPred → List ObjectPred
    | .all ps => ps.toList.flatMap flattenAll
    | single => [single]
  let rawAtoms : List ObjectPred := flattenAll pred
  let hasNotAtkAndEnt :=
    rawAtoms.contains (.not (.history .attackedThisTurn)) &&
    rawAtoms.contains (.not (.history .enteredThisTurn))
  let rawAtoms :=
    if hasNotAtkAndEnt then
      rawAtoms.filter fun a => a != .not (.history .attackedThisTurn) && a != .not (.history .enteredThisTurn)
    else rawAtoms
  let worthyAtoms : List ObjectPred :=
    [.hasSupertype .legendary,
     .not (.hasSubtype (.literal .villain)),
     .any #[.hasColor (.literal .red), .hasColor (.literal .white)],
     .hasType .creature]
  let isWorthy := worthyAtoms.all (fun w => rawAtoms.contains w)
  let atoms : List ObjectPred :=
    if isWorthy then rawAtoms.filter (fun a => !worthyAtoms.contains a)
    else rawAtoms
  let isBf := zones.zones == #[.battlefield]
  let isStack := zones.zones == #[.stack]
  let hasCard := atoms.any (· == .isKind .card)
  let hasPermCard := atoms.any (· == .isKind .permanentCard)
  let hasModalSpell := atoms.any (· == .isKind .modalSpell)
  let hasSingleTargetSpell := atoms.any (· == .isKind .singleTargetSpell)
  let hasSpell := atoms.any (· == .isKind .spell) || hasModalSpell || hasSingleTargetSpell
  let hasToken := atoms.any (· == .isToken true)
  let hasAbility := atoms.any (· == .isKind .stackAbility)
  let typeIsHead := !hasCard && !hasPermCard && !hasSpell && !hasToken && !hasAbility && isBf
  let initAcc : PredPartAcc := {
    preMods := (if hasModalSpell then ["modal"] else []) ++ (if isWorthy then ["worthy"] else [])
    typeWords := if isWorthy then [if ctx.plural && typeIsHead then "creatures" else "creature"] else []
  }
  let acc := atoms.foldl (addObjectPredAtom ctx zones typeIsHead hasCard hasSpell hasPermCard hasToken) initAcc
  let acc :=
    if hasNotAtkAndEnt then { acc with thatClauses := acc.thatClauses ++ ["that didn't attack or enter this turn"] }
    else acc
  let zoneSuffix :=
    match printZoneSetSuffix ctx zones with
    | some z => [z]
    | none => []
  assembleObjectPredParts ctx isBf isStack hasCard hasPermCard hasSpell hasToken hasAbility zoneSuffix acc

private partial def printObjectFilter (ctx : PrintCtx) (f : ObjectFilter) : String :=
  printObjectPredParts ctx f.pred f.zones

private partial def printObjectExpr (ctx : PrintCtx) : ObjectExpr → String
  | .this => ctx.selfRef
  | .grantor => "the permanent that granted this ability"
  | .tokenCreator _ => "the permanent that created it"
  | .target _ => "target"
  | .outerTarget 0 => "that previously targeted permanent"
  | .outerTarget i => s!"outer target {i + 1}"
  | .allTargets => "each target"
  | .attachedHost => "enchanted or equipped permanent"
  | .triggerSubject => "that object"
  | .targetsOf stackObj => s!"objects targeted by {printObjectExpr { ctx with capitalize := false } stackObj}"
  | .sourceOf stackObj => s!"the source of {printObjectExpr { ctx with capitalize := false } stackObj}"
  | .stepObjects v => if v.idx == 0 then "those objects" else s!"the objects from step {v.idx}"
  | .linkedExile src => s!"cards exiled with {printObjectExpr { ctx with capitalize := false } src}"
  | .linkedObjects src => s!"objects linked with {printObjectExpr { ctx with capitalize := false } src}"
  | .craftedWith .this =>
    if ctx.plural then "the exiled cards used to craft it" else "an exiled card used to craft it"
  | .craftedWith src =>
    let srcS := printObjectExpr { ctx with capitalize := false } src
    if ctx.plural then s!"the exiled cards used to craft {srcS}" else s!"an exiled card used to craft {srcS}"
  | .costPaidObjects => "those exiled cards"
  | .costPaidDiscards => "the discarded cards"
  | .costPaidExiled => "the exiled card"
  | .convokedByThis => s!"creatures that convoked {ctx.selfRef}"
  | .candidate => "it"
  | .spellsCastThisTurn pf beforeTrig =>
    let suf := if beforeTrig then " before it this turn" else " this turn"
    if pf == .any then s!"spells cast{suf}"
    else if pf == .you then s!"spells you've cast{suf}"
    else if pf == .opponent then s!"spells your opponents cast{suf}"
    else s!"spells {printPlayerFilter { ctx with capitalize := false } pf} cast{suf}"
  | .sacrificedThisTurn pf =>
    if pf == .any then "permanents sacrificed this turn"
    else if pf == .you then "permanents you've sacrificed this turn"
    else if pf == .opponent then "permanents your opponents sacrificed this turn"
    else s!"permanents {printPlayerFilter { ctx with capitalize := false } pf} sacrificed this turn"
  | .inZones zs pred =>
    if zs == .exile && (match pred with | .sameAs (.stepVar _) => true | _ => false) then
      "those cards that are still exiled"
    else printObjectPredParts ctx pred zs
  | .topOfLibrary owner cnt =>
    let whoS :=
      match owner with
      | .you => "your"
      | pe => s!"{printPlayerExpr { ctx with capitalize := false } pe}'s"
    match cnt with
    | .const 1 => s!"the top card of {whoS} library"
    | .binary .divCeil (.playerMetric .librarySize o2) (.const 2) =>
      if o2 == owner then s!"the top half of {whoS} library, rounded up"
      else s!"the top {printValueExpr { ctx with capitalize := false } cnt} cards of {whoS} library"
    | .binary .divFloor (.playerMetric .librarySize o2) (.const 2) =>
      if o2 == owner then s!"the top half of {whoS} library, rounded down"
      else s!"the top {printValueExpr { ctx with capitalize := false } cnt} cards of {whoS} library"
    | _ => s!"the top {printValueExpr { ctx with capitalize := false } cnt} cards of {whoS} library"
  | .bottomOfLibrary owner cnt =>
    let whoS :=
      match owner with
      | .you => "your"
      | pe => s!"{printPlayerExpr { ctx with capitalize := false } pe}'s"
    match cnt with
    | .const 1 => s!"the bottom card of {whoS} library"
    | _ => s!"the bottom {printValueExpr { ctx with capitalize := false } cnt} cards of {whoS} library"
  | .triggerBand => "the other creatures in that band"
  | .triggerAttachment => "that attachment"
  | .extremum dir m among =>
    let adj := match dir with | .max => "greatest" | .min => "least"
    s!"{printObjectExpr { ctx with plural := false, capitalize := false } among} with the {adj} {m.oracleWord}"
  | .filter (.spellsCastThisTurn .any false) (.otherThan .this) =>
    "other spells cast this turn"
  | .filter objs pred =>
    s!"{printObjectExpr { ctx with capitalize := false } objs} matching {printObjectPredParts { ctx with capitalize := false } pred .battlefield}"
  | .union es =>
    String.intercalate " and " (es.toList.map (printObjectExpr { ctx with capitalize := false }))
  | .diff a b =>
    s!"{printObjectExpr { ctx with capitalize := false } a} other than {printObjectExpr { ctx with capitalize := false } b}"
  | .manifestDreadGraveyard => "a card you put into your graveyard this way"

@[noinline] private partial def printValueBinary (ctx : PrintCtx) (op : ArithOp)
    (a b : ValueExpr) : String :=
  match op, a, b with
  | .mul, .const 2, x => s!"twice {printValueExpr { ctx with capitalize := false } x}"
  | .divFloor, x, .const 2 =>
    s!"half {printValueExpr { ctx with capitalize := false } x}, rounded down"
  | .divCeil, x, .const 2 =>
    s!"half {printValueExpr { ctx with capitalize := false } x}, rounded up"
  | .add, a, b =>
    s!"{printValueExpr { ctx with capitalize := false } a} plus {printValueExpr { ctx with capitalize := false } b}"
  | .sub, .objectStat .manaValue .triggerSubject, .manaSpent .triggerSubject false false none false none =>
    "the difference"
  | .sub, a, b =>
    s!"{printValueExpr { ctx with capitalize := false } a} minus {printValueExpr { ctx with capitalize := false } b}"
  | .mul, a, b =>
    s!"{printValueExpr { ctx with capitalize := false } a} times {printValueExpr { ctx with capitalize := false } b}"
  | .divFloor, a, b =>
    s!"{printValueExpr { ctx with capitalize := false } a} divided by {printValueExpr { ctx with capitalize := false } b}, rounded down"
  | .divCeil, a, b =>
    s!"{printValueExpr { ctx with capitalize := false } a} divided by {printValueExpr { ctx with capitalize := false } b}, rounded up"
  | .max, a, b =>
    s!"the greater of {printValueExpr { ctx with capitalize := false } a} and {printValueExpr { ctx with capitalize := false } b}"
  | .min, a, b =>
    s!"the lesser of {printValueExpr { ctx with capitalize := false } a} and {printValueExpr { ctx with capitalize := false } b}"
  | .absDiff, a, b =>
    s!"the difference between {printValueExpr { ctx with capitalize := false } a} and {printValueExpr { ctx with capitalize := false } b}"
  | .pow, a, b =>
    s!"{printValueExpr { ctx with capitalize := false } a}^{printValueExpr { ctx with capitalize := false } b}"

private partial def printValueExpr (ctx : PrintCtx) : ValueExpr → String
  | .const n => toString n
  | .chosenX => "X"
  | .eventAmount => "that amount"
  | .objectStat k .candidate =>
    s!"its {k.oracleWord}"
  | .objectStat k obj =>
    s!"{printObjectExpr { ctx with plural := false, capitalize := false } obj}'s {k.oracleWord}"
  | .objectBaseStat k .candidate =>
    s!"its base {k.oracleWord}"
  | .objectBaseStat k obj =>
    s!"{printObjectExpr { ctx with plural := false, capitalize := false } obj}'s base {k.oracleWord}"
  | .counterCount (some k) obj =>
    s!"the number of {k.oracleName} counters on {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .counterCount none obj =>
    s!"the number of counters on {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .counterKindCount obj =>
    s!"the number of different kinds of counters on {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .castTimeGreatestPower =>
    "the greatest power among creatures you controlled as you cast this spell"
  | .aggregate op metric objs =>
    printValueAggregate op metric (printObjectExpr { ctx with plural := true, capitalize := false } objs)
  | .basicLandTypeCount objs =>
    s!"the number of basic land types among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .distinctManaValueCount objs =>
    s!"the number of different mana values among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .cardTypeCount objs =>
    s!"the number of card types among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .permanentTypeCount objs =>
    s!"the number of permanent types among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .subtypeCount cat objs =>
    s!"the number of {cat.oraclePhrase} among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .colorCountAmong objs =>
    s!"the number of colors among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .playerMetric m who =>
    let isYou := who == .you
    let poss := if isYou then "your" else s!"{printPlayerExpr { ctx with capitalize := false } who}'s"
    let subj := if isYou then "you" else printPlayerExpr { ctx with capitalize := false } who
    printValuePlayerMetric m isYou poss subj
  | .maxPlayerMetric .life { relation := .anyPlayer, pred := .any } =>
    "the highest life total among all players"
  | .maxPlayerMetric .life pf =>
    s!"the highest life total among {printPlayerFilter { ctx with plural := true, capitalize := false } pf}"
  | .maxPlayerMetric m pf =>
    s!"the greatest {printValuePlayerMetric m false "their" "that player"} among {printPlayerFilter { ctx with plural := true, capitalize := false } pf}"
  | .maxControlled who pred =>
    let whoS := printPlayerFilter { ctx with plural := false, capitalize := false } who
    let noun := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    s!"the greatest number of {noun} {whoS} controls"
  | .ifCastPred p tv ev =>
    s!"{printValueExpr { ctx with capitalize := false } tv} if {printCastPred p}, otherwise {printValueExpr { ctx with capitalize := false } ev}"
  | .manaSymbols _ objs (some _) =>
    s!"the number of mana symbols of the chosen color in the mana costs of {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .manaSymbols cols objs none =>
    if cols.isColorless then
      s!"the number of mana symbols in the mana costs of {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
    else
      let colNames := String.intercalate " and " (cols.toList.map Color.englishName)
      s!"the number of {colNames} mana symbols in the mana costs of {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .manaSpent obj false false none false none =>
    s!"the amount of mana spent to cast {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .manaSpent obj true false none false none =>
    s!"the number of colors of mana spent to cast {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .manaSpent obj _ false none false (some cr) =>
    let colS := match cr with
      | .literal c => c.englishName
      | .chosenOnSource | .fromStep _ => "chosen color"
      | .commanderIdentity => "commander's color identity"
    s!"the amount of {colS} mana spent to cast {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .manaSpent obj _ true none _ _ =>
    s!"the amount of mana from an artifact source spent to cast {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .manaSpent obj _ _ none true _ =>
    s!"the amount of mana from creatures spent to cast {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .manaSpent obj _ _ (some sr) _ _ =>
    let subS := match sr with
      | .literal s => s.englishName
      | .chosenOnSource | .fromStep _ => "chosen type"
      | .anyFromStep _ => "type chosen this way"
    s!"the amount of mana from {indefinite subS} {subS} spent to cast {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .castCount k obj =>
    printValueCastCount k (printObjectExpr { ctx with plural := false, capitalize := false } obj)
  | .stepMetric m _ => printValueStepMetric m
  | .targetCount => "the number of targets"
  | .targetCountOf .triggerSubject => "the number of targets of that spell"
  | .targetCountOf obj =>
    s!"the number of targets of {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .chosenNumberOnSource => "the chosen number"
  | .etbLifePaidOnSource => s!"the life paid as {ctx.selfRef} entered"
  | .countSacrificedThisTurn who pred exclCost =>
    let whoS := if who == .you then "you've" else s!"{printPlayerExpr { ctx with capitalize := false } who} has"
    let predS := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    let oth := if exclCost then "other " else ""
    s!"the number of {oth}{predS} {whoS} sacrificed this turn"
  | .countTurnEvents .enteredBattlefield who pred =>
    let predS := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    let whoS :=
      match who with
      | { relation := .you, pred := .any } => " under your control"
      | { relation := .anyPlayer, pred := .any } => ""
      | pf => s!" under {printPlayerFilter { ctx with capitalize := false } pf}'s control"
    s!"the number of {predS} that entered the battlefield{whoS} this turn"
  | .countTurnEvents .died who pred =>
    let predS := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    let whoS :=
      match who with
      | { relation := .you, pred := .any } => " under your control"
      | { relation := .anyPlayer, pred := .any } => ""
      | pf => s!" under {printPlayerFilter { ctx with capitalize := false } pf}'s control"
    s!"the number of {predS} that died{whoS} this turn"
  | .countTurnEvents .attacked who pred =>
    let predS := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    let whoS :=
      match who with
      | { relation := .you, pred := .any } => " you controlled"
      | { relation := .anyPlayer, pred := .any } => ""
      | pf => s!" {printPlayerFilter { ctx with capitalize := false } pf} controlled"
    s!"the number of {predS}{whoS} that attacked this turn"
  | .countTurnEvents .createdTokens who pred =>
    let predS :=
      if pred == .anyObject then "tokens"
      else
        let p := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
        if p.endsWith " tokens" || p == "tokens" then p else s!"{p} tokens"
    let whoS :=
      match who with
      | { relation := .you, pred := .any } => "you created"
      | { relation := .anyPlayer, pred := .any } => "created"
      | pf => s!"{printPlayerFilter { ctx with capitalize := false } pf} created"
    s!"the number of {predS} {whoS} this turn"
  | .countTurnEvents .putIntoGraveyardFromHandOrLibrary who pred =>
    let predS :=
      if pred == .anyObject || pred == .isKind .card then "cards"
      else printObjectPredParts { ctx with plural := true, capitalize := false } pred .yourGraveyard
    let gyS :=
      match who with
      | { relation := .you, pred := .any } => "your graveyard from your hand or library"
      | { relation := .anyPlayer, pred := .any } => "a graveyard from a hand or library"
      | pf =>
        let pS := printPlayerFilter { ctx with capitalize := false } pf
        s!"{pS}'s graveyard from {pS}'s hand or library"
    s!"the number of {predS} that were put into {gyS} this turn"
  | .countTurnEvents .exiledFromBattlefield who pred =>
    let predS := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    let whoS :=
      match who with
      | { relation := .you, pred := .any } => " under your control"
      | { relation := .opponent, pred := .any } => " under your opponents' control"
      | { relation := .anyPlayer, pred := .any } => ""
      | pf => s!" under {printPlayerFilter { ctx with capitalize := false } pf}'s control"
    s!"the number of {predS} that were exiled{whoS} this turn"
  | .countTurnEvents .distinctDamageSources who _ =>
    let whoS :=
      match who with
      | { relation := .you, pred := .any } => " you controlled"
      | { relation := .anyPlayer, pred := .any } => ""
      | pf => s!" {printPlayerFilter { ctx with capitalize := false } pf} controlled"
    s!"the number of sources{whoS} that dealt damage this turn"
  | .countTurnEvents .cardPutIntoGraveyardFromAnywhere who pred =>
    let predS :=
      if pred == .anyObject || pred == .isKind .card then "cards"
      else printObjectPredParts { ctx with plural := true, capitalize := false } pred .yourGraveyard
    let gyS :=
      match who with
      | { relation := .you, pred := .any } => "your graveyard"
      | { relation := .anyPlayer, pred := .any } => "graveyards"
      | pf => s!"{printPlayerFilter { ctx with capitalize := false } pf}'s graveyard"
    s!"the number of {predS} that were put into {gyS} from anywhere this turn"
  | .countTurnEvents .cardPutIntoGraveyardFromOtherThanBattlefield who pred =>
    let predS :=
      if pred == .anyObject || pred == .isKind .card then "cards"
      else printObjectPredParts { ctx with plural := true, capitalize := false } pred .yourGraveyard
    let gyS :=
      match who with
      | { relation := .you, pred := .any } => "your graveyard"
      | { relation := .anyPlayer, pred := .any } => "graveyards"
      | pf => s!"{printPlayerFilter { ctx with capitalize := false } pf}'s graveyard"
    s!"the number of {predS} that were put into {gyS} from anywhere other than the battlefield this turn"
  | .countTurnEvents .leftBattlefield who pred =>
    let predS := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    let whoS :=
      match who with
      | { relation := .you, pred := .any } => " under your control"
      | { relation := .anyPlayer, pred := .any } => ""
      | pf => s!" under {printPlayerFilter { ctx with capitalize := false } pf}'s control"
    s!"the number of {predS} that left the battlefield{whoS} this turn"
  | .spellChosenX obj =>
    s!"the value of X of {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .maxSameNameCount objs =>
    let objsS := printObjectExpr { ctx with plural := true, capitalize := false } objs
    s!"the largest number of {objsS} with the same name as one another"
  | .maxSharingCreatureType objs =>
    let objsS := printObjectExpr { ctx with plural := true, capitalize := false } objs
    s!"the greatest number of {objsS} that have a creature type in common"
  | .noncreatureSubtypeCount objs =>
    let objsS := printObjectExpr { ctx with plural := true, capitalize := false } objs
    s!"the number of noncreature subtypes among {objsS}"
  | .unlockedDoorCount who =>
    if who == .you then "the number of unlocked doors among Rooms you control"
    else if who == .any then "the number of unlocked doors among Rooms on the battlefield"
    else s!"the number of unlocked doors among Rooms {printPlayerFilter { ctx with capitalize := false } who} controls"
  | .distinctUnlockedDoorNames who =>
    if who == .you then "the number of unlocked doors with different names among Rooms you control"
    else if who == .any then "the number of unlocked doors with different names among Rooms on the battlefield"
    else s!"the number of unlocked doors with different names among Rooms {printPlayerFilter { ctx with capitalize := false } who} controls"
  | .damageDealtToByPlayerThisTurn recObj byP =>
    let recS := printObjectExpr { ctx with capitalize := false } recObj
    let byS := printPlayerExpr { ctx with capitalize := false } byP
    s!"the amount of damage dealt to {recS} this turn by sources {byS} controlled"
  | .damageDealtToThisTurn recObj =>
    let recS := printObjectExpr { ctx with capitalize := false } recObj
    s!"the amount of damage dealt to {recS} this turn"
  | .playersWhoLostCount =>
    "the number of players who have lost the game"
  | .excessDamageDealtThisTurn obj =>
    let objS := printObjectExpr { ctx with capitalize := false } obj
    s!"the excess damage dealt to {objS} this turn"
  | .distinctExactTwoColorPairs objs =>
    let objsS := printObjectExpr { ctx with plural := true, capitalize := false } objs
    s!"the number of different color pairs among {objsS} that are exactly two colors"
  | .chosenColorsMatchingCount obj =>
    let objS := printObjectExpr { ctx with plural := false, capitalize := false } obj
    s!"the number of the chosen colors {objS} is"
  | .damageDealtBySourcesThisTurn who sp combatOnly noncombatOnly =>
    let dmgW := if combatOnly then "combat damage" else if noncombatOnly then "noncombat damage" else "damage"
    let spS :=
      match sp with
      | .hasColor (.literal c) => s!"{c.englishName} sources"
      | .anyObject => "sources"
      | other =>
        let s := printObjectPredParts { ctx with plural := false, capitalize := false } other .allZones
        s!"{s} sources"
    let whoS :=
      if who == .you then " you controlled"
      else if who == .any then ""
      else s!" {printPlayerFilter { ctx with capitalize := false } who} controlled"
    s!"the amount of {dmgW} {spS}{whoS} dealt this turn"
  | .sumPowerDiedThisTurn pred =>
    let predS := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    s!"the total power of {predS} that died this turn"
  | .countersPutThisTurn who k? pred =>
    let kS := match k? with | some k => s!"{k.oracleName} " | none => ""
    let whoS :=
      if who == .you then "you've"
      else s!"{printPlayerFilter { ctx with capitalize := false } who} has"
    let predS := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    s!"the number of {kS}counters {whoS} put on {predS} this turn"
  | .cycledNamedCountThisGame who nm =>
    let whoS :=
      if who == .you then "you've"
      else s!"{printPlayerExpr { ctx with capitalize := false } who} has"
    let nmS := match nm with
      | .literal s => s
      | .chosenOnSource => "the chosen name"
      | .anyChosenOnSource => "a chosen name"
    s!"the number of times {whoS} cycled a card named {nmS} this game"
  | .binary op a b => printValueBinary ctx op a b

end

instance : ToOracle PlayerFilter where toOracle ctx x := applyCap ctx (printPlayerFilter ctx x)
instance : ToOracle PlayerPred where toOracle ctx x := applyCap ctx (printPlayerPred ctx x)
instance : ToOracle PlayerExpr where toOracle ctx x := applyCap ctx (printPlayerExpr ctx x)
instance : ToOracle ObjectPred where
  toOracle ctx x := applyCap ctx (printObjectPredParts ctx x .battlefield)
instance : ToOracle ObjectFilter where toOracle ctx x := applyCap ctx (printObjectFilter ctx x)
instance : ToOracle ObjectExpr where toOracle ctx x := applyCap ctx (printObjectExpr ctx x)
instance : ToOracle ObjectOrPlayerExpr where
  toOracle ctx x := applyCap ctx <|
    match x with
    | .object o => printObjectExpr { ctx with capitalize := false } o
    | .player p => printPlayerExpr { ctx with capitalize := false } p
    | .either o p =>
      s!"{printObjectExpr { ctx with capitalize := false } o} or {printPlayerExpr { ctx with capitalize := false } p}"
instance : ToOracle ValueExpr where toOracle ctx x := applyCap ctx (printValueExpr ctx x)

instance : ToOracle LibraryPosSpec where
  toOracle ctx
    | .top => applyCap ctx "on top of its owner's library"
    | .bottom => applyCap ctx "on the bottom of its owner's library"
    | .bottomRandom => applyCap ctx "on the bottom of its owner's library in a random order"
    | .fromTop (.const 1) => applyCap ctx "into its owner's library second from the top"
    | .fromTop (.const 2) => applyCap ctx "into its owner's library third from the top"
    | .fromTop (.const 3) => applyCap ctx "into its owner's library fourth from the top"
    | .fromTop (.const 4) => applyCap ctx "into its owner's library fifth from the top"
    | .fromTop v =>
      applyCap ctx s!"{printValueExpr { ctx with capitalize := false } v} from the top of its owner's library"
    | .shuffledIn => applyCap ctx "shuffled into its owner's library"

private def printEventHistory (ctx : PrintCtx) : EventHistoryPred → String
  | .scriedThisTurn { relation := .you, pred := .any } => "you've scried this turn"
  | .scriedThisTurn pf => s!"{printPlayerFilter { ctx with capitalize := false } pf} scried this turn"
  | .surveilledThisTurn { relation := .you, pred := .any } => "you've surveilled this turn"
  | .surveilledThisTurn pf =>
    s!"{printPlayerFilter { ctx with capitalize := false } pf} surveilled this turn"
  | .eventOccurredThisTurn who pat => printEventAtTurn ctx who pat "this turn"
  | .eventOccurredLastTurn who pat => printEventAtTurn ctx who pat "last turn"
  | .playerAttackedYouLastTurn => "a player attacked you during their last turn"
  | .nthResolutionThisTurn 1 => "this is the first time this ability has resolved this turn"
  | .nthResolutionThisTurn 2 => "this is the second time this ability has resolved this turn"
  | .nthResolutionThisTurn 3 => "this is the third time this ability has resolved this turn"
  | .nthResolutionThisTurn 4 => "this is the fourth time this ability has resolved this turn"
  | .nthResolutionThisTurn 5 => "this is the fifth time this ability has resolved this turn"
  | .nthResolutionThisTurn n => s!"this is time {n} this ability has resolved this turn"
  | .optionalOnceUnusedThisTurn => "this optional effect hasn't been used this turn"
  | .thisAbilityAddedManaThisTurn => "you've added mana with this ability this turn"
  | .noSpellsCastLastTurn => "no spells were cast last turn"
  | .anyPlayerCastMinSpellsLastTurn n => s!"a player cast {englishNumber n} or more spells last turn"
  | .thisAbilityActivatedAtLeastThisTurn n =>
    s!"this ability has been activated {englishNumber n} or more times this turn"
  | .wasMonarchAtTurnStart { relation := .you, pred := .any } =>
    "you were the monarch as the turn began"
  | .wasMonarchAtTurnStart pf =>
    s!"{printPlayerFilter { ctx with capitalize := false } pf} was the monarch as the turn began"
  | .planeswalkedToThisThisTurn { relation := .you, pred := .any } =>
    s!"you planeswalked to {ctx.selfRef} this turn"
  | .planeswalkedToThisThisTurn pf =>
    s!"{printPlayerFilter { ctx with capitalize := false } pf} planeswalked to {ctx.selfRef} this turn"
  | .dealtCombatDamageSinceLastTurn { relation := .you, pred := .any } =>
    "you've been dealt combat damage since your last turn"
  | .dealtCombatDamageSinceLastTurn pf =>
    s!"{printPlayerFilter { ctx with capitalize := false } pf} has been dealt combat damage since their last turn"
  | .counterRemovedFromControlledThisTurn { relation := .you, pred := .any } k =>
    s!"{indefinite k.oracleName} {k.oracleName} counter was removed from a permanent you controlled this turn"
  | .counterRemovedFromControlledThisTurn pf k =>
    s!"{indefinite k.oracleName} {k.oracleName} counter was removed from a permanent {printPlayerFilter { ctx with capitalize := false } pf} controlled this turn"
where
  printEventAtTurn (ctx : PrintCtx) (who : PlayerFilter) (pat : EventPattern) (whenS : String) : String :=
    let whoS :=
      match who with
      | { relation := .you, pred := .any } => "you"
      | pf => printPlayerFilter { ctx with capitalize := false } pf
    match pat with
    | .permanentEntered pred 1 =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      let under :=
        match who with
        | { relation := .anyPlayer, pred := .any } => ""
        | { relation := .you, pred := .any } => " under your control"
        | pf => s!" under {printPlayerFilter { ctx with capitalize := false } pf}'s control"
      s!"{indefinite noun} {noun} entered{under} {whenS}"
    | .permanentEntered pred n =>
      let noun := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
      let under :=
        match who with
        | { relation := .anyPlayer, pred := .any } => ""
        | { relation := .you, pred := .any } => " under your control"
        | pf => s!" under {printPlayerFilter { ctx with capitalize := false } pf}'s control"
      s!"{englishNumber n} or more {noun} entered the battlefield{under} {whenS}"
    | .permanentDied pred 1 =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      s!"{indefinite noun} {noun} died {whenS}"
    | .permanentDied pred n =>
      let noun := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
      s!"{englishNumber n} or more {noun} died {whenS}"
    | .permanentLeftBattlefield pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      s!"{indefinite noun} {noun} left the battlefield {whenS}"
    | .sacrificedPermanent (.all #[]) => s!"{whoS} sacrificed a permanent {whenS}"
    | .sacrificedPermanent pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      s!"{whoS} sacrificed {indefinite noun} {noun} {whenS}"
    | .permanentReturnedToHand pred intoMatchingHand =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      let toHand :=
        match who with
        | { relation := .you, pred := .any } => "your hand"
        | { relation := .anyPlayer, pred := .any } => "its owner's hand"
        | pf => s!"{printPlayerFilter { ctx with capitalize := false } pf}'s hand"
      if intoMatchingHand then
        s!"{indefinite noun} {noun} was put into {toHand} from the battlefield {whenS}"
      else
        s!"{indefinite noun} {noun} was returned to {toHand} from the battlefield {whenS}"
    | .attackedWith (.all #[]) 1 thisCombat =>
      let w := if thisCombat then "this combat" else whenS
      s!"{whoS} attacked {w}"
    | .attackedWith (.sameAs .this) 1 thisCombat =>
      let w := if thisCombat then "this combat" else whenS
      s!"{ctx.selfRef} attacked {w}"
    | .attackedWith pred 1 thisCombat =>
      let w := if thisCombat then "this combat" else whenS
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      if who == PlayerFilter.any then s!"{indefinite noun} {noun} attacked {w}"
      else s!"{whoS} attacked with {indefinite noun} {noun} {w}"
    | .attackedWith pred n thisCombat =>
      let w := if thisCombat then "this combat" else whenS
      let noun := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
      if who == PlayerFilter.any then s!"{englishNumber n} or more {noun} attacked {w}"
      else s!"{whoS} attacked with {englishNumber n} or more {noun} {w}"
    | .castSpell pred notFromZ? warpedOnly fromZ? =>
      if warpedOnly && pred == .anyObject && notFromZ?.isNone && fromZ?.isNone then
        if who == PlayerFilter.any then s!"a spell was warped {whenS}"
        else s!"{whoS} warped a spell {whenS}"
      else
        let noun := (printObjectPredParts { ctx with plural := false, capitalize := false } pred .stack).replace " on the stack" ""
        let fromS :=
          match fromZ?, notFromZ? with
          | some .hand, _ => if who == PlayerFilter.you then " from your hand" else " from their hand"
          | some .graveyard, _ => if who == PlayerFilter.you then " from your graveyard" else " from a graveyard"
          | some .exile, _ => " from exile"
          | some z, _ => s!" from {renderZonePhrase z}"
          | none, some .hand => if who == PlayerFilter.you then " from anywhere other than your hand" else " from anywhere other than their hand"
          | none, some z => s!" from anywhere other than {renderZonePhrase z}"
          | none, none => ""
        let warpS := if warpedOnly then " for its warp cost" else ""
        s!"{whoS} cast {indefinite noun} {noun}{fromS}{warpS} {whenS}"
    | .castOrCopySpell pred =>
      let noun := (printObjectPredParts { ctx with plural := false, capitalize := false } pred .stack).replace " on the stack" ""
      s!"{whoS} cast or copied {indefinite noun} {noun} {whenS}"
    | .playedLand pred notFromZ? =>
      let noun :=
        if pred == .hasType .land || pred == .anyObject then "a land"
        else
          let n := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
          s!"{indefinite n} {n}"
      let fromS :=
        match notFromZ? with
        | some .hand => if who == PlayerFilter.you then " from anywhere other than your hand" else " from anywhere other than their hand"
        | some z => s!" from anywhere other than {renderZonePhrase z}"
        | none => ""
      s!"{whoS} played {noun}{fromS} {whenS}"
    | .playedCardFromZone z =>
      s!"{whoS} played a card from {renderZonePhrase z} {whenS}"
    | .drewCard 1 => s!"{whoS} drew a card {whenS}"
    | .drewCard n => s!"{whoS} drew {englishNumber n} or more cards {whenS}"
    | .discardedCard (.all #[]) => s!"{whoS} discarded a card {whenS}"
    | .discardedCard pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .yourHand
      s!"{whoS} discarded {indefinite noun} {noun} {whenS}"
    | .milledCard 1 => s!"{whoS} milled a card {whenS}"
    | .milledCard n => s!"{whoS} milled {englishNumber n} or more cards {whenS}"
    | .gainedLife 1 => s!"{whoS} gained life {whenS}"
    | .gainedLife n => s!"{whoS} gained {n} or more life {whenS}"
    | .lostLife 1 => s!"{whoS} lost life {whenS}"
    | .lostLife n => s!"{whoS} lost {n} or more life {whenS}"
    | .dealtDamage co nco minA sp? _ =>
      let dmgW := if co then "combat damage" else if nco then "noncombat damage" else "damage"
      let amtS := if minA > 1 then s!"{minA} or more " else ""
      let byS := match sp? with
        | some p =>
          let pS := printObjectPredParts { ctx with plural := false, capitalize := false } p .battlefield
          s!" by {indefinite pS} {pS}"
        | none => ""
      let wasWere := if who == .you then "were" else "was"
      s!"{whoS} {wasWere} dealt {amtS}{dmgW}{byS} {whenS}"
    | .activatedLoyalty => s!"{whoS} activated a loyalty ability {whenS}"
    | .activatedExhaust => s!"{whoS} activated an exhaust ability {whenS}"
    | .beheld sub => s!"{whoS} beheld {indefinite sub.englishName} {sub.englishName} {whenS}"
    | .proliferated => s!"{whoS} proliferated {whenS}"
    | .facedDilemma 1 => s!"{whoS} faced a dilemma {whenS}"
    | .facedDilemma n => s!"{whoS} faced {englishNumber n} or more dilemmas {whenS}"
    | .descended 0 | .descended 1 => s!"{whoS} descended {whenS}"
    | .descended n => s!"{whoS} descended {englishNumber n} or more times {whenS}"
    | .exerted pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      s!"{noun} was exerted {whenS}"
    | .cardExiled pred =>
      if pred == .isKind .card || pred == .all #[] then
        s!"one or more cards were put into exile {whenS}"
      else
        let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .exile
        s!"{indefinite noun} {noun} was put into exile {whenS}"
    | .cardLeftGraveyard pred minCnt =>
      let gyS :=
        match who with
        | { relation := .you, pred := .any } => "your graveyard"
        | { relation := .anyPlayer, pred := .any } => "a graveyard"
        | pf => s!"{printPlayerFilter { ctx with capitalize := false } pf}'s graveyard"
      if minCnt > 1 then
        let noun :=
          if pred == .isKind .card || pred == .all #[] then "cards"
          else printObjectPredParts { ctx with plural := true, capitalize := false } pred .yourGraveyard
        s!"{englishNumber minCnt} or more {noun} left {gyS} {whenS}"
      else if pred == .isKind .card || pred == .all #[] then
        s!"a card left {gyS} {whenS}"
      else
        let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .yourGraveyard
        s!"{indefinite noun} {noun} left {gyS} {whenS}"
    | .putCounter pred none =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      let whoS :=
        match who with
        | { relation := .you, pred := .any } => "you"
        | pf => printPlayerFilter { ctx with capitalize := false } pf
      s!"{whoS} put a counter on {indefinite noun} {noun} {whenS}"
    | .putCounter pred (some k) =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      let ctrS := k.countersPhrase 1
      if who == PlayerFilter.any then
        s!"{ctrS} was put on {indefinite noun} {noun} {whenS}"
      else
        let whoS :=
          match who with
          | { relation := .you, pred := .any } => "you"
          | pf => printPlayerFilter { ctx with capitalize := false } pf
        s!"{whoS} put {ctrS} on {indefinite noun} {noun} {whenS}"
    | .bent kind =>
      let past := match kind with
        | .waterbend => "waterbent"
        | .earthbend => "earthbent"
        | .firebend => "firebent"
        | .airbend => "airbent"
      s!"{whoS} {past} {whenS}"
    | .turnedFaceUp pred =>
      let objS :=
        if pred == .anyObject || pred == .all #[] then "a permanent"
        else
          let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
          s!"{indefinite noun} {noun}"
      if who == .any then s!"{objS} was turned face up {whenS}"
      else s!"{whoS} turned {objS} face up {whenS}"
    | .committedCrime => s!"{whoS} committed a crime {whenS}"
    | .searchedLibrary =>
      if who == .you then s!"you searched your library {whenS}"
      else s!"{whoS} searched their library {whenS}"
    | .permanentDealtDamage pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      s!"{indefinite noun} {noun} was dealt damage {whenS}"
    | .permanentEnteredOrLeft pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      s!"{indefinite noun} {noun} entered or left the battlefield {whenS}"

private partial def printCondition (ctx : PrintCtx) : Condition → String
  | .exists (.filter .triggerSubject (.any #[.combatRole .attackingAlone, .combatRole .blockingAlone])) =>
    "it was attacking or blocking alone"
  | .turnHistory (.eventOccurredThisTurn .any (.permanentDied (.all #[.otherThan (.target _), .hasType .creature]))) =>
    "another creature died this turn"
  | .cmp .ge (.playerMetric .speed .you) (.const 4) => "you have max speed"
  | .cmp .ge (.playerMetric .one (.matching .opponent .isMonarch)) (.const 1) => "an opponent is the monarch"
  | .cmp .ge (.playerMetric .one (.matching .opponent (.metric .lifeLostThisTurn .ge (.const n)))) (.const 1) =>
    s!"an opponent lost {n.toNat} or more life this turn"
  | .cmp .ge (.playerMetric .one (.matching .opponent (.metric .life .le (.const 0)))) (.const 1) =>
    "an opponent has 0 or less life"
  | .cmp .ge (.aggregate .count .one (.linkedExile .this)) (.const n) =>
    s!"there are {n.toNat} or more cards exiled with {ctx.selfRef}"
  | .cmp .ge (.playerMetric .one (.matching .anyPlayer (.all #[.not (.matchesExpr .you), .isOpponentOf .activePlayer, .not .beingAttacked]))) (.const 1) =>
    "that player has another opponent who isn't being attacked"
  | .cmp .ge (.playerMetric .one (.matching .anyPlayer (.all #[.beingAttacked, .metric .poisonCounters .ge (.const 1)]))) (.const 1) =>
    "one or more players being attacked are poisoned"
  | .cmp .ge (.playerMetric .life .you) (.binary .add (.playerMetric .startingLife .you) (.const n)) =>
    s!"you have at least {n.toNat} life more than your starting life total"
  | .cmp .ge (.playerMetric .startingDeckSize .you) (.const n) =>
    s!"you had {n.toNat} or more cards in your starting deck"
  | .cmp .eq (.playerMetric .handSize (.triggerPlayer .actor)) (.const 0) =>
    "that player has no cards in hand"
  | .cmp .le (.counterCount (some k) .this) (.const n) =>
    s!"{ctx.selfRef} has {englishNumber n.toNat} or fewer {k.oracleName} counters on it"
  | .cmp .ge (.counterCount none .this) (.const n) =>
    s!"there are {englishNumber n.toNat} or more counters on it"
  | .cmp .lt (.manaSpent (.target i) false false none false none) (.objectStat .manaValue (.target j)) =>
    if i == j then "the amount of mana spent to cast that spell was less than its mana value"
    else s!"{printValueExpr { ctx with capitalize := false } (.manaSpent (.target i) false false none false none)} is {renderCmpBound .lt (printValueExpr { ctx with capitalize := false } (.objectStat .manaValue (.target j)))}"
  | .cmp .lt (.manaSpent .triggerSubject false false none false none) (.objectStat .manaValue .triggerSubject) =>
    "the amount of mana spent to cast it was less than its mana value"
  | .cmp op a b =>
    s!"{printValueExpr { ctx with capitalize := false } a} is {renderCmpBound op (printValueExpr { ctx with capitalize := false } b)}"
  | .exists (.inZones zs pred) =>
    if zs == .yourGraveyard && pred == .sameAs .this then
      "this card is in your graveyard"
    else if zs == .exile && pred == .sameAs .this then
      "this card is exiled"
    else if zs == .exile && pred == .all #[.isKind .card, .ownedBy .you, .hasAdventure] then
      "you own a card in exile that has an Adventure"
    else if zs == { zones := #[.battlefield, .command], owner := .any } && pred == .sameAs .this then
      s!"{ctx.selfRef} is in the command zone or on the battlefield"
    else if zs == .anyGraveyard && (match pred with | .sameAs (.stepVar _) => true | _ => false) then
      "that creature dies this way"
    else if zs == .anyGraveyard && (match pred with | .all #[.sameAs (.stepVar _), .isKind .card, .hasType .creature] => true | _ => false) then
      "a creature card is put into a graveyard this way"
    else if zs == .yourHand && (match pred with | .all #[.sameAs (.stepVar _), _] => true | _ => false) then
      match pred with
      | .all #[.sameAs (.stepVar _), inner] =>
        let innerS := printObjectPredParts { ctx with plural := false, capitalize := false } (.all #[inner, .isKind .card]) .battlefield
        s!"you put {indefinite innerS} {innerS} into your hand this way"
      | _ => "you put a card into your hand this way"
    else if zs == .battlefield && pred == .all #[.isCommander, .controlledBy .you, .ownedBy .you] then
      "you control your commander"
    else if zs == .battlefield && pred == .all #[.controlledBy .you, .hasDesignation .ringBearer] then
      "you control a Ring-bearer"
    else if zs == .battlefield &&
        (match pred with
         | .all #[_, .any #[.combatRole (.blockingObject .attachedHost), .combatRole (.blockedByObject .attachedHost)]] => true
         | _ => false) then
      match pred with
      | .all #[p, _] =>
        let noun := printObjectPredParts { ctx with plural := false, capitalize := false } p .battlefield
        s!"equipped creature is blocking or blocked by {indefinite noun} {noun}"
      | _ => ""
    else if zs == .battlefield && pred == .all #[.not (.hasType .land), .couldBeTargetedByTriggerSpell true] then
      "another opponent controls one or more nonland permanents that spell could target"
    else
      let landOrCtrl? : Option String :=
        if zs == .battlefield then
          match pred with
          | .all #[.hasType .land, .any subs, .controlledBy { relation := .you, pred := .any }] =>
            let landSubs := subs.filterMap fun
              | .hasSubtype (.literal st) => if st.kind == .land then some st else none
              | _ => none
            if landSubs.size == subs.size && landSubs.size ≥ 2 then
              some s!"you control {orJoin (landSubs.toList.map fun st => s!"{indefinite st.englishName} {st.englishName}")}"
            else none
          | _ => none
        else none
      match landOrCtrl? with
      | some txt => txt
      | none =>
        let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred zs
        if noun.startsWith "your " then s!"there is {noun}"
        else s!"there is {indefinite noun} {noun}"
  | .exists (.filter .attachedHost (.hasType .creature)) =>
    s!"{ctx.selfRef} is attached to a creature"
  | .exists (.filter .attachedHost (.hasType .land)) =>
    s!"{ctx.selfRef} is attached to a land"
  | .exists (.filter .attachedHost (.all #[.hasType .creature, .controlledBy { relation := .you, pred := .any }])) =>
    s!"{ctx.selfRef} is attached to a creature you control"
  | .exists (.filter .attachedHost (.combatRole .attacking)) =>
    "equipped creature is attacking"
  | .exists (.filter .attachedHost (.not (.controlledBy .you))) =>
    "another player controls enchanted permanent"
  | .exists (.filter .attachedHost (.controlledBy .you)) =>
    "you control enchanted permanent"
  | .exists (.filter .triggerSubject (.attachedTo o false)) =>
    let oS := printObjectExpr { ctx with plural := false, capitalize := false } o
    let art :=
      if oS.startsWith "a " || oS.startsWith "an " || oS.startsWith "the " ||
          oS.startsWith "your " || oS.startsWith "target " then ""
      else s!"{indefinite oS} "
    s!"it's attached to {art}{oS}"
  | .exists (.filter .this (.history (.receivedCounterThisTurn none none))) =>
    s!"a counter was put on {ctx.selfRef} this turn"
  | .exists (.filter .triggerSubject (.history (.firstCounterPutThisTurn none))) =>
    "it's the first time counters have been put on that creature this turn"
  | .exists (.filter .triggerSubject (.history (.firstCounterPutThisTurn (some k)))) =>
    s!"it's the first time {k.oracleName} counters have been put on that permanent this turn"
  | .exists (.filter .this (.history .attackedBattleThisTurn)) =>
    s!"{ctx.selfRef} attacked a battle this turn"
  | .exists (.filter (.target _) (.combatRole .attackingBattle)) =>
    "it's attacking a battle"
  | .exists (.filter (.target _) (.protectedBy { relation := .opponent, pred := .any })) =>
    "an opponent protects it"
  | .exists (.filter .triggerSubject (.counterCount none .ge (.const 1))) =>
    "it had one or more counters on it"
  | .exists (.filter .triggerSubject (.counterCount (some k) .ge (.const 1))) =>
    s!"it had {k.countersPhrase 1} on it"
  | .exists (.filter .this .isModified) =>
    s!"{ctx.selfRef} is modified"
  | .exists (.filter .this .isPaired) =>
    s!"{ctx.selfRef} is paired with another creature"
  | .exists (.filter .this (.counterParity none .even)) =>
    s!"{ctx.selfRef} has an even number of counters on it"
  | .exists (.filter .this (.counterParity none .odd)) =>
    s!"{ctx.selfRef} has an odd number of counters on it"
  | .exists (.filter .this (.hasType t)) =>
    s!"{ctx.selfRef} is {indefinite t.oracleWord} {t.oracleWord}"
  | .exists (.filter .this (.all #[.controlledBy { relation := .you, pred := .any }, .hasDesignation .ringBearer])) =>
    s!"{ctx.selfRef} is your Ring-bearer"
  | .exists (.filter (.extremum .max .power (.inZones { zones := #[.battlefield], owner := .any } (.hasType .creature))) (.controlledBy { relation := .you, pred := .any })) =>
    "you control a creature with the greatest power among creatures on the battlefield"
  | .exists (.filter .this (.combatRole (.attackingPlayer (.matching .anyPlayer .mostLife)))) =>
    "it's attacking the player with the most life or tied for most life"
  | .exists (.filter .costPaidObjects .hasNonbasicLandType) =>
    "that land had a nonbasic land type"
  | .exists (.filter .costPaidObjects .isModified) =>
    "the sacrificed creature was modified"
  | .exists objs =>
    s!"there is {printObjectExpr { ctx with plural := false, capitalize := false } objs}"
  | .forAll .this (.statParity .power .even) => s!"{ctx.selfRef}'s power is even"
  | .forAll .this (.statParity .power .odd) => s!"{ctx.selfRef}'s power is odd"
  | .forAll (.inZones .battlefield (.all #[.hasType .creature, .otherThan .triggerSubject]))
      (.stat .power .lt (.objectStat .power .triggerSubject) false) =>
    "its power is greater than each other creature's power"
  | .forAll objs pred =>
    s!"every {printObjectExpr { ctx with plural := false, capitalize := false } objs} is {printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield}"
  | .allShare objs ch =>
    let chS :=
      match ch with
      | .color => "a color"
      | .cardType => "a card type"
      | .permanentType => "a permanent type"
      | .creatureType => "a creature type"
      | .landType => "a land type"
      | .subtype => "a subtype"
      | .name => "a name"
    s!"all {printObjectExpr { ctx with plural := true, capitalize := false } objs} share {chS}"
  | .sameColorSet objs =>
    s!"{printObjectExpr { ctx with plural := true, capitalize := false } objs} are the exact same colors"
  | .sameCardTypeSet objs =>
    s!"{printObjectExpr { ctx with plural := true, capitalize := false } objs} share all their card types"
  | .matchesUncrossedDigit obj =>
    s!"{printObjectExpr { ctx with plural := false, capitalize := false } obj}'s mana value matches an uncrossed digit on {ctx.selfRef}"
  | .playerPred .you (.hasDesignation .citysBlessing) => "you have the city's blessing"
  | .playerPred .you (.hasDesignation .enduringStory) => "you have an enduring story"
  | .playerPred .you .isMonarch => "you're the monarch"
  | .playerPred .you .isDefendingPlayer => "you're the defending player"
  | .playerPred .you .hasFullParty => "you have a full party"
  | .playerPred (.matching .opponent .hasFullParty) .any => "an opponent has a full party"
  | .playerPred (.matching .anyPlayer .hasFullParty) .any => "a player has a full party"
  | .playerPred (.matching .opponent (.controlsMoreThan .you pred)) .any =>
    let noun := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    s!"an opponent controls more {noun} than you"
  | .playerPred (.matching .opponent (.controls f minC)) .any =>
    match minC with
    | .const 1 =>
      let noun := printObjectFilter { ctx with plural := false, capitalize := false } f
      s!"an opponent controls {indefinite noun} {noun}"
    | _ =>
      let noun := printObjectFilter { ctx with plural := true, capitalize := false } f
      s!"an opponent controls {printValueExpr { ctx with capitalize := false } minC} or more {noun}"
  | .playerPred (.matching .opponent (.metric .spellsCastThisTurn .ge n)) .any =>
    s!"an opponent cast {printValueExpr { ctx with capitalize := false } n} or more spells this turn"
  | .playerPred (.matching .opponent (.metric .handSize .gt (.playerMetric .handSize .you))) .any =>
    "an opponent has more cards in hand than you"
  | .playerPred (.matching .opponent (.metric .poisonCounters .ge (.const n))) .any =>
    s!"an opponent has {englishNumber n.toNat} or more poison counters"
  | .playerPred (.matching .opponent (.metric .life op v)) .any =>
    s!"an opponent has {renderCmpBound op (printValueExpr { ctx with capitalize := false } v)} life"
  | .playerPred (.matching .anyPlayer (.metric .life op v)) .any =>
    s!"a player has {renderCmpBound op (printValueExpr { ctx with capitalize := false } v)} life"
  | .playerPred (.matching .anyPlayer .any) (.metric .life op v) =>
    s!"each player has {renderCmpBound op (printValueExpr { ctx with capitalize := false } v)} life"
  | .playerPred (.matching .anyPlayer (.metric .handSize op v)) .any =>
    s!"a player has {renderCmpBound op (printValueExpr { ctx with capitalize := false } v)} cards in hand"
  | .playerPred (.matching .opponent (.metric .graveyardSize op v)) .any =>
    s!"an opponent has {renderCmpBound op (printValueExpr { ctx with capitalize := false } v)} cards in their graveyard"
  | .playerPred (.matching .anyPlayer (.metric .graveyardSize op v)) .any =>
    s!"a graveyard has {renderCmpBound op (printValueExpr { ctx with capitalize := false } v)} cards in it"
  | .playerPred (.matching .anyPlayer (.not (.controls f (.const 1)))) .any =>
    let noun := printObjectFilter { ctx with plural := true, capitalize := false } f
    s!"a player controls no {noun}"
  | .playerPred (.matching .anyPlayer (.lifeLeHalfStarting false)) .any =>
    "a player's life total is less than or equal to half their starting life total"
  | .playerPred (.matching .anyPlayer (.lifeLeHalfStarting true)) .any =>
    "a player's life total is less than half their starting life total"
  | .playerPred (.matching .opponent (.lifeLeHalfStarting false)) .any =>
    "an opponent's life total is less than or equal to half their starting life total"
  | .playerPred (.matching .opponent (.lifeLeHalfStarting true)) .any =>
    "an opponent's life total is less than half their starting life total"
  | .playerPred (.matching .anyPlayer .strictlyMostLife) .any =>
    "a player has more life than each other player"
  | .playerPred who .highestSpeedStrict =>
    s!"{printPlayerExpr { ctx with capitalize := false } who}'s speed is greater than each other player's speed"
  | .playerPred who pred =>
    s!"{printPlayerExpr { ctx with capitalize := false } who} {printPlayerPred { ctx with capitalize := false } pred}"
  | .castPred cp => printCastPred cp
  | .turnHistory hp => printEventHistory ctx hp
  | .stepSucceeded _ => "you do"
  | .duringStep s => s!"it's the {s.englishName}"
  | .beforeStep s => s!"it's before the {s.englishName}"
  | .afterStep s => s!"it's after the {s.englishName}"
  | .duringPhase p => s!"it's the {p.englishName}"
  | .beforeFirstCombatAttackers => "it's before the declare attackers step of your first combat phase"
  | .isFirstCombatPhaseOfTurn => "it's the first combat phase of the turn"
  | .isFirstStepOfTurn step => s!"it's the first {step.englishName} of the turn"
  | .isYourTurn => "it's your turn"
  | .isNight => "it's night"
  | .isPrime v => s!"{printValueExpr { ctx with capitalize := false } v} is a prime number"
  | .sharesColorWithTriggerMana obj =>
    s!"{printObjectExpr { ctx with capitalize := false } obj} shares a color with the mana that land produced"
  | .all #[.exists .this, .forAll .this (.history .attackedThisTurn)] =>
    s!"{ctx.selfRef} attacked this turn"
  | .all #[.exists .triggerSubject, .forAll .triggerSubject (.history .enteredThisTurn)] =>
    "that creature entered this turn"
  | .all #[.exists .this, .forAll .this (.isKind .hasAnotherActivatedAbility)] =>
    s!"{ctx.selfRef} has another activated ability"
  | .all #[.exists (.target i), .forAll (.target j) (.history .attackedThisTurn)] =>
    if i == j then "it attacked this turn"
    else String.intercalate " and " ([Condition.exists (.target i), .forAll (.target j) (.history .attackedThisTurn)].map (printCondition { ctx with capitalize := false }))
  | .all #[.exists (.target i), .forAll (.target j) (.history .wasDealtDamageThisTurn)] =>
    if i == j then "that creature was dealt damage this turn"
    else String.intercalate " and " ([Condition.exists (.target i), .forAll (.target j) (.history .wasDealtDamageThisTurn)].map (printCondition { ctx with capitalize := false }))
  | .all #[.exists (.target i), .forAll (.target j) (.not (.history .wasDealtDamageThisTurn))] =>
    if i == j then "that creature wasn't dealt damage this turn"
    else String.intercalate " and " ([Condition.exists (.target i), .forAll (.target j) (.not (.history .wasDealtDamageThisTurn))].map (printCondition { ctx with capitalize := false }))
  | .all #[.exists .this, .forAll .this (.history .activatedThisTurn)] =>
    s!"{ctx.selfRef} was activated this turn"
  | .all #[.exists (.target i), .forAll (.target j) (.history .activatedThisTurn)] =>
    if i == j then "that permanent was activated this turn"
    else String.intercalate " and " ([Condition.exists (.target i), .forAll (.target j) (.history .activatedThisTurn)].map (printCondition { ctx with capitalize := false }))
  | .all #[.exists (.target i), .forAll (.target j) (.not (.history .activatedThisTurn))] =>
    if i == j then "that permanent wasn't activated this turn"
    else String.intercalate " and " ([Condition.exists (.target i), .forAll (.target j) (.not (.history .activatedThisTurn))].map (printCondition { ctx with capitalize := false }))
  | .all #[.exists .triggerSubject, .forAll .triggerSubject (.history .activatedThisTurn)] =>
    "it was activated this turn"
  | .all #[.exists .triggerSubject, .forAll .triggerSubject (.not (.history .activatedThisTurn))] =>
    "it wasn't activated this turn"
  | .all #[.exists .triggerSubject, .forAll .triggerSubject (.history (.wasDealtDamageByMatchingThisTurn sp))] =>
    match sp with
    | .all #[.any #[.hasSubtype (.literal s1), .hasSubtype (.literal s2), .isKind .spell], .controlledBy { relation := .you, pred := .any }] =>
      s!"{indefinite s1.englishName} {s1.englishName}, {s2.englishName}, or spell you controlled dealt damage to it this turn"
    | _ =>
      let pS0 := printObjectPredParts { ctx with plural := false, capitalize := false } sp .battlefield
      let pS := if pS0.endsWith " you control" then s!"{(pS0.dropEnd 12).copy} you controlled" else pS0
      s!"{indefinite pS} {pS} dealt damage to it this turn"
  | .all #[.exists .this, .forAll .this .wasCast] =>
    "you cast it"
  | .all #[.exists .this, .forAll .this (.history (.enteredFrom z yourZ))] =>
    let zS := if yourZ then s!"your {z.englishName}" else renderZonePhrase z
    s!"it entered from {zS}"
  | .all #[.exists .this, .forAll .this (.hasDesignation .solved)] =>
    s!"{ctx.selfRef} is solved"
  | .all #[.exists .this, .forAll .this (.hasDesignation .harnessed)] =>
    s!"{ctx.selfRef} is harnessed"
  | .any #[
      .all #[.exists (.filter .triggerSubject (.hasType .instant)),
             .not (.exists (.filter (.spellsCastThisTurn { relation := .you, pred := .any } true) (.hasType .instant)))],
      .all #[.exists (.filter .triggerSubject (.hasType .sorcery)),
             .not (.exists (.filter (.spellsCastThisTurn { relation := .you, pred := .any } true) (.hasType .sorcery)))],
      .all #[.exists (.filter .triggerSubject (.all #[.otherThan .this, .hasSubtype (.literal sub)])),
             .not (.exists (.filter (.spellsCastThisTurn { relation := .you, pred := .any } true) (.all #[.otherThan .this, .hasSubtype (.literal sub')])))]] =>
    if sub == sub' then
      s!"it's the first instant spell, the first sorcery spell, or the first {sub.englishName} spell other than {ctx.selfRef} you've cast this turn"
    else
      String.intercalate " or " ([
        Condition.all #[.exists (.filter .triggerSubject (.hasType .instant)),
          .not (.exists (.filter (.spellsCastThisTurn { relation := .you, pred := .any } true) (.hasType .instant)))],
        .all #[.exists (.filter .triggerSubject (.hasType .sorcery)),
          .not (.exists (.filter (.spellsCastThisTurn { relation := .you, pred := .any } true) (.hasType .sorcery)))],
        .all #[.exists (.filter .triggerSubject (.all #[.otherThan .this, .hasSubtype (.literal sub)])),
          .not (.exists (.filter (.spellsCastThisTurn { relation := .you, pred := .any } true) (.all #[.otherThan .this, .hasSubtype (.literal sub')])))]
      ].map (printCondition { ctx with capitalize := false }))
  | .all #[.exists .this, .forAll .this (.hasDesignation .monstrous)] =>
    s!"{ctx.selfRef} is monstrous"
  | .all #[.exists .this, .forAll .this (.hasDesignation .renowned)] =>
    s!"{ctx.selfRef} is renowned"
  | .all #[.exists .this, .forAll .this (.hasDesignation .saddled)] =>
    s!"{ctx.selfRef} is saddled"
  | .all #[.exists (.target i), .forAll (.target j) (.hasDesignation .renowned)] =>
    if i == j then "it's renowned"
    else String.intercalate " and " ([Condition.exists (.target i), .forAll (.target j) (.hasDesignation .renowned)].map (printCondition { ctx with capitalize := false }))
  | .all #[.exists .this, .forAll .this (.hasDesignation (.classLevel n))] =>
    s!"{ctx.selfRef} is level {n} or greater"
  | .all #[.isYourTurn, .any #[.duringPhase .precombatMain, .duringPhase .postcombatMain]] =>
    "it's your main phase"
  | .all #[.isYourTurn, .duringPhase .combat] =>
    "it's your combat phase"
  | .all #[.turnHistory (.eventOccurredThisTurn { relation := .you, pred := .any } (.bent .waterbend)),
           .turnHistory (.eventOccurredThisTurn { relation := .you, pred := .any } (.bent .earthbend)),
           .turnHistory (.eventOccurredThisTurn { relation := .you, pred := .any } (.bent .firebend)),
           .turnHistory (.eventOccurredThisTurn { relation := .you, pred := .any } (.bent .airbend))] =>
    "you've waterbent, earthbent, firebent, and airbent this turn"
  | .all #[.all #[.exists .this, .forAll .this (.all #[.combatRole .attacking, .ownedBy { relation := .you, pred := .any }, .controlledBy { relation := .you, pred := .any }])],
           .exists (.inZones { zones := #[.battlefield], owner := .any } (.all ps))] =>
    let restPs := ps.filter fun
      | .combatRole .attacking | .ownedBy { relation := .you, pred := .any } | .controlledBy { relation := .you, pred := .any } => false
      | _ => true
    let partnerS := printObjectPredParts { ctx with plural := false, capitalize := false } (ObjectPred.andAll restPs) .battlefield
    s!"{ctx.selfRef} and {indefinite partnerS} {partnerS} are attacking, and you both own and control them"
  | .all #[c1, .all #[.exists .this, .forAll .this (.all #[.ownedBy { relation := .you, pred := .any }, .controlledBy { relation := .you, pred := .any }])],
           .exists (.inZones { zones := #[.battlefield], owner := .any } (.all ps))] =>
    let restPs := ps.filter fun
      | .ownedBy { relation := .you, pred := .any } | .controlledBy { relation := .you, pred := .any } => false
      | _ => true
    let partnerS := printObjectPredParts { ctx with plural := false, capitalize := false } (ObjectPred.andAll restPs) .battlefield
    s!"{printCondition { ctx with capitalize := false } c1} and you both own and control {ctx.selfRef} and {indefinite partnerS} {partnerS}"
  | .all #[c1, .exists .this, .forAll .this (.all #[.ownedBy { relation := .you, pred := .any }, .controlledBy { relation := .you, pred := .any }]),
           .exists (.inZones { zones := #[.battlefield], owner := .any } (.all ps))] =>
    let restPs := ps.filter fun
      | .ownedBy { relation := .you, pred := .any } | .controlledBy { relation := .you, pred := .any } => false
      | _ => true
    let partnerS := printObjectPredParts { ctx with plural := false, capitalize := false } (ObjectPred.andAll restPs) .battlefield
    s!"{printCondition { ctx with capitalize := false } c1} and you both own and control {ctx.selfRef} and {indefinite partnerS} {partnerS}"
  | .all #[.all #[.exists .this, .forAll .this (.all #[.ownedBy { relation := .you, pred := .any }, .controlledBy { relation := .you, pred := .any }])],
           .exists (.inZones { zones := #[.battlefield], owner := .any } (.all ps))] =>
    let restPs := ps.filter fun
      | .ownedBy { relation := .you, pred := .any } | .controlledBy { relation := .you, pred := .any } => false
      | _ => true
    let partnerS := printObjectPredParts { ctx with plural := false, capitalize := false } (ObjectPred.andAll restPs) .battlefield
    s!"you both own and control {ctx.selfRef} and {indefinite partnerS} {partnerS}"
  | .all cs =>
    String.intercalate " and " (cs.toList.map (printCondition { ctx with capitalize := false }))
  | .any #[.all #[.exists .this, .forAll .this (.history (.enteredFrom z yourZ))],
           .castPred (.castFrom z2 .this yourZ2)] =>
    let zS1 := if yourZ then s!"your {z.englishName}" else renderZonePhrase z
    let zS2 := if yourZ2 then s!"your {z2.englishName}" else renderZonePhrase z2
    s!"it entered from {zS1} or was cast from {zS2}"
  | .any #[.all #[.exists .triggerSubject, .forAll .triggerSubject (.history (.enteredFrom z yourZ))],
           .castPred (.castFrom z2 .triggerSubject yourZ2)] =>
    let zS1 := if yourZ then s!"your {z.englishName}" else renderZonePhrase z
    let zS2 := if yourZ2 then s!"your {z2.englishName}" else renderZonePhrase z2
    s!"it entered from {zS1} or you cast it from {zS2}"
  | .any #[.exists (.filter .triggerSubject (.history (.enteredFrom z yourZ))),
           .castPred (.castFrom z2 .triggerSubject yourZ2)] =>
    let zS1 := if yourZ then s!"your {z.englishName}" else renderZonePhrase z
    let zS2 := if yourZ2 then s!"your {z2.englishName}" else renderZonePhrase z2
    if z == z2 && yourZ == yourZ2 then s!"they entered or were cast from {zS1}"
    else s!"they entered from {zS1} or were cast from {zS2}"
  | .any #[.exists (.filter .triggerSubject (.targets (.object (.inZones { zones := #[.battlefield], owner := .any } (.all #[]))))),
           .exists (.filter .triggerSubject (.targets (.player (.matching .anyPlayer .any))))] =>
    "it targets a permanent or player"
  | .any cs =>
    String.intercalate " or " (cs.toList.map (printCondition { ctx with capitalize := false }))
  | .not .isYourTurn => "it's not your turn"
  | .not (.playerPred (.triggerPlayer .caster) .isActivePlayer) => "it's not their turn"
  | .not (.all #[.isYourTurn, .any #[.duringPhase .precombatMain, .duringPhase .postcombatMain]]) =>
    "it isn't your main phase"
  | .not .isNight => "it's day"
  | .not (.all #[.exists .this, .forAll .this (.hasDesignation .solved)]) =>
    s!"{ctx.selfRef} isn't solved"
  | .not (.all #[.exists .this, .forAll .this (.hasDesignation .harnessed)]) =>
    s!"{ctx.selfRef} isn't harnessed"
  | .not (.all #[.exists .this, .forAll .this (.hasDesignation .monstrous)]) =>
    s!"{ctx.selfRef} isn't monstrous"
  | .not (.all #[.exists .this, .forAll .this (.hasDesignation .renowned)]) =>
    s!"{ctx.selfRef} isn't renowned"
  | .not (.all #[.exists .this, .forAll .this (.hasDesignation .saddled)]) =>
    s!"{ctx.selfRef} isn't saddled"
  | .not (.all #[.exists .this, .forAll .this (.history .activatedThisTurn)]) =>
    s!"{ctx.selfRef} wasn't activated this turn"
  | .not (.all #[.exists (.target i), .forAll (.target j) (.hasDesignation .renowned)]) =>
    if i == j then "it isn't renowned"
    else s!"not ({printCondition { ctx with capitalize := false } (.all #[.exists (.target i), .forAll (.target j) (.hasDesignation .renowned)])})"
  | .not (.cmp .ge (.playerMetric .speed .you) (.const 4)) =>
    "you don't have max speed"
  | .not (.playerPred .you .hasFullParty) =>
    "you don't have a full party"
  | .not (.playerPred (.matching .anyPlayer .hasFullParty) .any) =>
    "no player has a full party"
  | .not (.playerPred (.matching .opponent .hasFullParty) .any) =>
    "no opponent has a full party"
  | .not (.playerPred (.matching .anyPlayer .isMonarch) .any) =>
    "there is no monarch"
  | .not (.turnHistory .thisAbilityAddedManaThisTurn) =>
    "you haven't added mana with this ability this turn"
  | .not (.turnHistory (.eventOccurredThisTurn { relation := .you, pred := .any } .activatedExhaust)) =>
    "you haven't activated an exhaust ability this turn"
  | .not (.turnHistory (.eventOccurredThisTurn { relation := .you, pred := .any } (.descended 1))) =>
    "you haven't descended this turn"
  | .not (.turnHistory (.eventOccurredThisTurn { relation := .anyPlayer, pred := .any } (.descended 1))) =>
    "no player descended this turn"
  | .not (.turnHistory (.eventOccurredThisTurn { relation := .opponent, pred := .any } (.descended 1))) =>
    "no opponent descended this turn"
  | .not (.turnHistory (.eventOccurredThisTurn { relation := .you, pred := .any } (.castSpell (.all #[]) none false (some .hand)))) =>
    "you haven't cast a spell from your hand this turn"
  | .not (.exists (.filter .costPaidObjects .hasNonbasicLandType)) =>
    "that land didn't have a nonbasic land type"
  | .not (.exists (.filter .triggerSubject .wasCast)) =>
    "it wasn't cast"
  | .not (.exists (.filter .triggerSubject (.history .enteredByThisAbility))) =>
    "it wasn't put onto the battlefield with this ability"
  | .not (.exists (.inZones .battlefield (.all #[.hasType .creature, .otherThan .triggerSubject, .stat .power .ge (.objectStat .power .triggerSubject) false]))) =>
    "its power is greater than each other creature's power"
  | .not (.exists (.inZones { zones := #[.battlefield], owner := .any } (.sameAs .this))) =>
    s!"{ctx.selfRef} isn't on the battlefield"
  | .not (.exists (.filter .attachedHost (.not (.controlledBy .you)))) =>
    "another player doesn't control enchanted permanent"
  | .not (.castPred (.manaSpentMatches (.manaTypes ts) _)) =>
    s!"{manaSymbolsText ts} wasn't spent to cast it"
  | .not c => s!"not ({printCondition { ctx with capitalize := false } c})"

instance : ToOracle Condition where
  toOracle ctx c := applyCap ctx (printCondition ctx c)

instance : ToOracle DurationExpr where
  toOracle ctx d :=
    let s :=
      match d with
      | .untilEndOfTurn => "until end of turn"
      | .untilEndOfCombat => "until end of combat"
      | .untilEndOfStepOrPhase sp => s!"until end of the {sp.englishName}"
      | .untilStepOrPhase sp => s!"until the {sp.englishName}"
      | .untilYourNextStep st => s!"until your next {st.englishName}"
      | .untilControllersNextUntap => "during its controller's next untap step"
      | .untilNextTurnOf .you => "until your next turn"
      | .untilNextTurnOf who =>
        s!"until {printPlayerExpr { ctx with capitalize := false } who}'s next turn"
      | .duringNextTurnOf .you => "during your next turn"
      | .duringNextTurnOf who =>
        s!"during {printPlayerExpr { ctx with capitalize := false } who}'s next turn"
      | .untilEndOfNextTurnOf .you => "until the end of your next turn"
      | .untilEndOfNextTurnOf who =>
        s!"until the end of {printPlayerExpr { ctx with capitalize := false } who}'s next turn"
      | .untilEndOfStepOnNextTurnOf .you .endOfCombat =>
        "until end of combat on your next turn"
      | .untilEndOfStepOnNextTurnOf who .endOfCombat =>
        s!"until end of combat on {printPlayerExpr { ctx with capitalize := false } who}'s next turn"
      | .untilEndOfStepOnNextTurnOf .you st =>
        s!"until the end of {st.englishName} on your next turn"
      | .untilEndOfStepOnNextTurnOf who st =>
        s!"until the end of {st.englishName} on {printPlayerExpr { ctx with capitalize := false } who}'s next turn"
      | .untilNextStepOf .you st => s!"until your next {st.englishName}"
      | .untilNextStepOf who st =>
        s!"until {printPlayerExpr { ctx with capitalize := false } who}'s next {st.englishName}"
      | .whileControlledBy obj .you =>
        s!"for as long as you control {printObjectExpr { ctx with capitalize := false } obj}"
      | .whileControlledBy obj who =>
        s!"for as long as {printPlayerExpr { ctx with capitalize := false } who} controls {printObjectExpr { ctx with capitalize := false } obj}"
      | .untilLeavesBattlefield obj =>
        s!"until {printObjectExpr { ctx with capitalize := false } obj} leaves the battlefield"
      | .whileHasCounter obj k =>
        s!"for as long as {printObjectExpr { ctx with capitalize := false } obj} has {k.countersPhrase 1} on it"
      | .whilePlayerHasCounter who k =>
        s!"for as long as {printPlayerExpr { ctx with capitalize := false } who} has {k.countersPhrase 1}"
      | .whileInZone obj .battlefield =>
        s!"for as long as {printObjectExpr { ctx with capitalize := false } obj} remains on the battlefield"
      | .whileInZone obj .exile =>
        s!"for as long as {printObjectExpr { ctx with capitalize := false } obj} remains exiled"
      | .whileInZone obj z =>
        s!"for as long as {printObjectExpr { ctx with capitalize := false } obj} remains in {renderZonePhrase z}"
      | .whileTapped obj =>
        s!"for as long as {printObjectExpr { ctx with capitalize := false } obj} remains tapped"
      | .whileFaceUp obj =>
        s!"for as long as {printObjectExpr { ctx with capitalize := false } obj} remains face up"
      | .untilAnotherExiledWith obj =>
        s!"until you exile another card with {printObjectExpr { ctx with capitalize := false } obj}"
      | .whilePlayerIsMonarch .you => "for as long as you're the monarch"
      | .whilePlayerIsMonarch who =>
        s!"for as long as {printPlayerExpr { ctx with capitalize := false } who} is the monarch"
      | .whileAttached att host =>
        let attS := if att == .this then ctx.selfRef else printObjectExpr { ctx with capitalize := false } att
        let hostS := if host == .target 0 || host == .triggerSubject then "it" else printObjectExpr { ctx with capitalize := false } host
        s!"for as long as {attS} remains attached to {hostS}"
      | .untilControllerPaysToEnd cost =>
        s!"until you pay {cost} to end this effect"
      | .duringNextCombat => "during that combat"
      | .untilPlaneswalkAwayFromPlane => "until a player planeswalks away from a plane"
      | .indefinite => "for the rest of the game"
      | .perpetual => "perpetually"
    applyCap ctx s

end Mtg.Engine
