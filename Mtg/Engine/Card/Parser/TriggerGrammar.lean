import Std.Data.HashMap
import Mtg.Engine.Card.ExprTraverse
import Mtg.Engine.Card.TriggerPattern
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprCondition
import Mtg.Engine.Card.Parser.TriggerGrammarPlayer

/-!
# Stage-4 Compositional Trigger Clause Grammar (`TriggerGrammar`, CR 603)

Compositional lowering of CR 603.1 / 603.2 / 603.4 trigger headers
(`"When/Whenever/At <event> [while <cond>], [if <intervening-if>,] <effect> [limit]"`)
into `ParsedTriggerHeader`s.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine

/-- Structured header of a triggered ability parsed by `parseTriggerClause` (CR 603.1 / 603.4). -/
structure ParsedTriggerHeader where
  word : TriggerWord
  pattern : TriggerPattern
  grouping : BatchGrouping := .perOccurrence
  interveningIf? : Option Condition := none
  activeZones : Array ZoneKind := #[.battlefield]
  limit : TriggerLimit := .unlimited
  effectText : String
deriving Inhabited, BEq

private def stepClauseMap : Std.HashMap String TriggerPattern :=
  Std.HashMap.ofList [
    ("your upkeep", .stepYourUpkeep),
    ("your next upkeep", .stepYourUpkeep),
    ("each upkeep", .stepEachUpkeep),
    ("each player's upkeep", .stepEachUpkeep),
    ("the next upkeep", .stepEachUpkeep),
    ("the first upkeep of the game", .stepBegins .upkeep (.player .any) false true),
    ("each opponent's upkeep", .stepBegins .upkeep (.player .opponent)),
    ("an opponent's upkeep", .stepBegins .upkeep (.player .opponent)),
    ("the chosen player's upkeep", .stepBegins .upkeep (.player { relation := .anyPlayer, pred := .isChosenPlayer })),
    ("the upkeep of enchanted creature's controller", .stepEnchantedControllerUpkeep),
    ("enchanted player's first upkeep each turn", .stepBegins .upkeep .enchantedPlayer true),
    ("enchanted player's upkeep", .stepBegins .upkeep .enchantedPlayer),
    ("your draw step", .stepBegins .draw (.player .you)),
    ("each opponent's draw step", .stepEachOpponentDrawStep),
    ("each player's draw step", .stepBegins .draw (.player .any)),
    ("each draw step", .stepBegins .draw (.player .any)),
    ("your first main phase", .stepYourFirstMain),
    ("your precombat main phase", .stepYourFirstMain),
    ("each player's first main phase", .stepBegins .precombatMain (.player .any)),
    ("each first main phase", .stepBegins .precombatMain (.player .any)),
    ("your second main phase", .stepBegins .postcombatMain (.player .you)),
    ("your postcombat main phase", .stepBegins .postcombatMain (.player .you)),
    ("each of your postcombat main phases", .stepBegins .postcombatMain (.player .you)),
    ("each of enchanted player's postcombat main phases", .stepBegins .postcombatMain .enchantedPlayer),
    ("enchanted player's postcombat main phase", .stepBegins .postcombatMain .enchantedPlayer),
    ("enchanted player's second main phase", .stepBegins .postcombatMain .enchantedPlayer),
    ("each of your main phases", .or (.stepBegins .precombatMain (.player .you)) (.stepBegins .postcombatMain (.player .you))),
    ("each second main phase", .stepBegins .postcombatMain (.player .any)),
    ("combat on your turn", .stepYourBeginCombat),
    ("combat on enchanted opponent's turn", .stepBegins .beginningOfCombat .enchantedPlayer),
    ("combat on enchanted player's turn", .stepBegins .beginningOfCombat .enchantedPlayer),
    ("enchanted player's beginning of combat step", .stepBegins .beginningOfCombat .enchantedPlayer),
    ("your combat phase", .stepYourBeginCombat),
    ("combat on each opponent's turn", .stepOpponentBeginCombat),
    ("each combat", .stepEachBeginCombat),
    ("combat on each player's turn", .stepEachBeginCombat),
    ("the next combat this turn", .stepEachBeginCombat),
    ("the next combat", .stepEachBeginCombat),
    ("your end step", .stepYourEndStep),
    ("your next end step", .stepYourEndStep),
    ("each end step", .stepEachEndStep),
    ("each player's end step", .stepEachEndStep),
    ("the end step", .stepEachEndStep),
    ("the next end step", .stepEachEndStep),
    ("each opponent's end step", .stepBegins .end (.player .opponent)),
    ("the monarch's end step", .stepBegins .end (.player { relation := .anyPlayer, pred := .isMonarch })),
    ("enchanted player's end step", .stepBegins .end .enchantedPlayer),
    ("enchanted opponent's end step", .stepBegins .end .enchantedPlayer),
    ("your end of combat step", .stepBegins .endOfCombat (.player .you)),
    ("the end of combat step on your turn", .stepBegins .endOfCombat (.player .you)),
    ("each end of combat step", .stepBegins .endOfCombat (.player .any)),
    ("the end of combat step", .stepBegins .endOfCombat (.player .any))
  ]

private def parseStepClause? (clause : String) : Option TriggerPattern :=
  let low := lower (cleanClause clause)
  if low == "the end of combat on your turn" || low == "end of combat on your turn" then
    some (.stepBegins .endOfCombat (.player .you))
  else if low == "the end of combat" || low == "end of combat" then
    some (.stepBegins .endOfCombat (.player .any))
  else
    match dropPrefixCI? low "the beginning of " with
    | some rest => stepClauseMap.get? rest
    | none => none

@[noinline] private def parseOrdinalCounterPutTrigger? (sl : LowerSlice) (cardName : String) :
    Option AtomicTriggerResult := do
  let restThe ← sl.dropPrefixLow? "the "
  let (ordCtr, onSubj) ← splitFirstCI? restThe " counter is put on "
  let ws := splitWords ordCtr
  if hws : ws.size >= 2 then
    let ord ← parseOrdinalWord? ws[0]
    let kWords := (ws.extract 1 ws.size).toList.map lower
    let (k, consumed) ← CounterKind.ofPrefix kWords
    guard (consumed == kWords.length)
    let (pred, _) ← parseTriggerSubjectPred? onSubj cardName
    return (.putCounters none (some k) pred, .counterThreshold k #[ord], .unlimited, #[.battlefield])
  else none

@[noinline] private def parseCombatAndTargetTrigger?
    (sl : LowerSlice) (cardName : String) : Option AtomicTriggerResult := Id.run do
  -- `"<subj> blocks <blockedObj>"` or `"<subj> blocks a creature"` (Brimaz)
  if let some (blkStr, tgtStr) := (sl.splitFirstLow? " blocks " false).orElse
      (fun _ => sl.splitFirstLow? " block " false) then
    if !(lower tgtStr).startsWith "or " then
      if let some (pred, isBatch) := parseTriggerSubjectPred? blkStr cardName then
        let tgtLow := lower (cleanClause tgtStr)
        let isSpecificBlocked := isSelfObjectPhrase tgtLow || tgtLow == "equipped creature" || tgtLow == "enchanted creature" || tgtLow == "enchanted permanent"
        if isSpecificBlocked then
          if let some blockedObj := parseObjectExpr? tgtStr then
            let fullPred := ObjectPred.andAll #[pred, .combatRole (.blockingObject blockedObj)]
            return some (.blocks fullPred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
        if let some np := parseNounPhrase tgtStr then
          return some (.blocksCreature pred np.filter.pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
        if let some blockedObj := parseObjectExpr? tgtStr then
          let fullPred := ObjectPred.andAll #[pred, .combatRole (.blockingObject blockedObj)]
          return some (.blocks fullPred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- Training attack trigger (`<subj> and at least one other creature with power greater than ... power attack`, CR 702.149a)
  if let some (lhsSubj, restAtLeast) := sl.splitFirstLow? " and at least " false then
    if let some gtTail := dropPrefixCI? restAtLeast "one other creature with power greater than " then
      if let some ownerStr := (dropSuffixCI? gtTail "'s power attack").orElse
          (fun _ => dropSuffixCI? gtTail " power attack") then
        let ownerLow := ownerStr.trimAscii.copy.map Char.toLower
        let lhsLow := lhsSubj.trimAscii.copy.map Char.toLower
        let ownerMatches :=
          ownerLow == "its" || ownerLow == "that creature" || ownerLow == lhsLow ||
            (isSelfObjectPhrase lhsSubj &&
              (isSelfObjectPhrase ownerStr || (!cardName.isEmpty && ownerLow == cardName.map Char.toLower)))
        if ownerMatches then
          if let some (pred, isBatch) := parseTriggerSubjectPred? lhsSubj cardName then
            return some (.attacksWithGreaterPower pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- Battalion (`<self> and at least N other creatures attack`) and filtered partner (`<self|equipped creature> and at least one other <pred> attack`, e.g. Valor's Reach Tag Team, Glimmer Lens)
  if let some (lhsSelf, restAtLeast) := sl.splitFirstLow? " and at least " false then
    if isSelfObjectPhrase lhsSelf then
      if let some nStr := (dropSuffixCI? restAtLeast " other creatures attack").orElse
          (fun _ => dropSuffixCI? restAtLeast " other creature attack") then
        if let some n := parseNatWord? nStr then
          return some (.attacks (.all #[.hasType .creature, .controlledBy .you]) .any false (n + 1) none true none,
            .oncePerBatch, .unlimited, #[.battlefield])
      if let some afterOneOther := (dropPrefixCI? restAtLeast "one other ").orElse
          (fun _ => dropPrefixCI? restAtLeast "one ") then
        if let some predStr := dropSuffixCI? afterOneOther " attack" then
          if let some np := parseNounPhrase predStr then
            return some (.attacks (.sameAs .this) .any false 1 none false none false (some np.filter.pred),
              .perOccurrence, .unlimited, #[.battlefield])
    else if let some afterOneOther := dropPrefixCI? restAtLeast "one other " then
      if let some predStr := dropSuffixCI? afterOneOther " attack" then
        if let some (attPred, _) := parseTriggerSubjectPred? lhsSelf cardName then
          if let some np := parseNounPhrase predStr then
            return some (.attacks attPred .any false 1 none false none false (some np.filter.pred),
              .perOccurrence, .unlimited, #[.battlefield])

  -- Unblocked attackers (`<subj> attack[s] [<tgt>] and aren't/isn't blocked`)
  for (unbSfx, mkUnb) in [
      (" attack you and aren't blocked", fun p => TriggerPattern.attackersUnblocked p (.player .you)),
      (" attacks you and isn't blocked", fun p => TriggerPattern.attackersUnblocked p (.player .you)),
      (" attack a player and aren't blocked", fun p => TriggerPattern.attackersUnblocked p (.player .any)),
      (" attacks a player and isn't blocked", fun p => TriggerPattern.attackersUnblocked p (.player .any)),
      (" attack an opponent and aren't blocked", fun p => TriggerPattern.attackersUnblocked p (.player .opponent)),
      (" attacks an opponent and isn't blocked", fun p => TriggerPattern.attackersUnblocked p (.player .opponent)),
      (" attack and aren't blocked", fun p => TriggerPattern.attackersUnblocked p .any),
      (" attacks and isn't blocked", fun p => TriggerPattern.attackersUnblocked p .any)
    ] do
    if let some subjStr := sl.dropSuffixLow? unbSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (mkUnb pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- Connive triggers (`<subj> connives`)
  for connSfx in #[" connives", " connive"] do
    if let some subjStr := sl.dropSuffixLow? connSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.connives pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- Evolve triggers (`<subj> evolves`, CR 702.100b)
  for evSfx in #[" evolves", " evolve"] do
    if let some subjStr := sl.dropSuffixLow? evSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.evolves pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- Training triggers (`<subj> trains`, CR 702.149c)
  for trSfx in #[" trains", " train"] do
    if let some subjStr := sl.dropSuffixLow? trSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.trains pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  -- Mentor triggers (`<subj> mentors a creature`, `Aegis of the Legion`)
  for mSfx in #[" mentors a creature", " mentor a creature"] do
    if let some subjStr := sl.dropSuffixLow? mSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.mentors pred (.hasType .creature), if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  -- Mutate triggers (`<subj> mutates`, CR 702.140d)
  for muSfx in #[" mutates", " mutate"] do
    if let some subjStr := sl.dropSuffixLow? muSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.mutates pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- Monstrosity triggers (`<subj> becomes monstrous`, CR 701.37a–b)
  for monSfx in #[" becomes monstrous", " become monstrous"] do
    if let some subjStr := sl.dropSuffixLow? monSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.becomesDesignation pred .monstrous, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- Renown triggers (`<subj> becomes renowned`, CR 702.112a–b)
  for renSfx in #[" becomes renowned", " become renowned"] do
    if let some subjStr := sl.dropSuffixLow? renSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.becomesDesignation pred .renowned, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- Saddle designation triggers (`<subj> becomes saddled [for the first time each turn]`, CR 702.171)
  for (sadSfx, ft) in #[
      (" becomes saddled for the first time each turn", true),
      (" become saddled for the first time each turn", true),
      (" becomes saddled", false),
      (" become saddled", false)
    ] do
    if let some subjStr := sl.dropSuffixLow? sadSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.becomesDesignation pred .saddled ft, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- Saddle / Crew triggers (`<subj> saddles a Mount or crews a Vehicle[ during your main phase]`)
  for (scSfx, mainOnly) in #[
      (" saddles a mount or crews a vehicle during your main phase", true),
      (" saddle a mount or crew a vehicle during your main phase", true),
      (" saddles a mount or crews a vehicle", false),
      (" saddle a mount or crew a vehicle", false)
    ] do
    if let some subjStr := sl.dropSuffixLow? scSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.saddlesOrCrews pred (duringYourMainPhase := mainOnly), if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- Combat declarations (optional trailing `"for the first time each turn"`)
  let (combatSl, isFirstTimeAtk, atkFirstTimeLim) : LowerSlice × Bool × TriggerLimit :=
    match sl.dropSuffixLow? " for the first time each turn" with
    | some pre => (LowerSlice.of pre, true, .onceEachTurn)
    | none => (sl, false, .unlimited)
  let mkSaddledAttacker (p : ObjectPred) : ObjectPred :=
    if p == .sameAs .this then ObjectPred.andAll #[p, .hasDesignation .saddled]
    else ObjectPred.andAll #[.hasDesignation .saddled, p]
  for (sfx, mkPat) in [
      (" attacks while saddled", fun p n => TriggerPattern.attacks (mkSaddledAttacker p) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attack while saddled", fun p n => TriggerPattern.attacks (mkSaddledAttacker p) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attacks a player alone", fun p n => TriggerPattern.attacks p (.player .any) (alone := true) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attacks alone", fun p n => TriggerPattern.attacks p .any (alone := true) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attacks you or a planeswalker you control", fun p n => TriggerPattern.attacks p (.playerOrPlaneswalker .you) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attack you or a planeswalker you control", fun p n => TriggerPattern.attacks p (.playerOrPlaneswalker .you) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attacks one of your opponents or a planeswalker they control", fun p n => TriggerPattern.attacks p (.playerOrPlaneswalker .opponent) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attack one of your opponents or a planeswalker they control", fun p n => TriggerPattern.attacks p (.playerOrPlaneswalker .opponent) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attacks an opponent or a planeswalker they control", fun p n => TriggerPattern.attacks p (.playerOrPlaneswalker .opponent) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attack an opponent or a planeswalker they control", fun p n => TriggerPattern.attacks p (.playerOrPlaneswalker .opponent) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attacks enchanted player or a planeswalker they control", fun p n => TriggerPattern.attacks p (.playerOrPlaneswalker (.ofExpr .enchantedPlayer)) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attack enchanted player or a planeswalker they control", fun p n => TriggerPattern.attacks p (.playerOrPlaneswalker (.ofExpr .enchantedPlayer)) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attacks enchanted opponent or a planeswalker they control", fun p n => TriggerPattern.attacks p (.playerOrPlaneswalker (.ofExpr .enchantedPlayer)) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attack enchanted opponent or a planeswalker they control", fun p n => TriggerPattern.attacks p (.playerOrPlaneswalker (.ofExpr .enchantedPlayer)) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attacks you", fun p n => TriggerPattern.attacks p (.player .you) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attack you", fun p n => TriggerPattern.attacks p (.player .you) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attacks one of your opponents", fun p n => TriggerPattern.attacks p (.player .opponent) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attack one of your opponents", fun p n => TriggerPattern.attacks p (.player .opponent) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attacks an opponent", fun p n => TriggerPattern.attacks p (.player .opponent) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attack an opponent", fun p n => TriggerPattern.attacks p (.player .opponent) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attacks a player", fun p n => TriggerPattern.attacks p (.player .any) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attack a player", fun p n => TriggerPattern.attacks p (.player .any) (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attacks a battle", fun p n => TriggerPattern.attacks p .battle (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attack a battle", fun p n => TriggerPattern.attacks p .battle (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attacks", fun p n => TriggerPattern.attacks p (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" attack", fun p n => TriggerPattern.attacks p (minAttackers := n) (firstTimeEachTurn := isFirstTimeAtk)),
      (" blocks", fun p _ => TriggerPattern.blocks p),
      (" block", fun p _ => TriggerPattern.blocks p),
      (" becomes blocked", fun p _ => TriggerPattern.becomesBlocked p)
    ] do
    if let some subjStr0 := combatSl.dropSuffixLow? sfx then
      if sfx == " attacks" && lower subjStr0 == "a player" then
        return some (.attacks (.hasType .creature) .any (firstTimeEachTurn := isFirstTimeAtk),
          .oncePerBatch, .unlimited, #[.battlefield])
      let (subjStr, minN, forceBatch) : String × Nat × Bool :=
        match splitFirstCI? subjStr0 " or more " with
        | some (nStr, restS) =>
          match parseNatWord? nStr with
          | some n => (restS, n, true)
          | none => (subjStr0, 1, false)
        | none => (subjStr0, 1, false)
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        let pat := mkPat pred minN
        let grp :=
          if isBatch || forceBatch then
            match pat with
            | .attacks _ (.player _) .. => BatchGrouping.perPlayerInBatch
            | _ => .oncePerBatch
          else .perOccurrence
        let lim :=
          match pat with
          | .attacks .. => TriggerLimit.unlimited
          | _ => atkFirstTimeLim
        return some (pat, grp, lim, #[.battlefield])

  -- `"<subj> blocks or becomes blocked by <obj>"` (`Ornery Goblin`)
  if let some (subjStr, othStr) := (combatSl.splitFirstLow? " blocks or becomes blocked by " false).orElse
      (fun _ => combatSl.splitFirstLow? " block or become blocked by " false) then
    if let some (p, _) := parseTriggerSubjectPred? subjStr cardName then
      if let some othNp := parseNounPhrase othStr then
        return some (.or (.blocksCreature p othNp.filter.pred) (.becomesBlockedBy p othNp.filter.pred),
          .perOccurrence, atkFirstTimeLim, #[.battlefield])

  -- `"<subj> becomes blocked by N or more creatures"` (e.g. Seifer) and `"<subj> becomes blocked by <blocker>"` (CR 509.3d / 702.25a Flanking)
  if let some (subjStr, blkStr) := combatSl.splitFirstLow? " becomes blocked by " false then
    if let some (attPred, _) := parseTriggerSubjectPred? subjStr cardName then
      if let some nStr := dropSuffixCI? blkStr " or more creatures" then
        if let some n := parseNatWord? nStr then
          return some (.becomesBlocked attPred n, .perOccurrence, atkFirstTimeLim, #[.battlefield])
      if let some blkNp := parseNounPhrase blkStr then
        if blkNp.quantifier == .singular && !blkNp.isTarget then
          return some (.becomesBlockedBy attPred blkNp.filter.pred, .perOccurrence, atkFirstTimeLim, #[.battlefield])

  -- Generalized `"<subj> attacks <filtered player>"` (Namor, Okoye)
  for mid in #[" attacks ", " attack "] do
    if let some (subjStr, tgtStr) := sl.splitFirstLow? mid false then
      match parseTriggerSubjectPred? subjStr cardName, parsePlayerFilter? tgtStr with
      | some (pred, isBatch), some tgtPf =>
        let grp := if isBatch then BatchGrouping.perPlayerInBatch else .perOccurrence
        return some (.attacks pred (.player tgtPf), grp, .unlimited, #[.battlefield])
      | _, _ => pure ()

  -- Targeting (`"<subj> becomes the target of ..."`)
  for (sfx, byCtrl, srcKind, onlyTgt) in [
      (" becomes the target of a spell or ability you control that targets only it", PlayerFilter.you, TargetingSourceKind.spellOrAbility, true),
      (" becomes the target of a spell or ability an opponent controls that targets only it", PlayerFilter.opponent, TargetingSourceKind.spellOrAbility, true),
      (" becomes the target of a spell or ability that targets only it", PlayerFilter.any, TargetingSourceKind.spellOrAbility, true),
      (" becomes the target of an ability you control that targets only it", PlayerFilter.you, TargetingSourceKind.ability, true),
      (" becomes the target of an ability an opponent controls that targets only it", PlayerFilter.opponent, TargetingSourceKind.ability, true),
      (" becomes the target of an ability that targets only it", PlayerFilter.any, TargetingSourceKind.ability, true),
      (" becomes the target of a spell that targets only it", PlayerFilter.any, TargetingSourceKind.spell, true),
      (" becomes the target of a spell or ability you control", PlayerFilter.you, TargetingSourceKind.spellOrAbility, false),
      (" become the target of a spell or ability you control", PlayerFilter.you, TargetingSourceKind.spellOrAbility, false),
      (" becomes the target of a spell or ability an opponent controls", PlayerFilter.opponent, TargetingSourceKind.spellOrAbility, false),
      (" become the target of a spell or ability an opponent controls", PlayerFilter.opponent, TargetingSourceKind.spellOrAbility, false),
      (" becomes the target of an activated ability you control", PlayerFilter.you, TargetingSourceKind.activatedAbility, false),
      (" become the target of an activated ability you control", PlayerFilter.you, TargetingSourceKind.activatedAbility, false),
      (" becomes the target of an activated ability", PlayerFilter.any, TargetingSourceKind.activatedAbility, false),
      (" become the target of an activated ability", PlayerFilter.any, TargetingSourceKind.activatedAbility, false),
      (" becomes the target of a backup ability", PlayerFilter.any, TargetingSourceKind.backupAbility, false),
      (" become the target of a backup ability", PlayerFilter.any, TargetingSourceKind.backupAbility, false),
      (" becomes the target of an ability you control", PlayerFilter.you, TargetingSourceKind.ability, false),
      (" become the target of an ability you control", PlayerFilter.you, TargetingSourceKind.ability, false),
      (" becomes the target of an ability an opponent controls", PlayerFilter.opponent, TargetingSourceKind.ability, false),
      (" become the target of an ability an opponent controls", PlayerFilter.opponent, TargetingSourceKind.ability, false),
      (" becomes the target of a spell you control", PlayerFilter.you, TargetingSourceKind.spell, false),
      (" become the target of a spell you control", PlayerFilter.you, TargetingSourceKind.spell, false),
      (" becomes the target of a spell an opponent controls", PlayerFilter.opponent, TargetingSourceKind.spell, false),
      (" become the target of a spell an opponent controls", PlayerFilter.opponent, TargetingSourceKind.spell, false),
      (" becomes the target of a spell or ability", PlayerFilter.any, TargetingSourceKind.spellOrAbility, false),
      (" become the target of a spell or ability", PlayerFilter.any, TargetingSourceKind.spellOrAbility, false),
      (" becomes the target of a spell", PlayerFilter.any, TargetingSourceKind.spell, false),
      (" become the target of a spell", PlayerFilter.any, TargetingSourceKind.spell, false)
    ] do
    if let some subjStr := combatSl.dropSuffixLow? sfx then
      if lower subjStr == "a player or permanent" then
        return some (.becomesTarget .playerOrPermanent byCtrl srcKind isFirstTimeAtk onlyTgt, .perOccurrence, .unlimited, #[.battlefield])
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.becomesTarget (.object pred) byCtrl srcKind isFirstTimeAtk onlyTgt, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  return none

/-- Parse combined transform-or-enter triggers such as *Corruption of Towashi*
(`"a permanent you control transforms or a permanent you control enters[ the battlefield][ transformed]"`). -/
private def parseTransformsOrEntersTrigger?
    (sl : LowerSlice) (cardName : String) : Option AtomicTriggerResult := Id.run do
  if let some (lhsTr, rhsEnt) := sl.splitFirstLow? " transforms or " false then
    if let some (pred1, _) := parseTriggerSubjectPred? lhsTr cardName then
      if let some entSubj := (dropSuffixCI? rhsEnt " enters transformed").orElse
          (fun _ => dropSuffixCI? rhsEnt " enters the battlefield transformed") then
        if let some (pred2, _) := parseTriggerSubjectPred? entSubj cardName then
          let pred2Full :=
            match pred2 with
            | .all ps => ObjectPred.andAll (rankObjectPreds (#[.isKind .transformed] ++ ps))
            | other => ObjectPred.andAll (rankObjectPreds #[.isKind .transformed, other])
          return some (.or (.transformsInto pred1 none none) (.permanentEnters pred2Full),
            .perOccurrence, .unlimited, #[.battlefield])
      if let some entSubj := (dropSuffixCI? rhsEnt " enters").orElse
          (fun _ => dropSuffixCI? rhsEnt " enters the battlefield") then
        if let some (pred2, _) := parseTriggerSubjectPred? entSubj cardName then
          return some (.or (.transformsInto pred1 none none) (.permanentEnters pred2),
            .perOccurrence, .unlimited, #[.battlefield])
  return none

@[noinline] private def parseTapAndZoneTrigger?
    (sl : LowerSlice) (cardName : String) : Option AtomicTriggerResult := Id.run do
  -- Class level designation trigger (`"When this Class becomes level N, ..."`, CR 717.2b)
  if let some (subjStr, lvlStr) := sl.splitFirstLow? " becomes level " false then
    if let some n := parseNatWord? lvlStr then
      if let some (pred, _) := parseTriggerSubjectPred? subjStr cardName then
        return some (.becomesDesignation pred (.classLevel n), .perOccurrence, .unlimited, #[.battlefield])

  -- Transform / convert triggers (`<subj> enters or transforms/converts into <Name|characteristic>`,
  -- `<subj> transforms/converts [into <Name|characteristic>]`, CR 701.27f / 701.28a)
  let parseIntoTarget (intoRest : String) : Option String × Option ObjectPred :=
    if isSelfObjectPhrase intoRest then
      (if cardName.isEmpty then none else some cardName, none)
    else
      let cleaned := cleanClause intoRest
      let lowCleaned := lower cleaned
      if lowCleaned.startsWith "a " || lowCleaned.startsWith "an " then
        match parseNounPhrase cleaned with
        | some np => (none, some np.filter.pred)
        | none => (some cleaned, none)
      else (some cleaned, none)
  -- Combined transform or enter transformed trigger (`Corruption of Towashi`)
  if let some res := parseTransformsOrEntersTrigger? sl cardName then
    return some res
  for sep in #[
      " enters or transforms or converts into ", " enter or transform or convert into ",
      " enters or transforms into ", " enter or transform into ",
      " enters or converts into ", " enter or convert into "] do
    if let some (subjStr, intoRest) := sl.splitFirstLow? sep false then
      if !intoRest.contains '"' && !intoRest.contains ',' then
        if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
          let (fn?, ip?) := parseIntoTarget intoRest
          let grp := if isBatch then BatchGrouping.oncePerBatch else .perOccurrence
          return some (.or (.permanentEnters pred) (.transformsInto pred fn? ip?), grp, .unlimited, #[.battlefield])
  for sep in #[
      " transforms or converts into ", " transform or convert into ",
      " converts or transforms into ", " convert or transform into ",
      " transforms into ", " transform into ",
      " converts into ", " convert into "] do
    if let some (subjStr, intoRest) := sl.splitFirstLow? sep false then
      if !intoRest.contains '"' && !intoRest.contains ',' then
        if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
          let (fn?, ip?) := parseIntoTarget intoRest
          let grp := if isBatch then BatchGrouping.oncePerBatch else .perOccurrence
          return some (.transformsInto pred fn? ip?, grp, .unlimited, #[.battlefield])
  for trSfx in #[
      " transforms or converts", " transform or convert",
      " converts or transforms", " convert or transform",
      " transforms", " transform",
      " converts", " convert"] do
    if let some subjStr := sl.dropSuffixLow? trSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        let grp := if isBatch then BatchGrouping.oncePerBatch else .perOccurrence
        return some (.transformsInto pred none none, grp, .unlimited, #[.battlefield])

  -- Tap / untap / phase out / attach / unattach / plot / exploit (CR 603.2e / 603.10b–c / 702.110b / 702.170)
  for plotSfx in #[" becomes plotted", " become plotted"] do
    if let some subjStr := sl.dropSuffixLow? plotSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        let zones : Array ZoneKind := if pred == .sameAs .this then #[.exile] else #[.battlefield]
        return some (.becomesPlotted pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, zones)
  if let some (subjStr, hostStr0) := (sl.splitFirstLow? " becomes attached to " false).orElse
      (fun _ => sl.splitFirstLow? " become attached to " false) then
    let (hostStr, mvLe) : String × Bool :=
      match (dropSuffixCI? hostStr0 " with mana value less than or equal to that aura's mana value").orElse
          (fun _ => dropSuffixCI? hostStr0 " with mana value less than or equal to that attachment's mana value") with
      | some pre => (pre, true)
      | none => (hostStr0, false)
    match parseTriggerSubjectPred? subjStr cardName, parseNounPhrase hostStr with
    | some (attPred, isBatch), some hostNp =>
      return some (.becomesAttached attPred hostNp.filter.pred mvLe, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
    | _, _ => pure ()
  if let some (subjStr, hostStr) := sl.splitFirstLow? " becomes unattached from " false then
    match parseTriggerSubjectPred? subjStr cardName, parseNounPhrase hostStr with
    | some (attPred, isBatch), some hostNp =>
      return some (.becomesUnattached attPred hostNp.filter.pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
    | _, _ => pure ()
  if let some (subjStr, sacStr) := (sl.splitFirstLow? " exploits " false).orElse
      (fun _ => sl.splitFirstLow? " exploit " false) then
    match parseTriggerSubjectPred? subjStr cardName, parseNounPhrase sacStr with
    | some (expPred, isBatch), some sacNp =>
      return some (.exploits expPred sacNp.filter.pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
    | _, _ => pure ()
  if let some subjStr := sl.dropSuffixLow? " becomes tapped to pay a teamwork cost" then
    if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
      return some (.becomesTapped pred false false (some .teamwork), if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  for (sfx, mkPat) in [
      (" becomes tapped for the first time during each of your turns", fun p => TriggerPattern.becomesTapped p true true),
      (" become tapped for the first time during each of your turns", fun p => TriggerPattern.becomesTapped p true true),
      (" becomes tapped during your turn", fun p => TriggerPattern.becomesTapped p true),
      (" become tapped during your turn", fun p => TriggerPattern.becomesTapped p true),
      (" becomes tapped", fun p => TriggerPattern.becomesTapped p),
      (" become tapped", fun p => TriggerPattern.becomesTapped p),
      (" becomes untapped during your untap step", fun p => TriggerPattern.becomesUntapped p true),
      (" become untapped during your untap step", fun p => TriggerPattern.becomesUntapped p true),
      (" becomes untapped", fun p => TriggerPattern.becomesUntapped p),
      (" become untapped", fun p => TriggerPattern.becomesUntapped p),
      (" explores a land card", fun p => TriggerPattern.explores p (some (.hasType .land))),
      (" explore a land card", fun p => TriggerPattern.explores p (some (.hasType .land))),
      (" explores a nonland card", fun p => TriggerPattern.explores p (some (.not (.hasType .land)))),
      (" explore a nonland card", fun p => TriggerPattern.explores p (some (.not (.hasType .land)))),
      (" explores", fun p => TriggerPattern.explores p none),
      (" explore", fun p => TriggerPattern.explores p none),
      (" phases out", fun p => TriggerPattern.phasesOut p),
      (" phase out", fun p => TriggerPattern.phasesOut p),
      (" phases in", fun p => TriggerPattern.phasesIn p),
      (" phase in", fun p => TriggerPattern.phasesIn p),
      (" becomes unattached", fun p => TriggerPattern.becomesUnattached p)
    ] do
    if let some subjStr := sl.dropSuffixLow? sfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (mkPat pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- `"<subj> enters during <step/phase/your turn>"`
  if let some (subjStr, duringRest) := (sl.splitFirstLow? " enters during " false).orElse
      (fun _ => (sl.splitFirstLow? " enters the battlefield during " false).orElse
        (fun _ => (sl.splitFirstLow? " enter during " false).orElse
          (fun _ => sl.splitFirstLow? " enter the battlefield during " false))) then
    if lower duringRest == "your turn" then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.whenCond (.permanentEnters pred) .isYourTurn, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
    let spStr := (dropPrefixCI? duringRest "the ").getD duringRest
    match parseTriggerSubjectPred? subjStr cardName, parseStepOrPhase? spStr with
    | some (pred, isBatch), some (.step st) =>
      return some (.whenCond (.permanentEnters pred) (.duringStep st), if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
    | some (pred, isBatch), some (.phase ph) =>
      return some (.whenCond (.permanentEnters pred) (.duringPhase ph), if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
    | _, _ => pure ()

  -- Zone changes (CR 603.6a, 603.6c, 603.10a, 700.4)
  if sl.low == "one or more creatures you control and/or creature cards in your graveyard are put into exile" then
    let kayaSubj : ObjectPred := .any #[
      .all #[.inZone .battlefield, .hasType .creature, .controlledBy .you],
      .all #[.inZone .graveyard, .hasType .creature, .ownedBy .you]
    ]
    return some (.zoneChange kayaSubj (.inZones { zones := #[.battlefield, .graveyard], owner := .any }) .exile,
      .oncePerBatch, .unlimited, #[.battlefield])
  for (sfx, mkPat) in [
      (" enters from exile", fun p => TriggerPattern.zoneChange p .exile .battlefield),
      (" enter from exile", fun p => TriggerPattern.zoneChange p .exile .battlefield),
      (" enters the battlefield from exile", fun p => TriggerPattern.zoneChange p .exile .battlefield),
      (" enter the battlefield from exile", fun p => TriggerPattern.zoneChange p .exile .battlefield),
      (" enters from your graveyard", fun p => TriggerPattern.zoneChange p (.inZones .yourGraveyard) .battlefield),
      (" enter from your graveyard", fun p => TriggerPattern.zoneChange p (.inZones .yourGraveyard) .battlefield),
      (" enters the battlefield from your graveyard", fun p => TriggerPattern.zoneChange p (.inZones .yourGraveyard) .battlefield),
      (" enter the battlefield from your graveyard", fun p => TriggerPattern.zoneChange p (.inZones .yourGraveyard) .battlefield),
      (" enters from a graveyard", fun p => TriggerPattern.zoneChange p (.inZones .anyGraveyard) .battlefield),
      (" enter from a graveyard", fun p => TriggerPattern.zoneChange p (.inZones .anyGraveyard) .battlefield),
      (" enters the battlefield from a graveyard", fun p => TriggerPattern.zoneChange p (.inZones .anyGraveyard) .battlefield),
      (" enter the battlefield from a graveyard", fun p => TriggerPattern.zoneChange p (.inZones .anyGraveyard) .battlefield),
      (" enters untapped", fun p => TriggerPattern.zoneChange p (.notIn .battlefield) .battlefield none none none (some false)),
      (" enter untapped", fun p => TriggerPattern.zoneChange p (.notIn .battlefield) .battlefield none none none (some false)),
      (" enters the battlefield untapped", fun p => TriggerPattern.zoneChange p (.notIn .battlefield) .battlefield none none none (some false)),
      (" enter the battlefield untapped", fun p => TriggerPattern.zoneChange p (.notIn .battlefield) .battlefield none none none (some false)),
      (" enters tapped", fun p => TriggerPattern.zoneChange p (.notIn .battlefield) .battlefield none none none (some true)),
      (" enter tapped", fun p => TriggerPattern.zoneChange p (.notIn .battlefield) .battlefield none none none (some true)),
      (" enters the battlefield tapped", fun p => TriggerPattern.zoneChange p (.notIn .battlefield) .battlefield none none none (some true)),
      (" enter the battlefield tapped", fun p => TriggerPattern.zoneChange p (.notIn .battlefield) .battlefield none none none (some true)),
      (" enters under your control", fun p =>
        match p with
        | .any #[.sameAs .this, rhs] => TriggerPattern.permanentEnters (.any #[.sameAs .this, ObjectPred.andAll #[rhs, .controlledBy .you]])
        | _ => TriggerPattern.permanentEnters (ObjectPred.andAll #[p, .controlledBy .you])),
      (" enter under your control", fun p =>
        match p with
        | .any #[.sameAs .this, rhs] => TriggerPattern.permanentEnters (.any #[.sameAs .this, ObjectPred.andAll #[rhs, .controlledBy .you]])
        | _ => TriggerPattern.permanentEnters (ObjectPred.andAll #[p, .controlledBy .you])),
      (" enters under an opponent's control", fun p => TriggerPattern.permanentEnters (ObjectPred.andAll #[p, .controlledBy .opponent])),
      (" enter under an opponent's control", fun p => TriggerPattern.permanentEnters (ObjectPred.andAll #[p, .controlledBy .opponent])),
      (" enters the battlefield", fun p => TriggerPattern.permanentEnters p),
      (" enter the battlefield", fun p => TriggerPattern.permanentEnters p),
      (" enters", fun p => TriggerPattern.permanentEnters p),
      (" enter", fun p => TriggerPattern.permanentEnters p),
      (" dies during your turn", fun p => TriggerPattern.whenCond (.permanentDies p) .isYourTurn),
      (" die during your turn", fun p => TriggerPattern.whenCond (.permanentDies p) .isYourTurn),
      (" dies under your control", fun p => TriggerPattern.permanentDies (.all #[.controlledBy .you, p])),
      (" die under your control", fun p => TriggerPattern.permanentDies (.all #[.controlledBy .you, p])),
      (" dies", fun p => TriggerPattern.permanentDies p),
      (" die", fun p => TriggerPattern.permanentDies p),
      (" is put into a graveyard from the battlefield", fun p => TriggerPattern.permanentDies p),
      (" are put into a graveyard from the battlefield", fun p => TriggerPattern.permanentDies p),
      (" leaves the battlefield without dying", fun p => TriggerPattern.zoneChange p .battlefield (.notIn .graveyard)),
      (" leave the battlefield without dying", fun p => TriggerPattern.zoneChange p .battlefield (.notIn .graveyard)),
      (" is exiled from the battlefield while you're activating a craft ability",
        fun p => TriggerPattern.exiledWhileActivating p .battlefield .craft),
      (" is exiled from the battlefield while activating a craft ability",
        fun p => TriggerPattern.exiledWhileActivating p .battlefield .craft),
      (" is exiled from the battlefield", fun p => TriggerPattern.zoneChange p .battlefield .exile),
      (" are exiled from the battlefield", fun p => TriggerPattern.zoneChange p .battlefield .exile),
      (" are put into exile from graveyards and/or the battlefield during your turn",
        fun p => TriggerPattern.whenCond (.zoneChange p (.inZones { zones := #[.graveyard, .battlefield], owner := .any }) .exile) .isYourTurn),
      (" is put into exile from graveyards and/or the battlefield during your turn",
        fun p => TriggerPattern.whenCond (.zoneChange p (.inZones { zones := #[.graveyard, .battlefield], owner := .any }) .exile) .isYourTurn),
      (" are put into exile from graveyards and/or the battlefield",
        fun p => TriggerPattern.zoneChange p (.inZones { zones := #[.graveyard, .battlefield], owner := .any }) .exile),
      (" is put into exile from graveyards and/or the battlefield",
        fun p => TriggerPattern.zoneChange p (.inZones { zones := #[.graveyard, .battlefield], owner := .any }) .exile),
      (" are put into exile from your library and/or your graveyard",
        fun p => TriggerPattern.zoneChange p (.inZones { zones := #[.library, .graveyard], owner := .matching .you }) .exile),
      (" are put into exile from anywhere", fun p => TriggerPattern.zoneChange p .any .exile),
      (" is put into exile from anywhere", fun p => TriggerPattern.zoneChange p .any .exile),
      (" are put into exile", fun p => TriggerPattern.zoneChange p .any .exile),
      (" is put into exile", fun p => TriggerPattern.zoneChange p .any .exile),
      (" is put into exile from your library and/or your graveyard",
        fun p => TriggerPattern.zoneChange p (.inZones { zones := #[.library, .graveyard], owner := .matching .you }) .exile),
      (" are put into exile from your library",
        fun p => TriggerPattern.zoneChange p (.inZones .yourLibrary) .exile),
      (" is put into exile from your library",
        fun p => TriggerPattern.zoneChange p (.inZones .yourLibrary) .exile),
      (" are put into exile from your graveyard",
        fun p => TriggerPattern.zoneChange p (.inZones .yourGraveyard) .exile),
      (" is put into exile from your graveyard",
        fun p => TriggerPattern.zoneChange p (.inZones .yourGraveyard) .exile),
      (" leaves the battlefield during your turn", fun p => TriggerPattern.whenCond (.permanentLeaves p) .isYourTurn),
      (" leave the battlefield during your turn", fun p => TriggerPattern.whenCond (.permanentLeaves p) .isYourTurn),
      (" leaves the battlefield", fun p => TriggerPattern.permanentLeaves p),
      (" leave the battlefield", fun p => TriggerPattern.permanentLeaves p),
      (" leaves your graveyard during your turn", fun p => TriggerPattern.whenCond (.zoneChange p (.inZones .yourGraveyard) (.notIn .graveyard)) .isYourTurn),
      (" leave your graveyard during your turn", fun p => TriggerPattern.whenCond (.zoneChange p (.inZones .yourGraveyard) (.notIn .graveyard)) .isYourTurn),
      (" leaves your graveyard", fun p => TriggerPattern.zoneChange p (.inZones .yourGraveyard) (.notIn .graveyard)),
      (" leave your graveyard", fun p => TriggerPattern.zoneChange p (.inZones .yourGraveyard) (.notIn .graveyard)),
      (" leaves a graveyard", fun p => TriggerPattern.zoneChange p (.inZones .anyGraveyard) (.notIn .graveyard)),
      (" leave a graveyard", fun p => TriggerPattern.zoneChange p (.inZones .anyGraveyard) (.notIn .graveyard)),
      (" is put into your graveyard from the battlefield",
        fun p => TriggerPattern.zoneChange p (.inZones .battlefield) (.inZones .yourGraveyard)),
      (" are put into your graveyard from the battlefield",
        fun p => TriggerPattern.zoneChange p (.inZones .battlefield) (.inZones .yourGraveyard)),
      (" is put into your graveyard from anywhere other than the battlefield",
        fun p => TriggerPattern.zoneChange p (.notIn .battlefield) (.inZones .yourGraveyard)),
      (" are put into your graveyard from anywhere other than the battlefield",
        fun p => TriggerPattern.zoneChange p (.notIn .battlefield) (.inZones .yourGraveyard)),
      (" is put into a graveyard from anywhere other than the battlefield",
        fun p => TriggerPattern.zoneChange p (.notIn .battlefield) (.inZones .anyGraveyard)),
      (" are put into a graveyard from anywhere other than the battlefield",
        fun p => TriggerPattern.zoneChange p (.notIn .battlefield) (.inZones .anyGraveyard)),
      (" is put into an opponent's graveyard from the battlefield",
        fun p => TriggerPattern.zoneChange p (.inZones .battlefield) (.inZones { zones := #[.graveyard], owner := .matching .opponent })),
      (" are put into an opponent's graveyard from the battlefield",
        fun p => TriggerPattern.zoneChange p (.inZones .battlefield) (.inZones { zones := #[.graveyard], owner := .matching .opponent })),
      (" is put into a graveyard from the battlefield", fun p => TriggerPattern.permanentDies p),
      (" are put into a graveyard from the battlefield", fun p => TriggerPattern.permanentDies p),
      (" is put into your graveyard from your hand or library",
        fun p => TriggerPattern.zoneChange p (.inZones { zones := #[.hand, .library], owner := .matching .you }) (.inZones .yourGraveyard)),
      (" are put into your graveyard from your hand or library",
        fun p => TriggerPattern.zoneChange p (.inZones { zones := #[.hand, .library], owner := .matching .you }) (.inZones .yourGraveyard)),
      (" is put into your graveyard from your hand or your library",
        fun p => TriggerPattern.zoneChange p (.inZones { zones := #[.hand, .library], owner := .matching .you }) (.inZones .yourGraveyard)),
      (" are put into your graveyard from your hand or your library",
        fun p => TriggerPattern.zoneChange p (.inZones { zones := #[.hand, .library], owner := .matching .you }) (.inZones .yourGraveyard)),
      (" is put into your graveyard from your library",
        fun p => TriggerPattern.zoneChange p (.inZones .yourLibrary) (.inZones .yourGraveyard)),
      (" is milled", fun p => TriggerPattern.zoneChange p .library .graveyard (some .mill)),
      (" are milled", fun p => TriggerPattern.zoneChange p .library .graveyard (some .mill)),
      (" are put into your graveyard from your library",
        fun p => TriggerPattern.zoneChange p (.inZones .yourLibrary) (.inZones .yourGraveyard)),
      (" is put into a graveyard from a library",
        fun p => TriggerPattern.zoneChange p (.inZones { zones := #[.library], owner := .any }) (.inZones .anyGraveyard)),
      (" are put into a graveyard from a library",
        fun p => TriggerPattern.zoneChange p (.inZones { zones := #[.library], owner := .any }) (.inZones .anyGraveyard)),
      (" is put into your graveyard from anywhere during your turn",
        fun p => TriggerPattern.whenCond (.zoneChange p .any (.inZones .yourGraveyard)) .isYourTurn),
      (" are put into your graveyard from anywhere during your turn",
        fun p => TriggerPattern.whenCond (.zoneChange p .any (.inZones .yourGraveyard)) .isYourTurn),
      (" is put into your graveyard from anywhere",
        fun p => TriggerPattern.zoneChange p .any (.inZones .yourGraveyard)),
      (" are put into your graveyard from anywhere",
        fun p => TriggerPattern.zoneChange p .any (.inZones .yourGraveyard)),
      (" is put into an opponent's graveyard from anywhere",
        fun p => TriggerPattern.zoneChange p .any (.inZones { zones := #[.graveyard], owner := .matching .opponent })),
      (" are put into an opponent's graveyard from anywhere",
        fun p => TriggerPattern.zoneChange p .any (.inZones { zones := #[.graveyard], owner := .matching .opponent })),
      (" is put into a graveyard from anywhere",
        fun p => TriggerPattern.zoneChange p .any (.inZones .anyGraveyard)),
      (" are put into a graveyard from anywhere",
        fun p => TriggerPattern.zoneChange p .any (.inZones .anyGraveyard)),
      (" is put into a graveyard", fun p => TriggerPattern.permanentDies p),
      (" are put into a graveyard", fun p => TriggerPattern.permanentDies p),
      (" is put into a library from anywhere",
        fun p => TriggerPattern.zoneChange p .any (.inZones { zones := #[.library], owner := .any })),
      (" are put into a library from anywhere",
        fun p => TriggerPattern.zoneChange p .any (.inZones { zones := #[.library], owner := .any })),
      (" is returned to its owner's hand",
        fun p => TriggerPattern.zoneChange p (.inZones .battlefield)
          (.inZones { zones := #[.hand], owner := .any }))
    ] do
    let (slZone, zLim) : LowerSlice × TriggerLimit :=
      match sl.dropSuffixLow? " for the first time each turn" with
      | some pre => (LowerSlice.of pre, .onceEachTurn)
      | none => (sl, .unlimited)
    if let some subjStr := slZone.dropSuffixLow? sfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        let zones : Array ZoneKind :=
          if (sfx.contains "from your library" || sfx.contains "from anywhere") && pred == .sameAs .this then
            #[.graveyard]
          else #[.battlefield]
        return some (mkPat pred, if isBatch then .oncePerBatch else .perOccurrence, zLim, zones)

  -- Passive tap-for-mana trigger (`"enchanted land is tapped for mana"`, Wild Growth;
  -- `"a basic land is tapped for mana of the chosen color"`, Gauntlet of Power;
  -- `"a land's ability causes you to add one or more mana of the chosen color"`, Caged Sun)
  if let some (srcPoss, tail) := sl.splitFirstLow? "'s ability causes " false then
    if let some whoStr := dropSuffixCI? tail " to add one or more mana of the chosen color" then
      match parseTriggerSubjectPred? srcPoss cardName, parsePlayerFilter? whoStr with
      | some (pred, _), some who =>
        return some (.activateAbility who pred (.tappedForMana none true false), .perOccurrence, .unlimited, #[.battlefield])
      | _, _ => pure ()
  if let some subjStr := sl.dropSuffixLow? " is tapped for mana of the chosen color" then
    if let some (pred, _) := parseTriggerSubjectPred? subjStr cardName then
      return some (.activateAbility .any pred (.tappedForMana none true), .perOccurrence, .unlimited, #[.battlefield])
  if let some subjStr := sl.dropSuffixLow? " is tapped for mana" then
    if let some (pred, _) := parseTriggerSubjectPred? subjStr cardName then
      return some (.activateAbility .any pred (.tappedForMana none), .perOccurrence, .unlimited, #[.battlefield])

  -- Passive ability-activation trigger (`"an ability of equipped creature is activated"`, Illusionist's Bracers)
  if let some restAb := sl.dropPrefixLow? "an ability of " then
    if let some subjStr := dropSuffixCI? restAb " is activated" then
      if let some (pred, _) := parseTriggerSubjectPred? subjStr cardName then
        let ws := (splitWords (lower (cleanClause subjStr))).map cleanClause
        let effPermOnly := !(ws.any fun w =>
          w == "card" || w == "cards" || w == "source" || w == "sources" ||
          w == "spell" || w == "spells" || w == "scheme" || w == "schemes" ||
          w == "emblem" || w == "emblems")
        return some (.activateAbility .any pred .any (permanentOnly := effPermOnly), .perOccurrence, .unlimited, #[.battlefield])

  -- Champion trigger (`"a <pred> is championed with this creature"`, CR 702.72c)
  if let some (subjStr, withPart) := sl.splitFirstLow? " is championed with " false then
    if isSelfObjectPhrase withPart then
      if let some (pred, _) := parseTriggerSubjectPred? subjStr cardName then
        return some (.championed pred, .perOccurrence, .unlimited, #[.battlefield])

  -- Vanishing last-counter-removed trigger (`"the last <kind> counter is removed from this permanent"`, CR 702.63a)
  if let some restLast := sl.dropPrefixLow? "the last " then
    if let some (kindStr, fromPart) := splitFirstCI? restLast " counter is removed from " then
      let kWords := (splitWords kindStr).toList.map lower
      if let some (k, consumed) := CounterKind.ofPrefix kWords then
        if consumed == kWords.length && isSelfObjectPhrase fromPart then
          return some (.lastCounterRemoved k (.sameAs .this), .perOccurrence, .unlimited, #[.battlefield])

  -- Countered spell (CR 603.10e / 113.6)
  if let some restCounter := sl.dropPrefixLow? "a spell or ability " then
    if let some (ctrlPart, spellStr) := splitFirstCI? restCounter " counters " then
      let ctrlLow := lower (cleanClause ctrlPart)
      let byCtrl? : Option PlayerFilter :=
        if ctrlLow == "you control" then some .you
        else if ctrlLow == "an opponent controls" || ctrlLow == "opponents control" then some .opponent
        else if ctrlLow == "a player controls" || ctrlLow == "players control" then some .any
        else none
      if let some byCtrl := byCtrl? then
        let spLow := lower (cleanClause spellStr)
        let spPred? : Option ObjectPred :=
          if spLow == "a spell" || spLow == "spell" then some .anyObject
          else (parseTriggerSubjectPred? spellStr cardName).map Prod.fst
        if let some spPred := spPred? then
          return some (.spellCountered spPred (some byCtrl), .perOccurrence, .unlimited, #[.battlefield])
  if let some spellStr := sl.dropSuffixLow? " is countered" then
    if let some (pred, _) := parseTriggerSubjectPred? spellStr cardName then
      let isSelf : Bool :=
        pred == .sameAs .this ||
          match pred with
          | .all ps => ps.contains (.sameAs .this)
          | _ => false
      let zones : Array ZoneKind := if isSelf then #[.stack] else #[.battlefield]
      return some (.spellCountered pred none, .perOccurrence, .unlimited, zones)
  return none

private partial def parseAtomicTriggerEvent? (clause : String) (cardName : String) :
    Option AtomicTriggerResult := Id.run do
  let s := cleanClause (replaceCardNameOutsideQuotes clause cardName "this permanent")
  let sl := LowerSlice.of s
  let l := sl.low

  if let some sp := parseStepClause? s then
    return some (sp, .perOccurrence, .unlimited, #[.battlefield])

  if l == "the ring tempts you" then
    return some (.playerAction .you .ringTempts, .perOccurrence, .unlimited, #[.battlefield])
  if l == "you choose a creature as your ring-bearer" then
    return some (.playerAction .you .chooseRingBearer, .perOccurrence, .unlimited, #[.battlefield])
  if l == "the final chapter ability of a saga you control resolves" then
    return some (.stackObjectResolves (.all #[.hasSubtype (.literal .saga), .controlledBy .you]),
      .perOccurrence, .unlimited, #[.battlefield])
  if l == "a mana ability of this creature resolves" || l == "a mana ability of this permanent resolves" then
    return some (.activateAbility .any (.sameAs .this) .manaAbility, .perOccurrence, .unlimited, #[.battlefield])
  if l == "a creature you control attacking causes a triggered ability of that creature to trigger" then
    return some (.abilityTriggers (.all #[.hasType .creature, .controlledBy .you]) true,
      .perOccurrence, .unlimited, #[.battlefield])
  if let some restAtkTr := sl.dropPrefixLow? "a creature attacking causes a triggered ability of " then
    if let some subjStr := dropSuffixCI? restAtkTr " to trigger" then
      if let some (pred, _) := parseTriggerSubjectPred? subjStr cardName then
        return some (.abilityTriggers pred true, .perOccurrence, .unlimited, #[.battlefield])
  if l == "a creature attacking causes a triggered ability to trigger" then
    return some (.abilityTriggers .anyObject true, .perOccurrence, .unlimited, #[.battlefield])

  if let some castRest := (sl.dropPrefixLow? "that mana is spent to cast ").orElse
      (fun _ => sl.dropPrefixLow? "you spend this mana to cast ") then
    if (lower castRest).contains "shares a creature type with your commander" then
      let allZones : ZoneSetSpec :=
        { zones := #[.library, .hand, .battlefield, .graveyard, .stack, .exile, .command], owner := .any }
      let pred : ObjectPred := .all #[.hasType .creature, .shares .creatureType (.inZones allZones (.all #[.isCommander, .ownedBy .you]))]
      return some (.castSpell .you pred (manaSpent? := some .fromSource), .perOccurrence, .unlimited, #[.battlefield])
    let castCore := (dropSuffixCI? castRest " this turn").getD castRest
    if lower castCore == "a spell" then
      return some (.castSpell .you .anyObject (manaSpent? := some .fromSource), .perOccurrence, .unlimited, #[.battlefield])
    let castCore := (dropSuffixCI? castCore " spell").getD castCore
    if let some np := parseNounPhrase castCore then
      let sp := match np.filter.pred with
        | .isKind .spell => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
        | other => other
      return some (.castSpell .you sp (manaSpent? := some .fromSource), .perOccurrence, .unlimited, #[.battlefield])

  -- Madcap Jester: `"a spell or ability <ctrl> causes one or more cards to be exiled from <owner>'s library"`
  -- Karmic Justice: `"a spell or ability <ctrl> destroys <subj>"`
  if let some rest := sl.dropPrefixLow? "a spell or ability " then
    if let some (ctrlStr, subjStr) := splitFirstCI? rest " destroys " then
      let ctrl? : Option PlayerFilter :=
        match lower (cleanClause ctrlStr) with
        | "you control" => some .you
        | "an opponent controls" => some .opponent
        | "a player controls" => some .any
        | _ => none
      if let some ctrl := ctrl? then
        if let some (subj, isBatch) := parseTriggerSubjectPred? subjStr cardName then
          return some (.zoneChange subj .battlefield (.notIn .battlefield) (some .destroy) none (some ctrl),
            if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
    if let some (ctrlStr, afterCauses) := splitFirstCI? rest " causes " then
      let ctrl? : Option PlayerFilter :=
        match lower (cleanClause ctrlStr) with
        | "you control" => some .you
        | "an opponent controls" => some .opponent
        | "a player controls" => some .any
        | _ => none
      if let some ctrl := ctrl? then
        let (isBatch?, fromStr?) : Option Bool × Option String :=
          match dropPrefixCI? afterCauses "one or more cards to be exiled from " with
          | some f => (some true, some f)
          | none =>
            match dropPrefixCI? afterCauses "a card to be exiled from " with
            | some f => (some false, some f)
            | none => (none, none)
        if let (some isBatch, some fromStr) := (isBatch?, fromStr?) then
          let subj? : Option ObjectPred :=
            match lower (cleanClause fromStr) with
            | "an opponent's library" => some (.ownedBy .opponent)
            | "your library" => some (.ownedBy .you)
            | "a library" => some .anyObject
            | _ => none
          if let some subj := subj? then
            return some (.zoneChange subj .library .exile none none (some ctrl),
              if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- `"the <ordinal> <counter> counter is put on <subj>"` (Plan / counter-threshold triggers, CR 715.2b)
  if let some res := parseOrdinalCounterPutTrigger? sl cardName then
    return some res

  if let some (lhs, rhs) := (sl.splitFirstLow? " and whenever " false).orElse
      (fun _ => (sl.splitFirstLow? " and when " false).orElse
        (fun _ => sl.splitFirstLow? " and at " false)) then
    if let (some (p1, g1, l1, z1), some (p2, g2, l2, z2)) :=
        (parseAtomicTriggerEvent? lhs cardName, parseAtomicTriggerEvent? rhs cardName) then
      if g1 == g2 && l1 == l2 && z1 == z2 then
        return some (.or p1 p2, g1, l1, z1)

  -- Combined transform or enter transformed trigger (`Corruption of Towashi`)
  if let some res := parseTransformsOrEntersTrigger? sl cardName then
    return some res
  for sep in #[", or a ", ", or an ", ", or another ", " or an opponent ", " or you ", " or your ", " or a player ", " or this permanent ", " or this creature ", " or this artifact ", " or this spacecraft ", " or enchanted creature ", " or equipped creature ", " or another ", " or a ", " or an "] do
    if let some (lhs, rhsTail) := sl.splitFirstLow? sep false then
      let rhs := ((dropPrefixCI? sep ", or ").orElse (fun _ => dropPrefixCI? sep " or ") |>.getD "") ++ " " ++ rhsTail
      if let (some (p1, g1, l1, z1), some (p2, g2, l2, z2)) :=
          (parseAtomicTriggerEvent? lhs cardName, parseAtomicTriggerEvent? rhs cardName) then
        let normOr : TriggerPattern × BatchGrouping × TriggerLimit → TriggerPattern × BatchGrouping × TriggerLimit
          | (.drawCard w ex none, g, .nthEachTurn n) => (.drawCard w ex (some n), g, .unlimited)
          | other => other
        let (p1, g1, l1) := normOr (p1, g1, l1)
        let (p2, g2, l2) := normOr (p2, g2, l2)
        let grpCompat := g1 == g2 || (g1 == .perPlayerInBatch && g2 == .perOccurrence) || (g1 == .perOccurrence && g2 == .perPlayerInBatch)
        if grpCompat && l1 == l2 && z1 == z2 then
          let combinedGrp := if g1 == .perOccurrence || g2 == .perOccurrence then .perOccurrence else g1
          return some (.or p1 p2, combinedGrp, l1, z1)

  if sl.low == "this creature enters or the creature it haunts dies" ||
      sl.low == "this permanent enters or the creature it haunts dies" ||
      sl.low == "this creature enters or the creature this creature haunts dies" ||
      sl.low == "this permanent enters or the creature this permanent haunts dies" then
    return some (.or TriggerPattern.thisEnters .hauntedCreatureDies, .perOccurrence, .unlimited, #[.battlefield, .exile])
  if sl.low == "the creature it haunts dies" || sl.low == "the creature this creature haunts dies" ||
      sl.low == "the creature this permanent haunts dies" ||
      sl.low == "the creature this card haunts dies" ||
      sl.low == "the creature this spell haunts dies" then
    return some (.hauntedCreatureDies, .perOccurrence, .unlimited, #[.exile])
  if sl.low == "this spell is put into a graveyard during its resolution" ||
      sl.low == "this spell card is put into a graveyard during its resolution" ||
      sl.low == "this spell card is put into a graveyard after resolving" then
    return some (.thisSpellResolvedToGraveyard, .perOccurrence, .unlimited, #[.stack])
  if sl.low == "it enters this way" || sl.low == "this creature enters this way" ||
      sl.low == "this permanent enters this way" then
    return some (.entersViaEscapeReplacement, .perOccurrence, .unlimited, #[.battlefield])

  if sl.low == "one or more of your opponents are attacked" || sl.low == "one or more opponents are attacked" then
    return some (.attacks (.hasType .creature) (.playerOrPlaneswalker .opponent), .oncePerBatch, .unlimited, #[.battlefield])
  if sl.low == "enchanted player is attacked" then
    return some (.attacks (.hasType .creature) (.player { relation := .anyPlayer, pred := .matchesExpr .enchantedPlayer }), .oncePerBatch, .unlimited, #[.battlefield])
  if sl.low == "you attack with this creature and/or your commander" ||
      sl.low == "you attack with this permanent and/or your commander" ||
      sl.low == "one or more permanent that is this permanent or commander you control attack" ||
      sl.low == "one or more creature that is this permanent or commander you control attack" then
    return some (.attacks (.any #[.sameAs .this, .all #[.isCommander, .controlledBy .you]]) .any, .oncePerBatch, .unlimited, #[.battlefield])

  for (sfx, mkPat) in [
      (" enters or when it's turned face up", fun p => TriggerPattern.or (.permanentEnters p) (.turnedFaceUp p)),
      (" enters or is turned face up", fun p => TriggerPattern.or (.permanentEnters p) (.turnedFaceUp p)),
      (" is turned face up", fun p => TriggerPattern.turnedFaceUp p),
      (" enters or leaves the battlefield", fun p => TriggerPattern.or (.permanentEnters p) (.permanentLeaves p)),
      (" enter or leave the battlefield", fun p => TriggerPattern.or (.permanentEnters p) (.permanentLeaves p)),
      (" enters or deals combat damage to a player",
        fun p => TriggerPattern.or (.permanentEnters p) (.damageDealt p (.player .any) true)),
      (" enter or deal combat damage to a player",
        fun p => TriggerPattern.or (.permanentEnters p) (.damageDealt p (.player .any) true)),
      (" enters or attacks", fun p => TriggerPattern.or (.permanentEnters p) (.attacks p)),
      (" enter or attack", fun p => TriggerPattern.or (.permanentEnters p) (.attacks p)),
      (" attacks or enters attacking", fun p => TriggerPattern.or (.attacks p) (.permanentEnters (ObjectPred.andAll #[p, .combatRole .attacking]))),
      (" attack or enter attacking", fun p => TriggerPattern.or (.attacks p) (.permanentEnters (ObjectPred.andAll #[p, .combatRole .attacking]))),
      (" enters or becomes tapped", fun p => TriggerPattern.or (.permanentEnters p) (.becomesTapped p)),
      (" enter or become tapped", fun p => TriggerPattern.or (.permanentEnters p) (.becomesTapped p)),
      (" enters or becomes monstrous", fun p => TriggerPattern.or (.permanentEnters p) (.becomesDesignation p .monstrous)),
      (" enter or become monstrous", fun p => TriggerPattern.or (.permanentEnters p) (.becomesDesignation p .monstrous)),
      (" enters and whenever it attacks while saddled",
        fun p => TriggerPattern.or (.permanentEnters p) (.attacks (ObjectPred.andAll #[p, .hasDesignation .saddled]))),
      (" enters and whenever you expend 4",
        fun p => TriggerPattern.or (.permanentEnters p) (.playerAction .you (.expend 4))),
      (" enters and whenever you expend 8",
        fun p => TriggerPattern.or (.permanentEnters p) (.playerAction .you (.expend 8))),
      (" enters or becomes the target of a spell or ability an opponent controls",
        fun p => TriggerPattern.or (.permanentEnters p) (.becomesTarget (.object p) .opponent .spellOrAbility)),
      (" enter or become the target of a spell or ability an opponent controls",
        fun p => TriggerPattern.or (.permanentEnters p) (.becomesTarget (.object p) .opponent .spellOrAbility)),
      (" enters or dies", fun p => TriggerPattern.or (.permanentEnters p) (.permanentDies p)),
      (" enter or die", fun p => TriggerPattern.or (.permanentEnters p) (.permanentDies p)),
      (" enters or is put into a graveyard from the battlefield", fun p => TriggerPattern.or (.permanentEnters p) (.permanentDies p)),
      (" enter or are put into a graveyard from the battlefield", fun p => TriggerPattern.or (.permanentEnters p) (.permanentDies p)),
      (" attacks or dies", fun p => TriggerPattern.or (.attacks p) (.permanentDies p)),
      (" attack or die", fun p => TriggerPattern.or (.attacks p) (.permanentDies p)),
      (" attacks or blocks", fun p => TriggerPattern.or (.attacks p) (.blocks p)),
      (" attack or block", fun p => TriggerPattern.or (.attacks p) (.blocks p)),
      (" blocks or becomes blocked by one or more creatures",
        fun p => TriggerPattern.or (.blocks p) (.becomesBlocked p 1)),
      (" block or become blocked by one or more creatures",
        fun p => TriggerPattern.or (.blocks p) (.becomesBlocked p 1)),
      (" attacks or becomes the target of a spell an opponent controls",
        fun p => TriggerPattern.or (.attacks p) (.becomesTarget (.object p) .opponent .spell)),
      (" attacks or becomes the target of a spell",
        fun p => TriggerPattern.or (.attacks p) (.becomesTarget (.object p) .any .spell)),
      (" attacks, blocks, or becomes the target of a spell",
        fun p => TriggerPattern.or (.or (.attacks p) (.blocks p)) (.becomesTarget (.object p) .any .spell)),
      (" becomes tapped or is dealt damage",
        fun p => TriggerPattern.or (.becomesTapped p) (.damageDealt .anyObject (.object { zones := .battlefield, pred := p }))),
      (" become tapped or are dealt damage",
        fun p => TriggerPattern.or (.becomesTapped p) (.damageDealt .anyObject (.object { zones := .battlefield, pred := p }))),
      (" dies or is put into exile from the battlefield",
        fun p => TriggerPattern.or (.permanentDies p) (.zoneChange p .battlefield .exile)),
      (" die or are put into exile from the battlefield",
        fun p => TriggerPattern.or (.permanentDies p) (.zoneChange p .battlefield .exile)),
      (" is put into a graveyard from the battlefield or is put into exile from the battlefield",
        fun p => TriggerPattern.or (.permanentDies p) (.zoneChange p .battlefield .exile)),
      (" are put into a graveyard from the battlefield or are put into exile from the battlefield",
        fun p => TriggerPattern.or (.permanentDies p) (.zoneChange p .battlefield .exile)),
      (" is put into exile from the battlefield",
        fun p => TriggerPattern.zoneChange p .battlefield .exile),
      (" are put into exile from the battlefield",
        fun p => TriggerPattern.zoneChange p .battlefield .exile),
      (" dies or is put into exile",
        fun p => TriggerPattern.or (.permanentDies p) (.zoneChange p .battlefield .exile)),
      (" die or are put into exile",
        fun p => TriggerPattern.or (.permanentDies p) (.zoneChange p .battlefield .exile)),
      (" becomes untapped or leaves the battlefield",
        fun p => TriggerPattern.or (.becomesUntapped p) (.permanentLeaves p)),
      (" become untapped or leave the battlefield",
        fun p => TriggerPattern.or (.becomesUntapped p) (.permanentLeaves p))
    ] do
    if let some subjStr := sl.dropSuffixLow? sfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        let grp := if isBatch then BatchGrouping.oncePerBatch else .perOccurrence
        return some (mkPat pred, grp, .unlimited, #[.battlefield])

  if sl.low == "chaos ensues" then
    return some (.chaosEnsues, .perOccurrence, .unlimited, #[.command])
  if sl.low == "a player planeswalks" then
    return some (.planeswalk, .perOccurrence, .unlimited, #[.command])
  if let some pwRest := sl.dropPrefixLow? "you planeswalk to " then
    if let some (planeStr, stepStr) := splitFirstCI? pwRest " and at " then
      let pNorm := cleanClause (replaceCardNameOutsideQuotes planeStr cardName "this permanent")
      if isSelfObjectPhrase pNorm then
        if let some stepPat := parseStepClause? stepStr then
          return some (.or .planeswalkToThis stepPat, .perOccurrence, .unlimited, #[.command])
    let pNorm := cleanClause (replaceCardNameOutsideQuotes pwRest cardName "this permanent")
    if isSelfObjectPhrase pNorm then
      return some (.planeswalkToThis, .perOccurrence, .unlimited, #[.command])
  if let some pwAwayRest := sl.dropPrefixLow? "you planeswalk away from " then
    let pNorm := cleanClause (replaceCardNameOutsideQuotes pwAwayRest cardName "this permanent")
    if isSelfObjectPhrase pNorm then
      return some (.planeswalkAwayFromThis, .perOccurrence, .unlimited, #[.command])
  if let some encRest := sl.dropPrefixLow? "you encounter " then
    let eNorm := cleanClause (replaceCardNameOutsideQuotes encRest cardName "this permanent")
    if isSelfObjectPhrase eNorm then
      return some (.encounterThis, .perOccurrence, .unlimited, #[.command])
  if let some (whoStr, dieRest) := (sl.splitFirstLow? " roll " false).orElse
      (fun _ => sl.splitFirstLow? " rolls " false) then
    let dLow := lower (cleanClause dieRest)
    if dLow == "the planar die" then
      if let some pf := parsePlayerFilter? whoStr then
        return some (.rollPlanarDie pf false, .perOccurrence, .unlimited, #[.command])
    if dLow == "a blank on the planar die" then
      if let some pf := parsePlayerFilter? whoStr then
        return some (.rollPlanarDie pf true, .perOccurrence, .unlimited, #[.command])
  if sl.low == "one or more cards enter or leave enchanted zone" then
    return some (.enchantedZoneCardMove, .oncePerBatch, .unlimited, #[.battlefield])
  if sl.low == "two or more creatures you control attack in a band" then
    return some (.attacksInBand .you 2, .oncePerBatch, .unlimited, #[.battlefield])
  if sl.low == "a spell you control causes you to gain card advantage" ||
      sl.low == "you gain card advantage from a spell" then
    return some (.gainCardAdvantage .you, .perOccurrence, .unlimited, #[.battlefield])
  if sl.low == "an opponent pays a tax from a spell or permanent you control" then
    return some (.paysTax .opponent .you, .perOccurrence, .unlimited, #[.battlefield])
  -- `<who> plays a card exiled with <self>` / `<who> plays a land or casts a spell from among cards exiled with <self>` (Prowl, Stoic Strategist)
  for (mid, _) in #[
      (" plays a land or casts a spell from among cards exiled with ", ()),
      (" play a land or cast a spell from among cards exiled with ", ()),
      (" plays a card exiled with ", ()),
      (" play a card exiled with ", ())
    ] do
    if let some (whoStr, exRest) := sl.splitFirstLow? mid false then
      if let some pf := parsePlayerFilter? whoStr then
        let eNorm := cleanClause (replaceCardNameOutsideQuotes exRest cardName "this permanent")
        if isSelfObjectPhrase eNorm then
          return some (.playLandOrCastSpell pf (.isKind .exiledWithSource), .perOccurrence, .unlimited, #[.battlefield])
  if sl.startsWithLow "you " then
    if sl.low == "you set this scheme in motion" then
      return some (.setSchemeInMotion true false, .perOccurrence, .unlimited, #[.command])
    if sl.low == "you set a non-ongoing scheme in motion" then
      return some (.setSchemeInMotion false true, .perOccurrence, .unlimited, #[.command])
    if sl.low == "you set a scheme in motion" then
      return some (.setSchemeInMotion false false, .perOccurrence, .unlimited, #[.command])
    if sl.low == "you play a land or cast a spell" then
      return some (.playLandOrCastSpell .you, .perOccurrence, .unlimited, #[.battlefield])
    if let some cardRest := sl.dropPrefixLow? "you play a card with " then
      if let some nStr := dropSuffixCI? cardRest " or more card types" then
        if let some n := parseNatWord? nStr then
          return some (.playLandOrCastSpell .you (.cardTypeCount .ge n), .perOccurrence, .unlimited, #[.battlefield])
    if sl.low == "you play a land or cast a spell from anywhere other than your hand" then
      return some (.or (.playLand .you (.hasType .land) none (some .hand))
        (.castSpell .you .anyObject (notFromZone? := some .hand)), .perOccurrence, .unlimited, #[.battlefield])
    if let some exRest := sl.dropPrefixLow? "you play a land or cast a spell from among cards exiled with " then
      let eNorm := cleanClause (replaceCardNameOutsideQuotes exRest cardName "this permanent")
      if isSelfObjectPhrase eNorm then
        return some (.playLandOrCastSpell .you (.isKind .exiledWithSource), .perOccurrence, .unlimited, #[.battlefield])
    let castSplit? :=
      (sl.splitFirstLow? " or you cast " false).orElse fun _ =>
      sl.splitFirstLow? " or cast " false
    if let some (lhs, rhs) := castSplit? then
      match parseAtomicTriggerEvent? lhs cardName, parseAtomicTriggerEvent? ("you cast " ++ rhs) cardName with
      | some (p1, g1, l1, z1), some (p2, _, _, _) =>
        return some (.or p1 p2, g1, l1, z1)
      | _, _ => pure ()
    let actSplit? :=
      (sl.splitFirstLow? " or you activate " false).orElse fun _ =>
      sl.splitFirstLow? " or activate " false
    if let some (lhs, rhs) := actSplit? then
      match parseAtomicTriggerEvent? lhs cardName, parseAtomicTriggerEvent? ("you activate " ++ rhs) cardName with
      | some (p1, g1, l1, z1), some (p2, _, _, _) =>
        return some (.or p1 p2, g1, l1, z1)
      | _, _ => pure ()

  if let some res := parsePlayerLedTrigger? parseAtomicTriggerEvent? sl cardName then
    return some res
  if let some res := parsePassiveCounterAndDamageTrigger? s sl cardName then
    return some res
  if let some res := parseCombatAndTargetTrigger? sl cardName then
    return some res
  if let some res := parseTapAndZoneTrigger? sl cardName then
    return some res
  -- Disjunctive `"<pat1> phases out or <pat2>"` (`The War Doctor` RT)
  if let some (lhsPre, rhsRaw) := sl.splitFirstLow? " phases out or " false then
    match parseTapAndZoneTrigger? (LowerSlice.of (lhsPre ++ " phases out")) cardName,
          parseAtomicTriggerEvent? rhsRaw cardName with
    | some (p1, g1, l1, z1), some (p2, g2, _, _) =>
      let g := if g1 == .oncePerBatch || g2 == .oncePerBatch then BatchGrouping.oncePerBatch else .perOccurrence
      return some (.or p1 p2, g, l1, z1)
    | _, _ => pure ()
  if let some (lhsPre, rhsRaw) := sl.splitFirstLow? " phase out or " false then
    match parseTapAndZoneTrigger? (LowerSlice.of (lhsPre ++ " phase out")) cardName,
          parseAtomicTriggerEvent? rhsRaw cardName with
    | some (p1, g1, l1, z1), some (p2, g2, _, _) =>
      let g := if g1 == .oncePerBatch || g2 == .oncePerBatch then BatchGrouping.oncePerBatch else .perOccurrence
      return some (.or p1 p2, g, l1, z1)
    | _, _ => pure ()
  -- CR 603.8 state-triggered abilities (`"When there are nine or more incarnation counters on this enchantment, ..."`, `"When Dark Depths has no ice counters on it, ..."`)
  if !s.contains '.' && (sl.startsWithLow "there are " || sl.startsWithLow "there is " ||
      sl.startsWithLow "the number of " || sl.startsWithLow "you control " ||
      sl.startsWithLow "you have " ||
      sl.startsWithLow "this permanent has " || sl.startsWithLow "this land has " ||
      sl.startsWithLow "this creature has " || sl.startsWithLow "this enchantment has " ||
      sl.startsWithLow "this artifact has " || sl.startsWithLow "this planeswalker has ") then
    if let some cond := parseCondition s then
      return some (.stateCondition cond, .perOccurrence, .unlimited, #[.battlefield])
  return none

private partial def splitTriggerDisjunctClauses (word : TriggerWord) (s : String) :
    Array (TriggerWord × String) :=
  match splitFirstCI? s " and whenever " with
  | some (lhs, rhs) =>
    #[(word, lhs)] ++ splitTriggerDisjunctClauses .whenever rhs
  | none =>
    match splitFirstCI? s " and when " with
    | some (lhs, rhs) =>
      #[(word, lhs)] ++ splitTriggerDisjunctClauses .when rhs
    | none =>
      match splitFirstCI? s " or whenever " with
      | some (lhs, rhs) =>
        #[(word, lhs)] ++ splitTriggerDisjunctClauses .whenever rhs
      | none =>
        match splitFirstCI? s " or when " with
        | some (lhs, rhs) =>
          #[(word, lhs)] ++ splitTriggerDisjunctClauses .when rhs
        | none =>
          match splitFirstCI? s " and at " with
          | some (lhs, rhs) =>
            #[(word, lhs)] ++ splitTriggerDisjunctClauses .at rhs
          | none => #[(word, s)]

private def predHasThisFold : ExprFold Bool := {
  shortCircuit := id
  onObjectPred := fun p acc => acc || match p with | .sameAs .this => true | _ => false
}

private def replaceOtherThisTr : ExprTransform := {
  onObjectPred := fun | .otherThan .this => .otherThan .triggerSubject | p => p
}

private def replaceItThisWithTriggerSubjectTr : ExprTransform := {
  onObjectExpr := fun | .this => .triggerSubject | o => o
  onObjectRef := fun | .this => .triggerSubject | r => r
}

private def canPrintManaSpent : ManaSpentPred → Bool
  | .fromTreasure | .fromSource | .ofColor _ | .byAnotherPlayer => true
  | _ => false

@[noinline] private def tryParseTriggerCommaSplit? (cardName : String) (word : TriggerWord)
    (trailingLimit : TriggerLimit) (eminenceZoneSuffix : Bool)
    (eventRaw afterComma : String) : Option (Array ParsedTriggerHeader) := Id.run do
  let mut firstTimeTap := false
  let mut loyaltyMin? : Option Nat := none
  let mut exactDmgAny? : Option Nat := none
  let mut dmgByPred? : Option ObjectPred := none
  let mut hasXCostBoth := false
  let mut packTacticsMinPow? : Option Int := none
  let mut withoutDying := false
  let mut nonManaOnly := false
  let mut sacrificedPermOnly := false
  let mut afterComma1 := afterComma
  if let some rest1 := dropPrefixCI? afterComma1 "if it's the first time that creature has become tapped this turn, " then
    firstTimeTap := true
    afterComma1 := rest1
  else if let some rest1 := (dropPrefixCI? afterComma1 "if it didn't die, ").orElse
      (fun _ => dropPrefixCI? afterComma1 "if they didn't die, ") then
    withoutDying := true
    afterComma1 := rest1
  else if let some rest1 := dropPrefixCI? afterComma1 "if you attacked with creatures with total power " then
    if let some (nStr, rest2) := splitFirstCI? rest1 " or greater this combat, " then
      if let some n := parseNatWord? nStr then
        packTacticsMinPow? := some (Int.ofNat n)
        afterComma1 := rest2
  else if let some rest1 := dropPrefixCI? afterComma1 "if that spell's mana cost or that ability's activation cost contains {x}, " then
    hasXCostBoth := true
    afterComma1 := rest1
  else if let some rest1 := dropPrefixCI? afterComma1 "if at least one permanent or player was dealt exactly " then
    if let some (nStr, rest2) := splitFirstCI? rest1 " of that damage, " then
      if let some n := parseNatWord? nStr then
        exactDmgAny? := some n
        afterComma1 := rest2
  else if let some rest1 := dropPrefixCI? afterComma1 "if that amount is " then
    if let some (nStr, rest2) := splitFirstCI? rest1 " or greater, " then
      if !(lower rest2).contains "otherwise," then
        if let some n := parseNatWord? nStr then
          loyaltyMin? := some n
          afterComma1 := rest2
  else if let some rest1 := dropPrefixCI? afterComma1 "if you removed " then
    if let some (nStr, rest2) := splitFirstCI? rest1 " or more loyalty counters to activate it, " then
      if let some n := parseNatWord? nStr then
        loyaltyMin? := some n
        afterComma1 := rest2
  else if let some rest1 := dropPrefixCI? afterComma1 "if it isn't a mana ability, " then
    nonManaOnly := true
    afterComma1 := rest1
  else if let some rest1 := dropPrefixCI? afterComma1 "if one or more permanents were sacrificed to activate it, " then
    sacrificedPermOnly := true
    afterComma1 := rest1
  else if let some rest1 := dropPrefixCI? afterComma1 "if any of that damage was dealt by " then
    if let some (byStr, rest2) := splitFirstCI? rest1 ", " then
      if let some np := parseNounPhrase byStr then
        dmgByPred? := some np.filter.pred
        afterComma1 := rest2

  let (interveningIf?, intervStartsWithIt, effectText) : Option Condition × Bool × String :=
    if let some ifRest := dropPrefixCI? afterComma1 "if " then
      let splitCondEff? : Option (String × String) :=
        match splitFirstCI? ifRest ", " with
        | some (c0, r0) =>
          if (lower c0).contains " named " then
            match splitFirstCI? r0 ", " with
            | some (nameTail, r1) =>
              let firstCharUpper := match nameTail.toList.head? with | some ch => ch.isUpper | none => false
              let startsWithThe := (lower nameTail).startsWith "the "
              let r1Lower := match r1.toList.head? with | some ch => ch.isLower | none => false
              if (firstCharUpper || startsWithThe) && r1Lower then some (c0 ++ ", " ++ nameTail, r1)
              else some (c0, r0)
            | none => some (c0, r0)
          else some (c0, r0)
        | none => none
      match splitCondEff? with
      | some (condStr, restEff) =>
        let immediateOtherwise :=
          match (lower restEff).splitOn ". " with
          | _ :: nxt :: nxt2 :: _ =>
            let nxtT := nxt.trimAscii.copy
            nxtT.startsWith "otherwise," ||
              (nxt2.trimAscii.copy.startsWith "otherwise," &&
                !nxtT.startsWith "if " && !nxtT.contains " if ")
          | _ :: nxt :: _ => nxt.trimAscii.copy.startsWith "otherwise,"
          | _ => false
        if immediateOtherwise then
          (none, false, afterComma1.trimAscii.copy)
        else
          let cLow := lower (cleanClause condStr)
          let mentionsSelf :=
            cLow.contains "this creature" || cLow.contains "this permanent" ||
            cLow.contains "this artifact" || cLow.contains "this enchantment" ||
            cLow.contains "this land" || cLow.contains "this planeswalker" ||
            (!cardName.isEmpty && (cLow.contains (lower cardName) ||
              ((cardName.splitOn ",").head?.any fun short =>
                let sl := lower short.trimAscii.copy
                !sl.isEmpty && cLow.contains sl)))
          let startsIt := (cLow.startsWith "it " || cLow.startsWith "its " || cLow.startsWith "it'") && !mentionsSelf
          -- Sharp-Eyed Rookie: when an intervening-if refers to BOTH `"its"`/`"it"` AND self (`"this creature"`),
          -- rewrite anaphoric `"its "` to `"that object's "` so `"its"` resolves to `.triggerSubject` rather than `.this`.
          let condStrEff :=
            if mentionsSelf && (cLow.startsWith "its " || cLow.contains " or its " || cLow.contains " and its ") then
              let s1 := if cLow.startsWith "its " then "that object's " ++ (condStr.drop 4).copy else condStr
              ((s1.replace " or its " " or that object's ").replace " and its " " and that object's ")
            else condStr
          let rec tryLaterComma (acc : String) (rem : String) (fuel : Nat) : Option Condition × Bool × String :=
            match fuel with
            | 0 => (none, false, afterComma1.trimAscii.copy)
            | fuel' + 1 =>
              match splitFirstCI? rem ", " with
              | some (mid, tail) =>
                let cand := acc ++ ", " ++ mid
                match parseStaticCondition? cand cardName with
                | some c => (some c, startsIt, tail.trimAscii.copy)
                | none => tryLaterComma cand tail fuel'
              | none => (none, false, afterComma1.trimAscii.copy)
          if (lower restEff).startsWith "control a " then
            tryLaterComma condStrEff restEff 16
          else
            match parseStaticCondition? condStrEff cardName with
            | some (.turnHistory (.nthResolutionThisTurn _))
            | some (.turnHistory .optionalOnceUnusedThisTurn)
            | some (.not (.turnHistory (.nthResolutionThisTurn _))) =>
              (none, false, afterComma1.trimAscii.copy)
            | some c => (some c, startsIt, restEff.trimAscii.copy)
            | none => tryLaterComma condStr restEff 16
      | none => (none, false, afterComma1.trimAscii.copy)
    else (none, false, afterComma1.trimAscii.copy)

  if effectText.isEmpty then return none

  let effLow := lower effectText
  let refinePat (p : TriggerPattern) : TriggerPattern :=
    let p1 :=
      if firstTimeTap then
        match p with
        | .becomesTapped subj d _ ck byP? => .becomesTapped subj d true ck byP?
        | other => other
      else p
    let p2 :=
      match exactDmgAny? with
      | some n =>
        match p1 with
        | .damageDealt src rec c nc d none ma eqT st? => .damageDealt src rec c nc d (some n) ma eqT st?
        | other => other
      | none => p1
    let p2 :=
      match dmgByPred? with
      | some sp =>
        match p2 with
        | .damageDealt .anyObject rec c nc d ea ma eqT st? => .damageDealt sp rec c nc d ea ma eqT st?
        | other => other
      | none => p2
    let p3 :=
      match loyaltyMin? with
      | some n =>
        match p2 with
        | .activateAbility act src (.loyalty _) hx po fz tg os sp => .activateAbility act src (.loyalty n) hx po fz tg os sp
        | other => other
      | none => p2
    let p3 :=
      if nonManaOnly then
        match p3 with
        | .activateAbility act src .any hx po fz tg os sp => .activateAbility act src .nonMana hx po fz tg os sp
        | other => other
      else p3
    let p3 :=
      if sacrificedPermOnly then
        match p3 with
        | .activateAbility act src k hx po fz tg os _ => .activateAbility act src k hx po fz tg os true
        | other => other
      else p3
    let p3 :=
      if withoutDying then
        match p3 with
        | .zoneChange subj fromZ .any v a c et => .zoneChange subj fromZ (.notIn .graveyard) v a c et
        | other => other
      else p3
    let p3 :=
      match packTacticsMinPow? with
      | some minP =>
        match p3 with
        | .attacks (.sameAs .this) tgt _ _ _ _ _ ft =>
          .attacks (.all #[.hasType .creature, .controlledBy .you]) tgt false 1 (some minP) true none ft
        | other => other
      | none => p3
    if hasXCostBoth then
      let rec setHasX : TriggerPattern → TriggerPattern
        | .castSpell c sp fz ms pr nth t mc dt _ nfz ost rt no otf => .castSpell c sp fz ms pr nth t mc dt true nfz ost rt no otf
        | .activateAbility a s k _ po fz tg os sp => .activateAbility a s k true po fz tg os sp
        | .or a b => .or (setHasX a) (setHasX b)
        | other => other
      setHasX p3
    else p3
  let peelWhile (ev : String) : String × Option Condition :=
    match splitFirstCI? ev " while " with
    | some (evPart, condStr) =>
      match parseStaticCondition? condStr cardName with
      | some c => (evPart, some c)
      | none => (ev, none)
    | none => (ev, none)

  let (eventCore, whileCond?) := peelWhile eventRaw
  let inferZones (baseZones : Array ZoneKind) : Array ZoneKind :=
    let zs :=
      if baseZones == #[.battlefield] &&
          (interveningIf? == some (.exists (.inZones .yourGraveyard (.sameAs .this))) ||
            (effLow.contains "from your graveyard" &&
              (effLow.contains "return this card" || effLow.contains s!"return {lower cardName}"))) then
        #[.graveyard]
      else if baseZones == #[.battlefield] &&
          (interveningIf? == some (.exists (.inZones .exile (.sameAs .this))) ||
            whileCond? == some (.exists (.inZones .exile (.sameAs .this)))) then
        #[.exile]
      else if baseZones == #[.battlefield] &&
          interveningIf? == some (.exists (.inZones { zones := #[.battlefield, .command], owner := .any } (.sameAs .this))) then
        #[.battlefield, .command]
      else baseZones
    if eminenceZoneSuffix && !zs.contains .command then zs.push .command else zs

  let refineInterv (pat : TriggerPattern) (cond? : Option Condition) : Option Condition :=
    match pat, cond? with
    | .zoneChange subjPred _ _ _ _ _ _, some c
    | .turnedFaceUp subjPred _, some c =>
      if subjPred != .sameAs .this then
        let c1 := if !predHasThisFold.foldObjectPred false subjPred then replaceOtherThisTr.mapCondition c else c
        let hasTrigSubj :=
          ({ onObjectExpr := fun e acc => acc || e == .triggerSubject
             onObjectRef := fun r acc => acc || r == .triggerSubject } : ExprFold Bool).foldCondition false c1
        some (if intervStartsWithIt && !hasTrigSubj then replaceItThisWithTriggerSubjectTr.mapCondition c1 else c1)
      else cond?
    | _, _ => cond?

  let foldManaSpent (pat : TriggerPattern) (cond? : Option Condition) : TriggerPattern × Option Condition :=
    match pat, cond? with
    | .castSpell caster sp fromZ? none prep nth? tgt? msc? dt? hx nfz ost rt no otf, some (.castPred (.manaSpentMatches ms .this)) =>
      if canPrintManaSpent ms then
        (.castSpell caster sp fromZ? (some ms) prep nth? tgt? msc? dt? hx nfz ost rt no otf, none)
      else (pat, cond?)
    | _, _ => (pat, cond?)

  if let some (basePat0, grouping0, patLimit, baseZones) := parseAtomicTriggerEvent? eventCore cardName then
    let grouping := if packTacticsMinPow?.isSome then .oncePerBatch else grouping0
    let (basePat, interv?) := foldManaSpent (refinePat basePat0) (refineInterv basePat0 interveningIf?)
    let pattern := match whileCond? with | some c => .whenCond basePat c | none => basePat
    let limit := if trailingLimit != .unlimited then trailingLimit else patLimit
    return some #[{ word, pattern, grouping, interveningIf? := interv?, activeZones := inferZones baseZones, limit, effectText }]

  if trailingLimit == .unlimited then
    -- Handle player-led disjunction with heterogeneous batch groupings (e.g. `"an opponent discards a card or mills one or more cards"`).
    for (pPfx, millSep) in #[
        ("an opponent ", " or mills "), ("any opponent ", " or mills "),
        ("a player ", " or mills "), ("you ", " or mill ")
      ] do
      if let some afterPfx := dropPrefixCI? eventCore pPfx then
        if let some (lhsV, rhsV) := splitFirstCI? afterPfx millSep then
          let verb2 := if millSep == " or mills " then "mills " else "mill "
          match parseAtomicTriggerEvent? (pPfx ++ lhsV) cardName,
                parseAtomicTriggerEvent? (pPfx ++ verb2 ++ rhsV) cardName with
          | some (p1, g1, l1, z1), some (p2, g2, l2, z2) =>
            let (bp1, iv1?) := foldManaSpent (refinePat p1) (refineInterv p1 interveningIf?)
            let (bp2, iv2?) := foldManaSpent (refinePat p2) (refineInterv p2 interveningIf?)
            let pat1 := match whileCond? with | some c => .whenCond bp1 c | none => bp1
            let pat2 := match whileCond? with | some c => .whenCond bp2 c | none => bp2
            return some #[
              { word, pattern := pat1, grouping := g1, interveningIf? := iv1?, activeZones := inferZones z1, limit := l1, effectText },
              { word, pattern := pat2, grouping := g2, interveningIf? := iv2?, activeZones := inferZones z2, limit := l2, effectText }
            ]
          | _, _ => pure ()
    let parts := splitTriggerDisjunctClauses word eventCore
    if parts.size >= 2 then
      let mut out : Array ParsedTriggerHeader := #[]
      let mut allOk := true
      let hasEnchantedPlayerCtx := (lower eventCore).contains "enchanted opponent" || (lower eventCore).contains "enchanted player"
      for (wPart, rawPart0) in parts do
        let rawPart :=
          if hasEnchantedPlayerCtx then
            match dropPrefixCI? rawPart0 "they " with
            | some rest => "enchanted player " ++ rest
            | none => rawPart0
          else rawPart0
        let (corePart, partWhile?) := peelWhile rawPart
        match parseAtomicTriggerEvent? corePart cardName with
        | none => allOk := false; break
        | some (basePat0, grouping, patLimit, baseZones) =>
          let (basePat, interv?) := foldManaSpent (refinePat basePat0) (refineInterv basePat0 interveningIf?)
          let pat1 := match partWhile? with | some c => .whenCond basePat c | none => basePat
          let pattern := match whileCond? with | some c => .whenCond pat1 c | none => pat1
          out := out.push {
            word := wPart
            pattern
            grouping
            interveningIf? := interv?
            activeZones := inferZones baseZones
            limit := patLimit
            effectText
          }
      if allOk && !out.isEmpty then
        return some out
  return none

/-- Stage-4 compositional trigger-clause parser (CR 603.1 / 603.2 / 603.4).
Splits `"When/Whenever/At <event> [while <cond>], [if <intervening-if>,] <effect> [limit]"`
into one or more `ParsedTriggerHeader`s. -/
def parseTriggerClauses (raw : String) (cardName : String := "") : Array ParsedTriggerHeader := Id.run do
  let cleaned0 := cleanClause (stripReminderText raw)
  if cleaned0.isEmpty then return #[]
  let cleaned := if cardName.contains ',' then replaceCardNameOutsideQuotes cleaned0 cardName "this permanent" else cleaned0

  let peelTrailingLimit (s : String) : String × TriggerLimit :=
    let slC := LowerSlice.of s
    if let some pre := slC.dropSuffixLow? " this ability triggers only once each turn." then
      (cleanClause pre, .onceEachTurn)
    else if let some pre := slC.dropSuffixLow? " this ability triggers only once each turn" then
      (cleanClause pre, .onceEachTurn)
    else if let some pre := slC.dropSuffixLow? " this ability triggers only twice each turn." then
      (cleanClause pre, .timesEachTurn 2)
    else if let some pre := slC.dropSuffixLow? " this ability triggers only twice each turn" then
      (cleanClause pre, .timesEachTurn 2)
    else if let some pre := slC.dropSuffixLow? " this ability triggers only once." then
      (cleanClause pre, .once)
    else if let some pre := slC.dropSuffixLow? " this ability triggers only once" then
      (cleanClause pre, .once)
    else if let some (pre, tail) := slC.splitLastLow? " this ability triggers only " false then
      let tClean := stripTrailingPeriod tail
      match dropSuffixCI? tClean " times each turn" with
      | some nStr =>
        match parseNatWord? nStr with
        | some n => (cleanClause pre, .timesEachTurn n)
        | none => (s, .unlimited)
      | none => (s, .unlimited)
    else if let some pre := slC.dropSuffixLow? " do this only once each turn." then
      (cleanClause pre, .optionalOnceEachTurn)
    else if let some pre := slC.dropSuffixLow? " do this only once each turn" then
      (cleanClause pre, .optionalOnceEachTurn)
    else
      (s, .unlimited)

  let (cleaned1, trailingLimit1) := peelTrailingLimit cleaned

  -- Strip trailing Eminence zone clause (`"This ability triggers only if <self> is in the command zone or on the battlefield."`)
  -- or CR 603.2 / 702.169c conditional trigger clause (`"This ability triggers only if <cond>."`).
  let (cleaned2, eminenceZoneSuffix, trailingTriggerCond?) : String × Bool × Option Condition :=
    match splitLastCI? cleaned1 " this ability triggers only if " with
    | some (pre, tail) =>
      let tLow := lower (cleanClause tail)
      if tLow.endsWith " is in the command zone or on the battlefield" then
        (cleanClause pre, true, none)
      else if pre.trimAscii.copy.endsWith "." then
        match parseStaticCondition? tail cardName with
        | some cond => (cleanClause pre, false, some cond)
        | none => (cleaned1, false, none)
      else (cleaned1, false, none)
    | none => (cleaned1, false, none)

  let (withoutLimit, trailingLimit2) := peelTrailingLimit cleaned2
  let trailingLimit := if trailingLimit1 != .unlimited then trailingLimit1 else trailingLimit2

  let slW := LowerSlice.of withoutLimit
  let (word, afterWord) : TriggerWord × String ←
    if let some r := slW.dropPrefixLow? "when " then (.when, r)
    else if let some r := slW.dropPrefixLow? "whenever " then (.whenever, r)
    else if let some r := slW.dropPrefixLow? "at " then (.at, r)
    else return #[]

  let commaSplits := splitAllCI afterWord ", "
  if commaSplits.isEmpty then return #[]

  for (eventRaw, afterComma) in commaSplits.reverse do
    if let some hdrs := tryParseTriggerCommaSplit? cardName word trailingLimit eminenceZoneSuffix eventRaw afterComma then
      return match trailingTriggerCond? with
        | some tc => hdrs.map fun hdr => { hdr with pattern := .whenCond hdr.pattern tc }
        | none => hdrs
  return #[]

/-- Single-header convenience wrapper around `parseTriggerClauses`. Returns `none`
when the line splits into multiple heterogeneous triggers. -/
def parseTriggerClause (raw : String) (cardName : String := "") : Option ParsedTriggerHeader :=
  match parseTriggerClauses raw cardName with
  | #[hdr] => some hdr
  | _ => none

end Mtg.Engine.Parser
