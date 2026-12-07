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

mutual

private partial def printPlayerFilter (ctx : PrintCtx) (pf : PlayerFilter) : String :=
  let base := renderPlayerRel pf.relation ctx.plural
  match pf.relation, pf.pred with
  | _, .any => base
  | .anyPlayer, .isDefendingPlayer => "defending player"
  | .anyPlayer, .isSeat _ | .anyPlayer, .thatPlayer => "that player"
  | .anyPlayer, .matchesExpr who => printPlayerExpr { ctx with capitalize := false } who
  | .opponent, .matchesExpr (.target _) => "target opponent"
  | _, p => s!"{base} who {printPlayerPred { ctx with capitalize := false } p}"

private partial def printPlayerPred (ctx : PrintCtx) : PlayerPred → String
  | .any => "is a player"
  | .all ps => String.intercalate " and " (ps.toList.map (printPlayerPred { ctx with capitalize := false }))
  | .anyOf ps => String.intercalate " or " (ps.toList.map (printPlayerPred { ctx with capitalize := false }))
  | .not p => s!"does not ({printPlayerPred { ctx with capitalize := false } p})"
  | .hasDesignation .citysBlessing => "has the city's blessing"
  | .hasDesignation .enduringStory => "has an enduring story"
  | .isMonarch => "is the monarch"
  | .isActivePlayer => "is the active player"
  | .isDefendingPlayer => "is the defending player"
  | .metric (.counterCount k) .eq (.const 0) => s!"doesn't have {k.countersPhrase 1}"
  | .metric (.counterCount k) .ge (.const 1) => s!"has {k.countersPhrase 1}"
  | .metric .speed .ge (.const 4) => "has max speed"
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
      | .spellsCastThisTurn => "number of spells cast this turn"
      | .cardsDrawnThisTurn => "number of cards drawn this turn"
      | .cardsDiscardedThisTurn => "number of cards discarded this turn"
      | .cardsMilledThisTurn => "number of cards milled this turn"
      | .otherSpellsManaValueThisTurn => "total mana value of other spells cast this turn"
      | .lifeGainedThisTurn => "life gained this turn"
      | .lifeLostThisTurn => "life lost this turn"
      | .unspentMana => "unspent mana"
      | .poisonCounters => "poison counters"
      | .opponentsCount => "number of opponents"
      | .dilemmasFacedThisTurn => "number of dilemmas faced this turn"
      | .spellsCastThisGame => "number of spells cast this game"
      | .extraTurnsBegunThisGame => "number of extra turns begun this game"
      | .opponentsAttackedThisTurn => "number of opponents attacked this turn"
      | .opponentsAttackedThisCombat => "number of opponents attacked this combat"
      | .speed => "speed"
      | .startingDeckSize => "starting deck size"
      | .counterCount k => s!"{k.oracleName} counters"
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
  | .matchesExpr who => s!"is {printPlayerExpr { ctx with capitalize := false } who}"

private partial def printPlayerExpr (ctx : PrintCtx) : PlayerExpr → String
  | .you => "you"
  | .activePlayer => "the active player"
  | .defendingPlayer => "the defending player"
  | .monarch => "the monarch"
  | .target _ => "target player"
  | .controllerOf obj => s!"{printObjectExpr { ctx with capitalize := false } obj}'s controller"
  | .ownerOf obj => s!"{printObjectExpr { ctx with capitalize := false } obj}'s owner"
  | .triggerPlayer .actor => "that player"
  | .triggerPlayer .caster => "that spell's controller"
  | .triggerPlayer .damagedPlayer => "that player"
  | .triggerPlayer .controllerOfSubject => "its controller"
  | .triggerPlayer .ownerOfSubject => "its owner"
  | .triggerPlayer .giftOpponent => "the chosen opponent"
  | .triggerPlayer .assistingPlayer => "that player"
  | .stepPlayers _ => "that player"
  | .stepSecondaryPlayers _ => "each player who didn't choose the lowest number"
  | .enchantedPlayer => "enchanted player"
  | .matching rel .any =>
    match rel with
    | .you => "you"
    | .opponent => "each opponent"
    | .teammate => "each teammate"
    | .anyPlayer => "each player"
  | .matching .opponent (.not (.matchesExpr (.triggerPlayer _))) =>
    "each other opponent"
  | .matching .anyPlayer (.not (.matchesExpr p)) =>
    s!"each player other than {printPlayerExpr { ctx with capitalize := false } p}"
  | .matching .opponent (.not (.matchesExpr p)) =>
    s!"each opponent other than {printPlayerExpr { ctx with capitalize := false } p}"
  | .matching rel pred =>
    let relS :=
      match rel with
      | .you => "you"
      | .opponent => "each opponent"
      | .teammate => "each teammate"
      | .anyPlayer => "each player"
    s!"{relS} who {printPlayerPred { ctx with capitalize := false } pred}"
  | .chosenBy .you (.exact 1) { relation := .opponent, pred := .any } =>
    "an opponent of your choice"
  | .chosenBy _ cnt filter =>
    s!"{renderCountRange cnt} chosen {printPlayerFilter { ctx with plural := true, capitalize := false } filter}"
  | .randomPlayer { relation := .opponent, pred := .any } => "a random opponent"
  | .randomPlayer { relation := .anyPlayer, pred := .any } => "a random player"
  | .randomPlayer filter => s!"a random {printPlayerFilter { ctx with capitalize := false } filter}"

private partial def printZoneSetSuffix (ctx : PrintCtx) (zs : ZoneSetSpec) : Option String :=
  if zs.zones == #[.battlefield] then none
  else if zs.zones == #[.stack] then some "on the stack"
  else if zs.zones == #[.exile] then some "in exile"
  else if zs.zones == #[.command] then some "in the command zone"
  else if zs.zones == #[.library, .hand, .graveyard, .exile, .command] then
    some "in any zone other than the battlefield or the stack"
  else if zs == ZoneSetSpec.allZones then
    some "in any zone"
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

private partial def printObjectPredParts (ctx : PrintCtx) (pred : ObjectPred)
    (zones : ZoneSetSpec) : String := Id.run do
  let rawAtoms : List ObjectPred :=
    match pred with
    | .all ps => ps.toList
    | single => [single]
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
  let typeIsHead := !hasCard && !hasPermCard && !hasSpell && !hasToken && isBf
  let mut preMods : List String := if hasModalSpell then ["modal"] else []
  let mut colorMods : List String := []
  let mut nonTypeMods : List String := []
  let mut superMods : List String := []
  let mut subtypeMods : List String := []
  let mut typeWords : List String := []
  let mut ctrlSuffix : List String := []
  let mut withClauses : List String := []
  let mut withoutClauses : List String := []
  let mut thatClauses : List String := []
  if isWorthy then
    preMods := preMods ++ ["worthy"]
    typeWords := typeWords ++ [if ctx.plural && typeIsHead then "creatures" else "creature"]
  for a in atoms do
    match a with
    | .otherThan .this =>
      preMods := preMods ++ [if ctx.plural then "other" else "another"]
    | .otherThan .attachedHost =>
      thatClauses := thatClauses ++ ["other than enchanted creature"]
    | .otherThan _ =>
      preMods := preMods ++ [if ctx.plural then "other" else "another"]
    | .tapped true => preMods := preMods ++ ["tapped"]
    | .tapped false => preMods := preMods ++ ["untapped"]
    | .combatRole .attacking => preMods := preMods ++ ["attacking"]
    | .combatRole .blocking => preMods := preMods ++ ["blocking"]
    | .combatRole .blocked => preMods := preMods ++ ["blocked"]
    | .combatRole .unblocked => preMods := preMods ++ ["unblocked"]
    | .combatRole .attackingAlone => thatClauses := thatClauses ++ ["that's attacking alone"]
    | .combatRole (.attackingPlayer who) =>
      thatClauses := thatClauses ++ [s!"attacking {printPlayerExpr { ctx with capitalize := false } who}"]
    | .combatRole (.blockingObject o) =>
      thatClauses := thatClauses ++ [s!"blocking {printObjectExpr { ctx with capitalize := false } o}"]
    | .isFaceDown true => preMods := preMods ++ ["face-down"]
    | .isFaceDown false => preMods := preMods ++ ["face-up"]
    | .isToken true => pure ()
    | .isToken false => preMods := preMods ++ ["nontoken"]
    | .isCommander => preMods := preMods ++ ["commander"]
    | .isCopy true => thatClauses := thatClauses ++ ["that's a copy"]
    | .isCopy false => thatClauses := thatClauses ++ ["that isn't a copy"]
    | .phasedOut true => thatClauses := thatClauses ++ ["that's phased out"]
    | .phasedOut false => pure ()
    | .hasColor (.literal c) => colorMods := colorMods ++ [c.englishName]
    | .hasColor .chosenOnSource | .hasColor (.fromStep _) =>
      thatClauses := thatClauses ++ ["of the chosen color"]
    | .hasColor .commanderIdentity => thatClauses := thatClauses ++ ["in your commander's color identity"]
    | .not (.hasColor (.literal c)) => colorMods := colorMods ++ [s!"non{c.englishName}"]
    | .colorCount .eq 0 => colorMods := colorMods ++ ["colorless"]
    | .colorCount .eq 1 => colorMods := colorMods ++ ["monocolored"]
    | .colorCount .ge 2 => colorMods := colorMods ++ ["multicolored"]
    | .colorCount op n =>
      thatClauses := thatClauses ++ [s!"with {renderCmpBound op (toString n)} colors"]
    | .hasSupertype s => superMods := superMods ++ [s.oracleWord]
    | .not (.hasSupertype s) => superMods := superMods ++ [s!"non{s.oracleWord}"]
    | .hasSubtype (.literal s) => subtypeMods := subtypeMods ++ [s.englishName]
    | .hasSubtype .chosenOnSource | .hasSubtype (.fromStep _) =>
      thatClauses := thatClauses ++ ["of the chosen type"]
    | .not (.hasSubtype (.literal s)) => subtypeMods := subtypeMods ++ [s!"non-{s.englishName}"]
    | .hasType t =>
      typeWords := typeWords ++ [if ctx.plural && typeIsHead then t.pluralName else t.oracleWord]
    | .not (.hasType t) => nonTypeMods := nonTypeMods ++ [s!"non{t.oracleWord}"]
    | .isKind .singleTargetSpell => withClauses := withClauses ++ ["a single target"]
    | .isKind .noAbilities => withClauses := withClauses ++ ["no abilities"]
    | .isKind .hasManaAbility => withClauses := withClauses ++ ["mana abilities"]
    | .isKind .ofChosenCardType => thatClauses := thatClauses ++ ["of the chosen type"]
    | .isKind _ => pure ()
    | .any ps =>
      if a == ObjectPred.historic then
        superMods := superMods ++ ["historic"]
      else if ps == #[.combatRole .attacking, .combatRole .blocking] then
        preMods := preMods ++ ["attacking or blocking"]
      else if let some (op1, rhs1) :=
          (match ps.toList with
           | [.stat .power op1 rhs1, .stat .toughness op2 rhs2] =>
             if op1 == op2 && rhs1 == rhs2 then some (op1, rhs1) else none
           | _ => none) then
        withClauses := withClauses ++
          [s!"power or toughness {renderCmpBound op1 (printValueExpr { ctx with capitalize := false } rhs1)}"]
      else if ps.all (fun | .hasType _ => true | _ => false) then
        let ws := ps.toList.filterMap (fun
          | .hasType t => some (if ctx.plural && typeIsHead then t.pluralName else t.oracleWord)
          | _ => none)
        typeWords := typeWords ++ [orJoin ws]
      else if ps.all (fun | .hasColor (.literal _) => true | _ => false) then
        let cs := ps.toList.filterMap (fun
          | .hasColor (.literal c) => some c.englishName
          | _ => none)
        colorMods := colorMods ++ [orJoin cs]
      else if ps.all (fun | .hasSubtype (.literal _) => true | _ => false) then
        let ss := ps.toList.filterMap (fun
          | .hasSubtype (.literal s) => some s.englishName
          | _ => none)
        subtypeMods := subtypeMods ++ [orJoin ss]
      else if ps.all (fun | .hasKeyword _ => true | _ => false) then
        let ks := ps.toList.filterMap (fun
          | .hasKeyword k => some k.oracleName
          | _ => none)
        withClauses := withClauses ++ [orJoin ks]
      else
        let mixedWord? : ObjectPred → Option String
          | .hasType t => some (if ctx.plural && typeIsHead then t.pluralName else t.oracleWord)
          | .hasSubtype (.literal s) => some (if ctx.plural && typeIsHead then s.pluralName else s.englishName)
          | .hasSupertype s => some s.oracleWord
          | .all #[.hasType t1, .hasType t2] =>
            some s!"{t1.oracleWord} {if ctx.plural && typeIsHead then t2.pluralName else t2.oracleWord}"
          | .all #[.hasSupertype s, .hasType t]
          | .all #[.hasType t, .hasSupertype s] =>
            some s!"{s.oracleWord} {if ctx.plural && typeIsHead then t.pluralName else t.oracleWord}"
          | .all #[.hasSupertype s, .hasSubtype (.literal sub)]
          | .all #[.hasSubtype (.literal sub), .hasSupertype s] =>
            some s!"{s.oracleWord} {if ctx.plural && typeIsHead then sub.pluralName else sub.englishName}"
          | .all #[.not (.hasType neg), .hasType t]
          | .all #[.hasType t, .not (.hasType neg)] =>
            some s!"non{neg.oracleWord} {if ctx.plural && typeIsHead then t.pluralName else t.oracleWord}"
          | .all #[.not (.hasSubtype (.literal s)), .hasType t]
          | .all #[.hasType t, .not (.hasSubtype (.literal s))] =>
            some s!"non-{s.englishName} {if ctx.plural && typeIsHead then t.pluralName else t.oracleWord}"
          | _ => none
        let mixedWords := ps.toList.filterMap mixedWord?
        if mixedWords.length == ps.size && !mixedWords.isEmpty then
          typeWords := typeWords ++ [orJoin mixedWords]
        else if typeWords.isEmpty && subtypeMods.isEmpty && !hasCard && !hasSpell && !hasPermCard && !hasToken then
          typeWords := typeWords ++
            [String.intercalate " or " (ps.toList.map (printObjectPredParts ctx · zones))]
        else
          thatClauses := thatClauses ++
            [String.intercalate " or " (ps.toList.map (printObjectPredParts ctx · zones))]
    | .controlledBy { relation := .you, pred := .any } =>
      ctrlSuffix := ctrlSuffix ++ ["you control"]
    | .controlledBy { relation := .opponent, pred := .any } =>
      ctrlSuffix := ctrlSuffix ++ ["an opponent controls"]
    | .controlledBy { relation := .teammate, pred := .any } =>
      ctrlSuffix := ctrlSuffix ++ ["a teammate controls"]
    | .controlledBy pf =>
      ctrlSuffix := ctrlSuffix ++ [s!"{printPlayerFilter { ctx with capitalize := false } pf} controls"]
    | .ownedBy { relation := .you, pred := .any } =>
      ctrlSuffix := ctrlSuffix ++ ["you own"]
    | .ownedBy { relation := .opponent, pred := .any } =>
      ctrlSuffix := ctrlSuffix ++ ["an opponent owns"]
    | .ownedBy pf =>
      ctrlSuffix := ctrlSuffix ++ [s!"{printPlayerFilter { ctx with capitalize := false } pf} owns"]
    | .not (.controlledBy { relation := .you, pred := .any }) =>
      ctrlSuffix := ctrlSuffix ++ ["you don't control"]
    | .not (.ownedBy { relation := .you, pred := .any }) =>
      if ctrlSuffix.contains "you control" then
        ctrlSuffix := ctrlSuffix ++ ["but don't own"]
      else
        thatClauses := thatClauses ++ ["you don't own"]
    | .hasKeyword kw => withClauses := withClauses ++ [kw.oracleName]
    | .not (.hasKeyword kw) => withoutClauses := withoutClauses ++ [kw.oracleName]
    | .stat k op rhs =>
      withClauses := withClauses ++
        [s!"{k.oracleWord} {renderCmpBound op (printValueExpr { ctx with capitalize := false } rhs)}"]
    | .statParity k .odd => withClauses := withClauses ++ [s!"odd {k.oracleWord}"]
    | .statParity k .even => withClauses := withClauses ++ [s!"even {k.oracleWord}"]
    | .statParity k .chosenOnSource | .statParity k (.fromStep _) =>
      withClauses := withClauses ++ [s!"{k.oracleWord} of the chosen quality"]
    | .counterCount (some k) .ge (.const 1) =>
      withClauses := withClauses ++ [s!"{k.countersPhrase 1} on it"]
    | .counterCount (some k) .eq (.const 0) =>
      withClauses := withClauses ++ [s!"no {k.oracleName} counters on it"]
    | .counterCount (some k) op rhs =>
      withClauses := withClauses ++
        [s!"{renderCmpBound op (printValueExpr { ctx with capitalize := false } rhs)} {k.oracleName} counters on it"]
    | .counterCount none .ge (.const 1) =>
      withClauses := withClauses ++ ["a counter on it"]
    | .counterCount none .eq (.const 0) =>
      withClauses := withClauses ++ ["no counters on it"]
    | .counterCount none op rhs =>
      withClauses := withClauses ++
        [s!"{renderCmpBound op (printValueExpr { ctx with capitalize := false } rhs)} counters on it"]
    | .named (.literal n) => thatClauses := thatClauses ++ [s!"named {n}"]
    | .named .chosenOnSource => thatClauses := thatClauses ++ ["with the chosen name"]
    | .hasDesignation .ringBearer => thatClauses := thatClauses ++ ["that's a Ring-bearer"]
    | .hasDesignation .goaded => preMods := preMods ++ ["goaded"]
    | .hasDesignation .prepared => preMods := preMods ++ ["prepared"]
    | .hasDesignation .harnessed => preMods := preMods ++ ["harnessed"]
    | .hasDesignation .saddled => preMods := preMods ++ ["saddled"]
    | .hasDesignation .solved => preMods := preMods ++ ["solved"]
    | .sameAs .this => thatClauses := thatClauses ++ [s!"that is {ctx.selfRef}"]
    | .sameAs (.stepVar _) => thatClauses := thatClauses ++ ["that is one of those objects"]
    | .sameAs _ => thatClauses := thatClauses ++ ["that is that object"]
    | .attachedTo host =>
      thatClauses := thatClauses ++ [s!"attached to {printObjectExpr { ctx with capitalize := false } host}"]
    | .attachedToPlayer { relation := .you, pred := .any } =>
      thatClauses := thatClauses ++ ["attached to you"]
    | .attachedToPlayer pf =>
      thatClauses := thatClauses ++ [s!"attached to {printPlayerFilter { ctx with capitalize := false } pf}"]
    | .hasAttachment f =>
      withClauses := withClauses ++ [s!"{printObjectFilter { ctx with capitalize := false } f} attached to it"]
    | .targets (.object o) =>
      thatClauses := thatClauses ++ [s!"that targets {printObjectExpr { ctx with capitalize := false } o}"]
    | .targets (.player p) =>
      thatClauses := thatClauses ++ [s!"that targets {printPlayerExpr { ctx with capitalize := false } p}"]
    | .targets (.either o p) =>
      thatClauses := thatClauses ++
        [s!"that targets {printObjectExpr { ctx with capitalize := false } o} or {printPlayerExpr { ctx with capitalize := false } p}"]
    | .shares ch o =>
      match ch with
      | .name =>
        let oS := printObjectExpr { ctx with capitalize := false } o
        let oWithArt :=
          match o with
          | .inZones .. => s!"{indefinite oS} {oS}"
          | _ => oS
        thatClauses := thatClauses ++ [s!"with the same name as {oWithArt}"]
      | _ =>
        let chS :=
          match ch with
          | .color => "a color"
          | .cardType => "a card type"
          | .creatureType => "a creature type"
          | .subtype => "a subtype"
          | .name => "a name"
        thatClauses := thatClauses ++ [s!"that shares {chS} with {printObjectExpr { ctx with capitalize := false } o}"]
    | .wasCast => thatClauses := thatClauses ++ ["that was cast"]
    | .castFrom z => thatClauses := thatClauses ++ [s!"that was cast from {renderZonePhrase z}"]
    | .not (.castFrom .hand) => thatClauses := thatClauses ++ ["that wasn't cast from your hand"]
    | .not (.castFrom z) => thatClauses := thatClauses ++ [s!"that wasn't cast from {renderZonePhrase z}"]
    | .not (.any #[.combatRole .attacking, .combatRole .blocking]) =>
      thatClauses := thatClauses ++ ["that isn't attacking or blocking"]
    | .history .enteredThisTurn => thatClauses := thatClauses ++ ["that entered this turn"]
    | .history (.enteredFrom z yourZ) =>
      let zS := if yourZ then s!"your {z.englishName}" else renderZonePhrase z
      thatClauses := thatClauses ++ [s!"that entered from {zS}"]
    | .history .attackedThisTurn => thatClauses := thatClauses ++ ["that attacked this turn"]
    | .history (.dealtDamageThisTurn combatOnly rec? thisTurnOnly) =>
      let dmg := if combatOnly then "combat damage" else "damage"
      let recS :=
        match rec? with
        | none | some .any => ""
        | some (.player pf) => s!" to {printPlayerFilter { ctx with capitalize := false } pf}"
        | some (.object f) => s!" to {printObjectFilter { ctx with capitalize := false } f}"
        | some (.playerOrObject pf f) =>
          s!" to {printPlayerFilter { ctx with capitalize := false } pf} or {printObjectFilter { ctx with capitalize := false } f}"
      let whenS := if thisTurnOnly then " this turn" else ""
      thatClauses := thatClauses ++ [s!"that dealt {dmg}{recS}{whenS}"]
    | .history .wasDealtDamageThisTurn =>
      thatClauses := thatClauses ++ ["that was dealt damage this turn"]
    | .history .wasDealtDamageByThisThisTurn =>
      thatClauses := thatClauses ++ [s!"dealt damage by {ctx.selfRef} this turn"]
    | .history (.receivedCounterThisTurn kind? byPlayer?) =>
      let kS := match kind? with
        | some k => s!"one or more {k.oracleName} counters"
        | none => "one or more counters"
      let whoS := match byPlayer? with
        | some { relation := .you, pred := .any } => "you've put"
        | some pf => s!"{printPlayerFilter { ctx with capitalize := false } pf} put"
        | none => "had"
      if byPlayer?.isSome then
        thatClauses := thatClauses ++ [s!"that {whoS} {kS} on this turn"]
      else
        thatClauses := thatClauses ++ [s!"that had {kS} put on it this turn"]
    | .history .putIntoGraveyardFromBattlefieldThisTurn =>
      thatClauses := thatClauses ++ ["that were put there from the battlefield this turn"]
    | .history .putIntoGraveyardFromAnywhereThisTurn =>
      thatClauses := thatClauses ++ ["that were put there from anywhere this turn"]
    | .history .putIntoGraveyardFromLibraryThisTurn =>
      thatClauses := thatClauses ++ ["that was put there from their library this turn"]
    | .history .drawnThisTurn =>
      thatClauses := thatClauses ++ ["drawn this turn"]
    | .chosenAnchorIs anchor =>
      thatClauses := thatClauses ++ [s!"whose chosen option is {anchor}"]
    | .not inner =>
      thatClauses := thatClauses ++ [s!"that isn't {printObjectPredParts ctx inner zones}"]
    | .all _ => pure ()
  let headNoun : List String :=
    if hasSpell then
      typeWords ++ [if ctx.plural then "spells" else "spell"]
    else if hasPermCard then
      typeWords ++ [if ctx.plural then "permanent cards" else "permanent card"]
    else if hasCard then
      typeWords ++ [if ctx.plural then "cards" else "card"]
    else if hasToken then
      typeWords ++ [if ctx.plural then "tokens" else "token"]
    else if !typeWords.isEmpty then
      if isStack then typeWords ++ [if ctx.plural then "spells" else "spell"]
      else if !isBf then typeWords ++ [if ctx.plural then "cards" else "card"]
      else typeWords
    else if !subtypeMods.isEmpty then
      if isStack then [if ctx.plural then "spells" else "spell"]
      else if !isBf then [if ctx.plural then "cards" else "card"]
      else []
    else if isStack then
      [if ctx.plural then "spells" else "spell"]
    else if isBf then
      [if ctx.plural then "permanents" else "permanent"]
    else
      [if ctx.plural then "cards" else "card"]
  let zoneSuffix :=
    match printZoneSetSuffix ctx zones with
    | some z => [z]
    | none => []
  let withSuffix :=
    if withClauses.isEmpty then []
    else ["with " ++ String.intercalate " and " withClauses]
  let withoutSuffix :=
    if withoutClauses.isEmpty then []
    else ["without " ++ String.intercalate " and " withoutClauses]
  let parts :=
    preMods ++ colorMods ++ nonTypeMods ++ superMods ++ subtypeMods ++ headNoun ++
      ctrlSuffix ++ zoneSuffix ++ withSuffix ++ withoutSuffix ++ thatClauses
  return String.intercalate " " (parts.filter (!·.isEmpty))

private partial def printObjectFilter (ctx : PrintCtx) (f : ObjectFilter) : String :=
  printObjectPredParts ctx f.pred f.zones

private partial def printObjectExpr (ctx : PrintCtx) : ObjectExpr → String
  | .this => ctx.selfRef
  | .target _ => "target"
  | .allTargets => "each target"
  | .attachedHost => "enchanted or equipped permanent"
  | .triggerSubject => "that object"
  | .targetsOf stackObj => s!"objects targeted by {printObjectExpr { ctx with capitalize := false } stackObj}"
  | .stepObjects _ => "those objects"
  | .linkedExile src => s!"cards exiled with {printObjectExpr { ctx with capitalize := false } src}"
  | .linkedObjects src => s!"objects linked with {printObjectExpr { ctx with capitalize := false } src}"
  | .costPaidObjects => "those exiled cards"
  | .inZones zs pred => printObjectPredParts ctx pred zs
  | .topOfLibrary owner cnt =>
    let whoS :=
      match owner with
      | .you => "your"
      | pe => s!"{printPlayerExpr { ctx with capitalize := false } pe}'s"
    match cnt with
    | .const 1 => s!"the top card of {whoS} library"
    | _ => s!"the top {printValueExpr { ctx with capitalize := false } cnt} cards of {whoS} library"
  | .extremum dir m among =>
    let adj := match dir with | .max => "greatest" | .min => "least"
    s!"{printObjectExpr { ctx with plural := false, capitalize := false } among} with the {adj} {m.oracleWord}"
  | .filter objs pred =>
    s!"{printObjectExpr { ctx with capitalize := false } objs} matching {printObjectPredParts { ctx with capitalize := false } pred .battlefield}"
  | .union es =>
    String.intercalate " and " (es.toList.map (printObjectExpr { ctx with capitalize := false }))
  | .diff a b =>
    s!"{printObjectExpr { ctx with capitalize := false } a} other than {printObjectExpr { ctx with capitalize := false } b}"

private partial def printValueExpr (ctx : PrintCtx) : ValueExpr → String
  | .const n => toString n
  | .chosenX => "X"
  | .eventAmount => "that amount"
  | .objectStat k obj =>
    s!"{printObjectExpr { ctx with plural := false, capitalize := false } obj}'s {k.oracleWord}"
  | .counterCount (some k) obj =>
    s!"the number of {k.oracleName} counters on {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .counterCount none obj =>
    s!"the number of counters on {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .aggregate .count _ objs =>
    s!"the number of {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .sum (.stat k) objs =>
    s!"the total {k.oracleWord} of {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .sum (.counterCount (some k)) objs =>
    s!"the total number of {k.oracleName} counters on {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .sum _ objs =>
    s!"the total among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .max (.stat k) objs =>
    s!"the greatest {k.oracleWord} among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .min (.stat k) objs =>
    s!"the least {k.oracleWord} among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .countDistinct (.stat k) objs =>
    s!"the number of different {k.pluralOracleWord} among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .countDistinct .name objs =>
    s!"the number of differently named {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .max _ objs =>
    s!"the greatest value among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .min _ objs =>
    s!"the least value among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .countDistinct _ objs =>
    s!"the number of different values among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .basicLandTypeCount objs =>
    s!"the number of basic land types among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .cardTypeCount objs =>
    s!"the number of card types among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .subtypeCount cat objs =>
    s!"the number of {cat.oraclePhrase} among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .colorCountAmong objs =>
    s!"the number of colors among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .playerMetric m who =>
    let isYou := who == .you
    let poss := if isYou then "your" else s!"{printPlayerExpr { ctx with capitalize := false } who}'s"
    let subj := if isYou then "you" else printPlayerExpr { ctx with capitalize := false } who
    match m with
    | .one => s!"the number of players matching {subj}"
    | .life => s!"{poss} life total"
    | .handSize => s!"the number of cards in {poss} hand"
    | .librarySize => s!"the number of cards in {poss} library"
    | .graveyardSize => s!"the number of cards in {poss} graveyard"
    | .landsPlayedThisTurn =>
      if isYou then "the number of lands you've played this turn"
      else s!"the number of lands {subj} played this turn"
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
    | .poisonCounters =>
      if isYou then "the number of poison counters you have"
      else s!"the number of poison counters {subj} has"
    | .opponentsCount =>
      if isYou then "the number of opponents you have"
      else s!"the number of opponents {subj} has"
    | .dilemmasFacedThisTurn =>
      if isYou then "the number of dilemmas you've faced this turn"
      else s!"the number of dilemmas {subj} faced this turn"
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
    | .speed =>
      if isYou then "your speed" else s!"{poss} speed"
    | .startingDeckSize =>
      if isYou then "the number of cards in your starting deck"
      else s!"the number of cards in {poss} starting deck"
    | .counterCount k =>
      if isYou then s!"the number of {k.oracleName} counters you have"
      else s!"the number of {k.oracleName} counters {subj} has"
  | .maxControlled who pred =>
    let whoS := printPlayerFilter { ctx with plural := false, capitalize := false } who
    let noun := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    s!"the greatest number of {noun} {whoS} controls"
  | .manaSymbols cols objs =>
    if cols.isColorless then
      s!"the number of mana symbols in the mana costs of {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
    else
      let colNames := String.intercalate " and " (cols.toList.map Color.englishName)
      s!"the number of {colNames} mana symbols in the mana costs of {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .manaSpent obj false =>
    s!"the amount of mana spent to cast {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .manaSpent obj true =>
    s!"the number of colors of mana spent to cast {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .castCount .kicked obj =>
    s!"the number of times {printObjectExpr { ctx with plural := false, capitalize := false } obj} was kicked"
  | .castCount .squad obj =>
    s!"the number of times {printObjectExpr { ctx with plural := false, capitalize := false } obj}'s squad cost was paid"
  | .castCount .replicate obj =>
    s!"the number of times {printObjectExpr { ctx with plural := false, capitalize := false } obj}'s replicate cost was paid"
  | .castCount .modesChosen obj =>
    s!"the number of times you chose a mode for {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .castCount .storm obj =>
    s!"the number of spells cast before {printObjectExpr { ctx with plural := false, capitalize := false } obj} this turn"
  | .stepMetric .movedCount _ => "the number of cards moved this way"
  | .stepMetric .createdCount _ => "the number of tokens created this way"
  | .stepMetric .damageDealt _ => "the amount of damage dealt this way"
  | .stepMetric .excessDamage _ => "the excess damage dealt this way"
  | .stepMetric .lifeChanged _ => "that much life"
  | .stepMetric .countersChanged _ => "the number of counters modified this way"
  | .stepMetric .sumPower _ => "the total power of creatures affected this way"
  | .stepMetric .chosenNumber _ => "the chosen number"
  | .stepMetric .dieResult _ => "the result"
  | .stepMetric .maxMovedPerPlayer _ => "the greatest number of cards a player discarded this way"
  | .stepMetric .oddCount _ => "the number of odd results"
  | .stepMetric .evenCount _ => "the number of even results"
  | .targetCount => "the number of targets"
  | .chosenNumberOnSource => "the chosen number"
  | .countSacrificedThisTurn who pred exclCost =>
    let whoS := if who == .you then "you've" else s!"{printPlayerExpr { ctx with capitalize := false } who} has"
    let predS := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    let oth := if exclCost then "other " else ""
    s!"the number of {oth}{predS} {whoS} sacrificed this turn"
  | .binary .mul (.const 2) x => s!"twice {printValueExpr { ctx with capitalize := false } x}"
  | .binary .divFloor x (.const 2) =>
    s!"half {printValueExpr { ctx with capitalize := false } x}, rounded down"
  | .binary .divCeil x (.const 2) =>
    s!"half {printValueExpr { ctx with capitalize := false } x}, rounded up"
  | .binary .add a b =>
    s!"{printValueExpr { ctx with capitalize := false } a} plus {printValueExpr { ctx with capitalize := false } b}"
  | .binary .sub a b =>
    s!"{printValueExpr { ctx with capitalize := false } a} minus {printValueExpr { ctx with capitalize := false } b}"
  | .binary .mul a b =>
    s!"{printValueExpr { ctx with capitalize := false } a} times {printValueExpr { ctx with capitalize := false } b}"
  | .binary .divFloor a b =>
    s!"{printValueExpr { ctx with capitalize := false } a} divided by {printValueExpr { ctx with capitalize := false } b}, rounded down"
  | .binary .divCeil a b =>
    s!"{printValueExpr { ctx with capitalize := false } a} divided by {printValueExpr { ctx with capitalize := false } b}, rounded up"
  | .binary .max a b =>
    s!"the greater of {printValueExpr { ctx with capitalize := false } a} and {printValueExpr { ctx with capitalize := false } b}"
  | .binary .min a b =>
    s!"the lesser of {printValueExpr { ctx with capitalize := false } a} and {printValueExpr { ctx with capitalize := false } b}"

end

instance : ToOracle PlayerFilter where toOracle ctx x := applyCap ctx (printPlayerFilter ctx x)
instance : ToOracle PlayerPred where toOracle ctx x := applyCap ctx (printPlayerPred ctx x)
instance : ToOracle PlayerExpr where toOracle ctx x := applyCap ctx (printPlayerExpr ctx x)
instance : ToOracle ObjectPred where
  toOracle ctx x := applyCap ctx (printObjectPredParts ctx x .battlefield)
instance : ToOracle ObjectFilter where toOracle ctx x := applyCap ctx (printObjectFilter ctx x)
instance : ToOracle ObjectExpr where toOracle ctx x := applyCap ctx (printObjectExpr ctx x)
instance : ToOracle ValueExpr where toOracle ctx x := applyCap ctx (printValueExpr ctx x)

instance : ToOracle LibraryPosSpec where
  toOracle ctx
    | .top => applyCap ctx "on top of its owner's library"
    | .bottom => applyCap ctx "on the bottom of its owner's library"
    | .bottomRandom => applyCap ctx "on the bottom of its owner's library in a random order"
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
  | .nthResolutionThisTurn 1 => "this is the first time this ability has resolved this turn"
  | .nthResolutionThisTurn 2 => "this is the second time this ability has resolved this turn"
  | .nthResolutionThisTurn 3 => "this is the third time this ability has resolved this turn"
  | .nthResolutionThisTurn n => s!"this is time {n} this ability has resolved this turn"
  | .optionalOnceUnusedThisTurn => "this optional effect hasn't been used this turn"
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
    | .permanentReturnedToHand pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      let toHand :=
        match who with
        | { relation := .you, pred := .any } => "your hand"
        | { relation := .anyPlayer, pred := .any } => "its owner's hand"
        | pf => s!"{printPlayerFilter { ctx with capitalize := false } pf}'s hand"
      s!"{indefinite noun} {noun} was returned to {toHand} from the battlefield {whenS}"
    | .attackedWith (.all #[]) 1 => s!"{whoS} attacked {whenS}"
    | .attackedWith pred 1 =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      s!"{whoS} attacked with {indefinite noun} {noun} {whenS}"
    | .attackedWith pred n =>
      let noun := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
      s!"{whoS} attacked with {englishNumber n} or more {noun} {whenS}"
    | .castSpell pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .stack
      s!"{whoS} cast {indefinite noun} {noun} {whenS}"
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
    | .dealtDamage true false => s!"{whoS} were dealt combat damage {whenS}"
    | .dealtDamage false true => s!"{whoS} were dealt noncombat damage {whenS}"
    | .dealtDamage _ _ => s!"{whoS} were dealt damage {whenS}"
    | .activatedLoyalty => s!"{whoS} activated a loyalty ability {whenS}"
    | .beheld sub => s!"{whoS} beheld {indefinite sub.englishName} {sub.englishName} {whenS}"
    | .proliferated => s!"{whoS} proliferated {whenS}"
    | .facedDilemma 1 => s!"{whoS} faced a dilemma {whenS}"
    | .facedDilemma n => s!"{whoS} faced {englishNumber n} or more dilemmas {whenS}"
    | .exerted pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      s!"{noun} was exerted {whenS}"

private def printCastPred : CastContextPred → String
  | .wasKicked _ => "this spell was kicked"
  | .giftPromised _ => "the gift was promised"
  | .impendingPaid _ => "its impending cost was paid"
  | .teamworkPaid _ => "its teamwork cost was paid"
  | .sneakPaid _ => "its sneak cost was paid"
  | .beamMeUpPaid _ => "its beam me up cost was paid"
  | .evokePaid _ => "its evoke cost was paid"
  | .castFrom z _ yourZ =>
    let zS := if yourZ then s!"your {z.englishName}" else renderZonePhrase z
    s!"this spell was cast from {zS}"
  | .castDuringYourMainPhase _ => "you cast this spell during your main phase"
  | .manaSpentMatches .fromTreasure _ => "mana from a Treasure was spent to cast this spell"
  | .manaSpentMatches .fromSource _ => "mana produced by this permanent was spent to cast this spell"
  | .manaSpentMatches (.ofColor c) _ =>
    s!"{c.englishName} mana was spent to cast this spell"
  | .manaSpentMatches (.amount op n) _ =>
    s!"{renderCmpBound op (toString n)} mana was spent to cast this spell"
  | .manaSpentMatches (.colorCount op n) _ =>
    s!"{renderCmpBound op (toString n)} colors of mana were spent to cast this spell"
  | .manaSpentMatches (.withRider .cantBeCountered) _ =>
    "uncounterable mana was spent to cast this spell"
  | .manaSpentMatches (.withRider .gainsHaste) _ =>
    "haste-granting mana was spent to cast this spell"
  | .manaSpentMatches (.withRider (.entersWithPlusOneCounters n)) _ =>
    s!"+{n}/+{n}-counter mana was spent to cast this spell"
  | .manaSpentMatches .byAnotherPlayer _ =>
    "another player spent mana to cast this spell"
  | .hasXInManaCost _ =>
    "this spell has {X} in its mana cost"

private partial def printCondition (ctx : PrintCtx) : Condition → String
  | .cmp .ge (.playerMetric .speed .you) (.const 4) => "you have max speed"
  | .cmp .ge (.playerMetric .startingDeckSize .you) (.const n) =>
    s!"you had {n.toNat} or more cards in your starting deck"
  | .cmp op a b =>
    s!"{printValueExpr { ctx with capitalize := false } a} is {renderCmpBound op (printValueExpr { ctx with capitalize := false } b)}"
  | .exists (.inZones zs pred) =>
    if zs == .yourGraveyard && pred == .sameAs .this then
      "this card is in your graveyard"
    else
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred zs
      s!"there is {indefinite noun} {noun}"
  | .exists objs =>
    s!"there is {printObjectExpr { ctx with plural := false, capitalize := false } objs}"
  | .forAll objs pred =>
    s!"every {printObjectExpr { ctx with plural := false, capitalize := false } objs} is {printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield}"
  | .allShare objs ch =>
    let chS :=
      match ch with
      | .color => "a color"
      | .cardType => "a card type"
      | .creatureType => "a creature type"
      | .subtype => "a subtype"
      | .name => "a name"
    s!"all {printObjectExpr { ctx with plural := true, capitalize := false } objs} share {chS}"
  | .playerPred .you (.hasDesignation .citysBlessing) => "you have the city's blessing"
  | .playerPred .you (.hasDesignation .enduringStory) => "you have an enduring story"
  | .playerPred .you .isMonarch => "you're the monarch"
  | .playerPred .you .isDefendingPlayer => "you're the defending player"
  | .playerPred (.matching .opponent (.controlsMoreThan .you pred)) .any =>
    let noun := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    s!"an opponent controls more {noun} than you"
  | .playerPred who pred =>
    s!"{printPlayerExpr { ctx with capitalize := false } who} {printPlayerPred { ctx with capitalize := false } pred}"
  | .castPred cp => printCastPred cp
  | .turnHistory hp => printEventHistory ctx hp
  | .stepSucceeded _ => "you do"
  | .duringStep s => s!"it's the {s.englishName}"
  | .duringPhase p => s!"it's the {p.englishName}"
  | .isYourTurn => "it's your turn"
  | .isNight => "it's night"
  | .all #[.exists .this, .forAll .this (.history (.enteredFrom z yourZ))] =>
    let zS := if yourZ then s!"your {z.englishName}" else renderZonePhrase z
    s!"it entered from {zS}"
  | .all #[.exists .this, .forAll .this (.hasDesignation .solved)] =>
    s!"{ctx.selfRef} is solved"
  | .all cs =>
    String.intercalate " and " (cs.toList.map (printCondition { ctx with capitalize := false }))
  | .any #[.all #[.exists .this, .forAll .this (.history (.enteredFrom z yourZ))],
           .castPred (.castFrom z2 .this yourZ2)] =>
    let zS1 := if yourZ then s!"your {z.englishName}" else renderZonePhrase z
    let zS2 := if yourZ2 then s!"your {z2.englishName}" else renderZonePhrase z2
    s!"it entered from {zS1} or was cast from {zS2}"
  | .any cs =>
    String.intercalate " or " (cs.toList.map (printCondition { ctx with capitalize := false }))
  | .not .isYourTurn => "it's not your turn"
  | .not .isNight => "it's day"
  | .not (.all #[.exists .this, .forAll .this (.hasDesignation .solved)]) =>
    s!"{ctx.selfRef} isn't solved"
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
      | .untilNextTurnOf .you => "until your next turn"
      | .untilNextTurnOf who =>
        s!"until {printPlayerExpr { ctx with capitalize := false } who}'s next turn"
      | .untilEndOfNextTurnOf .you => "until the end of your next turn"
      | .untilEndOfNextTurnOf who =>
        s!"until the end of {printPlayerExpr { ctx with capitalize := false } who}'s next turn"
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
      | .indefinite => "for the rest of the game"
      | .perpetual => "perpetually"
    applyCap ctx s

end Mtg.Engine
