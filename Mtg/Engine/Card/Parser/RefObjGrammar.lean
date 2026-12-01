import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprGrammar
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.CostKeywordGrammar
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.TokenEmblemGrammar

/-!
# Stage-4b-ii Discourse-Aware Object, Player, Destination, Value & Duration Grammar

Compositional sub-grammars shared across `InspectSearchGrammar`, `ContinuousModGrammar`,
`StaticGrammar`, `AtomicInstr/*`, and `InstructionGrammar`:
- `parseExprCountRange?` (`"any number of"`, `"up to N"`, `"a/an"`, `"N"`, `"X"`).
- `parsePlayerWithCtx`, `parsePossessivePlayerWithCtx`, `parseZoneSetWithCtx`,
  `parseObjWithCtx`, `parseRecipientWithCtx` (CR 115 / 608.2c).
- `parseDestZoneWithMods?`, `parseGrantPlayPermClause?` (CR 610.3).
- `parseDurOrDefault`, `LowerSlice`-backed `peelTrailingDuration`,
  discourse-aware `parseInstrCondition?` (delegating to unified `ExprGrammar.parseConditionWith`),
  `parseValueWithCtx`, and `parseDividedMaxTargets?` (CR 601.2d).
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### Dynamic Count Ranges -/

/-- Parse a dynamic `ExprCountRange` (`"any number of"`, `"up to N"`, `"a/an"`, `"N"`, `"X"`). -/
def parseExprCountRange? (raw : String) : Option (ExprCountRange × String) :=
  let sl := LowerSlice.ofClean raw
  if let some rest := sl.dropPrefixLow? "any number of " then
    some (.anyNumber, rest)
  else if let some rest := sl.dropPrefixLow? "up to " then
    let ws := splitWordsRaw rest
    if ws.size >= 2 then
      match parseCountVal? ws[0]! with
      | some v =>
        some (.upTo v, String.intercalate " " (ws.extract 1 ws.size).toList)
      | none =>
        -- Check multi-word value like `"the number of ..."` or `"that many"`
        let rSl := LowerSlice.of rest
        if let some rest2 := rSl.dropPrefixLow? "that many " then
          some (.upTo .eventAmount, rest2)
        else if let some rest2 := rSl.dropPrefixLow? "that much " then
          some (.upTo .eventAmount, rest2)
        else if let some (valStr, afterFrom) := rSl.splitFirstLow? " from " then
          (parseValueExpr valStr).map fun v => (.upTo v, "from " ++ afterFrom)
        else if let some (valStr, tailW) := rSl.splitLastLow? " " then
          (parseValueExpr valStr).map fun v => (.upTo v, tailW)
        else none
    else none
  else
    let ws := splitWordsRaw sl.orig
    if ws.size >= 2 then
      match parseCountVal? ws[0]! with
      | some v =>
        some (.exact v, String.intercalate " " (ws.extract 1 ws.size).toList)
      | none => none
    else none

/-! ### `DiscourseCtx`-Aware Object, Player & Recipient Resolution -/

/-- Parse a `PlayerExpr` with `DiscourseCtx` support (targets, anaphora, `"its controller"`,
`"its owner"`, `"that player"`, `"each opponent"`, `"each player"`, `"you"`, etc.). -/
partial def parsePlayerWithCtx (ctx : DiscourseCtx) (raw : String) : Option (PlayerExpr × DiscourseCtx) := Id.run do
  let sl := LowerSlice.ofClean raw
  let s := sl.orig
  let l := sl.low
  if l.isEmpty then return none
  if l == "you" || l == "your" then return some (.you, ctx)
  if l == "each opponent" || l == "each opponent's" || l == "your opponents" || l == "opponents" then
    return some (.opponents, ctx)
  if l == "each other opponent" || l == "each other opponent's" then
    let excl := ctx.triggerPlayerRole?.getD (.triggerPlayer .damagedPlayer)
    return some (.matching .opponent (.not (.matchesExpr excl)), ctx)
  if let some restOther := sl.dropPrefixLow? "each player other than " then
    if let some (p, ctx1) := parsePlayerWithCtx ctx restOther then
      return some (.matching .anyPlayer (.not (.matchesExpr p)), ctx1)
  if let some restOther := sl.dropPrefixLow? "each opponent other than " then
    if let some (p, ctx1) := parsePlayerWithCtx ctx restOther then
      return some (.matching .opponent (.not (.matchesExpr p)), ctx1)
  if l == "a random opponent" || l == "random opponent" then
    return some (.randomPlayer .opponent, ctx)
  if l == "a random player" || l == "random player" then
    return some (.randomPlayer .any, ctx)
  if let some randRest := sl.dropPrefixLow? "a random " then
    if let some pf := parsePlayerFilter? randRest then
      return some (.randomPlayer pf, ctx)
  if l == "each player" || l == "each player's" || l == "all players" || l == "players" then
    return some (.eachPlayer, ctx)
  if l == "an opponent" || l == "an opponent's" then
    return some (.matching .opponent .any, ctx)
  if l == "an opponent who is target player" || l == "an opponent who is target opponent" then
    let (idx, ctx') := ctx.pushTargetSlot { domain := .player .opponent }
    return some (.target idx, ctx')
  if l == "target player" || l == "target player's" ||
      l == "target opponent" || l == "target opponent's" ||
      l.contains "target player" || l.contains "target opponent" then
    -- Check if already targeting that exact player slot and phrased as possessive/repeated anaphor
    let cleanTarget :=
      if sl.endsWithLow "'s" then (s.dropEnd 2).trimAscii.copy else s
    if ctx.slots.size > 0 then
      if let some idx := ctx.lastTargetSlot? then
        if let some slot0 := ctx.slots[idx]? then
          match slot0.domain with
          | .player pf =>
            let wantOpp := l.contains "opponent"
            let slotIsOpp := pf.relation == .opponent
            if sl.endsWithLow "'s" && wantOpp == slotIsOpp then
              return some (.target idx, ctx)
          | _ => pure ()
    match parseTargetSlot cleanTarget with
    | some slot =>
      let (idx, ctx') := ctx.pushTargetSlot slot
      return some (.target idx, ctx')
    | none => pure ()
  if l == "target's controller" then
    return some (.controllerOf (.target (ctx.lastTargetSlot?.getD 0)), ctx)
  if l == "target's owner" then
    return some (.ownerOf (.target (ctx.lastTargetSlot?.getD 0)), ctx)
  if let some p := ctx.resolvePlayerAnaphor? s then
    return some (p, ctx)
  if let some p := parsePlayerExpr? s then
    return some (p, ctx)
  return none

/-- Parse a possessive player prefix (`"your"`, `"their"`, `"its controller's"`,
`"its owner's"`, `"that player's"`, `"target player's"`, `"target opponent's"`,
`"each opponent's"`, `"each player's"`). -/
def parsePossessivePlayerWithCtx (ctx : DiscourseCtx) (raw : String) :
    Option (PlayerExpr × DiscourseCtx) :=
  let sl := LowerSlice.ofClean raw
  let s := sl.orig
  let l := sl.low
  if l == "your" then some (.you, ctx)
  else if l == "their" then
    match ctx.lastPlayer? with
    | some p => some (p, ctx)
    | none =>
      if ctx.isTrigger then some (ctx.triggerPlayerRole?.getD (.triggerPlayer .actor), ctx)
      else some (.you, ctx)
  else if l == "its controller's" || l == "their controller's" then
    let obj := ctx.lastSubject?.getD (if ctx.isTrigger then .triggerSubject else .this)
    some (.controllerOf obj, ctx)
  else if l == "its owner's" || l == "their owner's" || l == "their owners'" then
    let obj := ctx.lastSubject?.getD (if ctx.isTrigger then .triggerSubject else .this)
    some (.ownerOf obj, ctx)
  else if l == "that player's" || l == "that opponent's" then
    match ctx.lastPlayer? with
    | some p => some (p, ctx)
    | none =>
      if ctx.isTrigger then some (ctx.triggerPlayerRole?.getD (.triggerPlayer .actor), ctx)
      else some (.opponents, ctx)
  else if sl.endsWithLow "'s" then
    if l.contains "target opponent" || l.contains "target player" then
      parsePlayerWithCtx ctx s
    else
      parsePlayerWithCtx ctx (s.dropEnd 2).trimAscii.copy
  else if sl.endsWithLow "'" then
    parsePlayerWithCtx ctx (s.dropEnd 1).trimAscii.copy
  else
    parsePlayerWithCtx ctx s

/-- Parse a `ZoneSetSpec` phrase like `"your graveyard"`, `"a graveyard"`, `"your hand"`,
`"the battlefield"`, `"your library and/or graveyard"`. -/
def parseZoneSetWithCtx (ctx : DiscourseCtx) (raw : String) : Option (ZoneSetSpec × DiscourseCtx) := Id.run do
  let sl := LowerSlice.ofClean raw
  let s := sl.orig
  let l := sl.low
  if l == "the battlefield" || l == "battlefield" then
    return some (.battlefield, ctx)
  if l == "your graveyard" then return some (.yourGraveyard, ctx)
  if l == "your hand" then return some (.yourHand, ctx)
  if l == "your library" then return some (.libraryOf .you, ctx)
  if l == "a graveyard" || l == "any graveyard" || l == "all graveyards" || l == "graveyards" then
    return some ({ zones := #[.graveyard], owner := .any }, ctx)
  if l == "exile" then return some ({ zones := #[.exile], owner := .any }, ctx)
  if l == "the stack" then return some ({ zones := #[.stack], owner := .any }, ctx)
  -- Compound `"<who> <z1> and/or <z2>"` (e.g., `"your hand and/or library"`, `"your library and/or graveyard"`)
  let (owner, rest, ctx') : ZoneOwnerSpec × String × DiscourseCtx :=
    if let some r := sl.dropPrefixLow? "your " then (.matching .you, r, ctx)
    else if let some r := sl.dropPrefixLow? "their " then
      let p := ctx.lastPlayer?.getD (if ctx.isTrigger then ctx.triggerPlayerRole?.getD (.triggerPlayer .actor) else .you)
      (.ofPlayer p, r, ctx)
    else if let some r := sl.dropPrefixLow? "that player's " then
      let p := ctx.lastPlayer?.getD (if ctx.isTrigger then ctx.triggerPlayerRole?.getD (.triggerPlayer .actor) else .you)
      (.ofPlayer p, r, ctx)
    else if let some r := sl.dropPrefixLow? "its controller's " then
      let obj := ctx.lastSubject?.getD (if ctx.isTrigger then .triggerSubject else .this)
      (.ofPlayer (.controllerOf obj), r, ctx)
    else if let some r := sl.dropPrefixLow? "its owner's " then
      let obj := ctx.lastSubject?.getD (if ctx.isTrigger then .triggerSubject else .this)
      (.ofPlayer (.ownerOf obj), r, ctx)
    else if let some r := sl.dropPrefixLow? "each opponent's " then
      (.ofPlayer .opponents, r, ctx)
    else if let some r := sl.dropPrefixLow? "each player's " then
      (.ofPlayer .eachPlayer, r, ctx)
    else if let some r := sl.dropPrefixLow? "an opponent's " then
      (.ofPlayer (.matching .opponent .any), r, ctx)
    else if let some r := sl.dropPrefixLow? "target player's " then
      let (p, c2) := (parsePossessivePlayerWithCtx ctx "target player's").getD (.target 0, ctx)
      (.ofPlayer p, r, c2)
    else if let some r := sl.dropPrefixLow? "target opponent's " then
      let (p, c2) := (parsePossessivePlayerWithCtx ctx "target opponent's").getD (.target 0, ctx)
      (.ofPlayer p, r, c2)
    else
      (.any, s, ctx)
  -- Parse zone list separated by `", "`, `" and/or "`, `" or "`, `" and "`
  let zParts :=
    rest.replace ", and/or " "|" |>.replace " and/or " "|" |>.replace ", " "|"
      |>.replace " or " "|" |>.replace " and " "|" |>.splitOn "|"
      |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
  let mut zs : Array ZoneKind := #[]
  for zp in zParts do
    let some zk := parseZoneKind? zp | return none
    if !zs.contains zk then zs := zs.push zk
  if zs.isEmpty then return none
  return some ({ zones := zs, owner }, ctx')

/-- Remap `PlayerExpr.target 0` inside a parsed noun-phrase filter to `PlayerExpr.target idx`
when allocating a target-player / target-opponent slot at index `idx > 0`. -/
private partial def remapPlayerTarget0 (idx : Nat) : PlayerExpr → PlayerExpr
  | .target 0 => .target idx
  | p => p

private partial def remapPlayerPredTarget0 (idx : Nat) : PlayerPred → PlayerPred
  | .matchesExpr p => .matchesExpr (remapPlayerTarget0 idx p)
  | .all ps => .all (ps.map (remapPlayerPredTarget0 idx))
  | .anyOf ps => .anyOf (ps.map (remapPlayerPredTarget0 idx))
  | .not p => .not (remapPlayerPredTarget0 idx p)
  | other => other

private partial def remapObjPredTarget0 (idx : Nat) : ObjectPred → ObjectPred
  | .controlledBy pf => .controlledBy { pf with pred := remapPlayerPredTarget0 idx pf.pred }
  | .ownedBy pf => .ownedBy { pf with pred := remapPlayerPredTarget0 idx pf.pred }
  | .all ps => .all (ps.map (remapObjPredTarget0 idx))
  | .any ps => .any (ps.map (remapObjPredTarget0 idx))
  | .not p => .not (remapObjPredTarget0 idx p)
  | other => other

private def remapZoneSetTarget0 (idx : Nat) (zs : ZoneSetSpec) : ZoneSetSpec :=
  match zs.owner with
  | .ofPlayer p => { zs with owner := .ofPlayer (remapPlayerTarget0 idx p) }
  | _ => zs

/-- Parse an `ObjectExpr` with `DiscourseCtx`:
- Self-references (`"this permanent"`, `"this creature"`, ...) -> `.this`
- Discourse anaphora (`"it"`, `"them"`, `"that creature"`, `"those cards"`, `"the cards exiled this way"`, `"equipped creature"`, `"enchanted creature"`)
- Target phrases (`"target ..."`, `"up to N target ..."`, `"another target ..."`, `"a second target ..."`, `"target <N>"`)
- Quantified / filtered sets (`"all creatures"`, `"each creature you control"`, `"creatures you control"`, `"creature you control"`, `"each opponent's creatures"`, `"cards in your graveyard"`, `"the exiled card(s)"`, `"cards exiled with this permanent"`, `"those cards matching <pred>"`). -/
partial def parseObjWithCtx (ctx : DiscourseCtx) (raw : String) :
    Option (ObjectExpr × DiscourseCtx) := Id.run do
  let sl := LowerSlice.ofClean raw
  let s := sl.orig
  let l := sl.low
  if l.isEmpty then return none
  -- Explicit self-from-zone (`"this card from your graveyard"`, `"this card from your hand"`)
  if l == "this card from your graveyard" || l == "this card from your hand" ||
      l == "this card in your graveyard" || l == "this permanent from your graveyard" then
    return some (.this, ctx)
  -- Set difference (`"<A> other than <B>"`, e.g. `"Wizard token you control other than those cards"`)
  if let some (aStr, bStr) := sl.splitFirstLow? " other than " then
    let bLow := lower bStr
    if bLow == "those cards" || bLow == "it" || bLow == "them" || bLow == "that token" || bLow == "that creature" then
      if let some (aObj, ctx1) := parseObjWithCtx ctx aStr then
        if let some (bObj, ctx2) := parseObjWithCtx ctx1 bStr then
          return some (.diff aObj bObj, ctx2)
  -- Explicit linked objects (`"the Borg assimilated with this Saga"`, `"objects linked with this permanent"`)
  if !l.contains " matching " &&
      (l.contains "assimilated with this" || sl.endsWithLow "assimilated with it" ||
       l == "objects linked with this permanent" || l == "objects linked with this" ||
       l == "objects linked with it") then
    return some (.linkedObjects .this, ctx)
  -- Explicit linked exile (`"a card exiled with this permanent"`, `"a creature card exiled with it"`, `"cards exiled with this permanent"`)
  if !l.contains " matching " && (l.contains "exiled with this" || sl.endsWithLow "exiled with it") then
    let pre? := (sl.splitFirstLow? " exiled with ").map Prod.fst
    match pre? with
    | some pre =>
      let pl := lower pre
      if pl == "a card" || pl == "cards" || pl == "the card" || pl == "the cards" || pl == "all cards" || pl == "card" then
        return some (.linkedExile .this, ctx)
      else if let some np := parseNounPhrase pre then
        let cleanedPred :=
          match np.filter.pred with
          | .all ps =>
            let kept := ps.filter (· != .isKind .card)
            match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
          | .isKind .card => .anyObject
          | p => p
        if cleanedPred == .anyObject then return some (.linkedExile .this, ctx)
        else return some (.filter (.linkedExile .this) cleanedPred, ctx)
      else return some (.linkedExile .this, ctx)
    | none => return some (.linkedExile .this, ctx)
  -- `"the top card of <who> library"` / `"the top <N> cards of <who> library"` (`Parley`, `Commander Spock`, `Reality Shift`)
  if let some topRest := sl.dropPrefixLow? "the top " then
    if !l.contains " matching " then
      if let some libStr := dropPrefixCI? topRest "card of " then
        let whoRaw := (dropSuffixCI? libStr " library").getD libStr
        if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
          return some (.topOfLibrary who (.const 1), ctx1)
      if let some (cntStr, libStr) := (splitFirstUnquotedCI? topRest " cards of ").orElse
          (fun _ => splitFirstUnquotedCI? topRest " card of ") then
        let cnt := if cntStr.isEmpty then .const 1 else (parseCountVal? cntStr).getD (.const 1)
        let whoRaw := (dropSuffixCI? libStr " library").getD libStr
        if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
          return some (.topOfLibrary who cnt, ctx1)
  -- `"your commander"` (`Command Beacon`)
  if l == "your commander" || l == "your commander from the command zone" then
    return some (.inZones { zones := #[.command], owner := .any } (.all #[.isCommander, .isKind .card, .ownedBy .you]), ctx)
  -- Bare `"target"` (canonical `Expr.toOracle` rendering of `.target 0`)
  if l == "target" then
    return some (.target (ctx.lastTargetSlot?.getD 0), ctx)
  -- Explicit 1-based target slot reference (`"target 2"` -> `.target 1`)
  if let some nStr := sl.dropPrefixLow? "target " then
    if !nStr.isEmpty && nStr.all Char.isDigit then
      if let some n := nStr.toNat? then
        if n >= 1 then
          return some (.target (n - 1), ctx)
  -- `"objects targeted by <obj> [matching <pred>]"` (`Storm, Windrider`)
  if let some tgtRest := sl.dropPrefixLow? "objects targeted by " then
    if let some (baseStr, predStr) := splitFirstUnquotedCI? tgtRest " matching " then
      let bLow := lower baseStr
      let baseObj? : Option ObjectExpr :=
        if DiscourseCtx.isSelfPhrase bLow then some .this
        else ctx.resolveObjectAnaphor? baseStr
      if let some baseObj := baseObj? then
        if let some np := parseNounPhrase predStr then
          return some (.filter (.targetsOf baseObj) np.filter.pred, ctx)
    else
      let baseObj? : Option ObjectExpr :=
        if DiscourseCtx.isSelfPhrase (lower tgtRest) then some .this
        else ctx.resolveObjectAnaphor? tgtRest
      if let some baseObj := baseObj? then
        return some (.targetsOf baseObj, ctx)
  -- `"the sacrificed creature"` / `"the exiled card(s) ..."` / `"each chosen <noun>"`
  if l == "the exiled card" && ctx.lastActionVar?.isNone && ctx.lastSubject?.isNone then
    return some (.linkedExile .this, ctx)
  if l == "all permanent cards exiled this way" || l == "permanent cards exiled this way" then
    return some (.filter (.stepObjects (ctx.lastActionVar?.getD ⟨0⟩)) (.isKind .permanentCard), ctx)
  if l == "the sacrificed creature" || l == "the sacrificed permanent" || l == "the sacrificed artifact" ||
      l == "the exiled cards that weren't cast this way" || l == "cards exiled this way" ||
      l == "all cards exiled this way" then
    return some (.stepObjects (ctx.lastActionVar?.getD ⟨0⟩), ctx)
  if l == "each chosen creature" || l == "each chosen permanent" || l == "those chosen cards" then
    let expr := ctx.lastSubject?.getD (if ctx.slots.size > 0 then .target (ctx.lastTargetSlot?.getD 0) else .allTargets)
    return some (expr, ctx)
  -- `"all creatures that aren't of the chosen type"` / `"creature that isn't of the chosen type"` (`Raise the Palisade`, `Kindred Judgment`)
  if l == "all creatures that aren't of the chosen type" || l == "creatures that aren't of the chosen type" ||
      l == "creature that isn't of the chosen type" || l == "creature that isn't permanent of the chosen type" ||
      l == "creature not (of the chosen type)" || l == "non-chosen-type creature" then
    let v := ctx.lastActionVar?.getD ⟨0⟩
    return some (.inZones .battlefield (.all #[.hasType .creature, .not (.hasSubtype (.fromStep v))]), ctx)
  -- `"<np> except for <exclNp>"` (`Ajani Unrelenting`: `"each creature except for tokens you control"`)
  if let some (npStr, excStr) := sl.splitFirstLow? " except for " then
    match parseNounPhrase npStr, parseNounPhrase excStr with
    | some np, some excNp =>
      return some (.inZones np.filter.zones (.all #[np.filter.pred, .not excNp.filter.pred]), ctx)
    | _, _ => pure ()
  -- `"<base> matching <pred>"` (`"those cards matching ..."`, `"this permanent matching ..."`, `"a card exiled with this permanent matching ..."`, `"the top card of your library matching ..."`, etc.)
  if let some (baseStr, predStr) := sl.splitFirstLow? " matching " then
    let bLow := lower baseStr
    let baseObj? : Option ObjectExpr :=
      if bLow == "those cards" || bLow == "those objects" then
        some (match ctx.lastActionVar? with | some v => .stepObjects v | none => ctx.lastSubject?.getD .triggerSubject)
      else if bLow == "a card exiled with this permanent" || bLow == "cards exiled with this permanent" then
        some (.linkedExile .this)
      else if DiscourseCtx.isSelfPhrase bLow then some .this
      else if bLow == "target" then some (.target (ctx.lastTargetSlot?.getD 0))
      else if bLow.startsWith "the top " then (parseObjWithCtx ctx baseStr).map Prod.fst
      else ctx.resolveObjectAnaphor? baseStr
    if let some baseObj := baseObj? then
      if let some np := parseNounPhrase predStr then
        let pred0 :=
          match ctx.lastActionVar? with
          | some v =>
            let rec rebindStepVar : ObjectPred → ObjectPred
              | .sameAs (.stepVar _) => .sameAs (.stepVar v)
              | .all ps => .all (ps.map rebindStepVar)
              | .any ps => .any (ps.map rebindStepVar)
              | .not p => .not (rebindStepVar p)
              | p => p
            rebindStepVar np.filter.pred
          | none => np.filter.pred
        let pred' :=
          match ctx.lastPlayer? with
          | some lp =>
            let rec substThatOwner : ObjectPred → ObjectPred
              | .ownedBy { relation := .anyPlayer, pred := .thatPlayer } => .ownedBy (.ofExpr lp)
              | .all ps => .all (ps.map substThatOwner)
              | .any ps => .any (ps.map substThatOwner)
              | .not p => .not (substThatOwner p)
              | p => p
            substThatOwner pred0
          | none => pred0
        return some (.filter baseObj pred', ctx)
  -- `"<np> other than those cards/objects"` (`Command the Stage`) — skip target phrases (`Secret Invasion`)
  if !l.contains "target " then
    if let some (npStr, exclStr) := sl.splitLastLow? " other than " then
      if let some exclObj := ctx.resolveObjectAnaphor? exclStr then
        let exclRef : ObjectRef :=
          match exclObj with
          | .this => .this
          | .stepObjects v => .stepVar v
          | .triggerSubject => .triggerSubject
          | .attachedHost => .attachedHost
          | .target i => .target i
          | _ => .this
        if let some np := parseNounPhrase npStr then
          return some (.inZones np.filter.zones (.all #[np.filter.pred, .otherThan exclRef]), ctx)
  -- `"for each opponent, up to one target creature that player controls"` (`Hapatra`, `Celebrate the Mountain-king`)
  if sl.startsWithLow "for each opponent, " || sl.startsWithLow "for each player, " then
    if let some slot := parseTargetSlot s then
      let (_, ctx1) := ctx.pushTargetSlot slot
      return some (.allTargets, ctx1)
  -- Union `"<self/anaph> and <target/anaph>"` (`U.S.S. Defiant`: `"it and up to one target creature you control"`, `Kang`: `"this permanent and that creature"`)
  if let some (lhsU, rhsU) := sl.splitFirstLow? " and " then
    let lhsLow := lower lhsU
    let rhsLow := lower rhsU
    let lhsIsSelfOrAnaph :=
      DiscourseCtx.isSelfPhrase lhsLow || lhsLow == "it" || lhsLow == "that creature" ||
      lhsLow == "that permanent" || lhsLow == "target"
    let rhsIsObjUnion :=
      rhsLow.contains "target " || rhsLow == "that creature" || rhsLow == "that permanent" ||
      rhsLow == "it" || DiscourseCtx.isSelfPhrase rhsLow
    if lhsIsSelfOrAnaph && rhsIsObjUnion then
      let lhsObj? : Option ObjectExpr :=
        if DiscourseCtx.isSelfPhrase lhsLow then some .this
        else if lhsLow == "it" && ctx.lastSubject?.isNone then some .this
        else ctx.resolveObjectAnaphor? lhsU
      if let some aObj := lhsObj? then
        if let some (bObj, ctx1) := parseObjWithCtx ctx rhsU then
          return some (.union #[aObj, bObj], ctx1)
  -- Check `"all <X>"` / `"each <X>"` / `"other <X>"` vs anaphora vs targets
  if let some anaph := ctx.resolveObjectAnaphor? s then
    return some (anaph, ctx)
  -- Target phrase (`"target ..."`, `"up to N target ..."`, `"another target ..."`, `"a second target ..."`, `"any number of target ..."`, `"each of one or two target ..."`)
  if l.contains "target " || sl.endsWithLow " targets" then
    let sNoEach := (sl.dropPrefixLow? "each of ").getD s
    let (isSecond, slotStr) :=
      match dropPrefixCI? sNoEach "a second " with
      | some r => (true, r)
      | none =>
        match dropPrefixCI? sNoEach "second " with
        | some r => (true, r)
        | none => (false, sNoEach)
    if let some slot0 := parseTargetSlot slotStr then
      let (slot, spellOtherDistinct) : TargetSlot × Bool :=
        if ctx.isSpell && ctx.slots.size > 0 then
          match slot0.domain with
          | .object zs (.all ps) =>
            if ps.contains (.otherThan .this) then
              let kept := ps.filter (· != .otherThan .this)
              let pred' := match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
              ({ slot0 with domain := .object zs pred' }, true)
            else (slot0, false)
          | _ => (slot0, false)
        else (slot0, false)
      let (idx, ctx1) := ctx.pushTargetSlot slot
      let ctx2 :=
        if (isSecond || spellOtherDistinct) && idx > 0 then
          { ctx1 with crossConstraints := ctx1.crossConstraints.push { slots := #[idx - 1, idx], relation := .distinct } }
        else ctx1
      let expr : ObjectExpr :=
        match slot.count with
        | .exact 1 | .upTo 1 => .target idx
        | _ => .allTargets
      return some (expr, ctx2)
  -- Simple object expressions (`"enchanted creature"`, `"equipped creature"`, `"attacking creatures"`, etc.)
  if let some oe := parseSimpleObjectExpr? s then
    return some (oe, ctx)
  -- Noun phrase -> `.inZones np.filter.zones np.filter.pred`
  if let some np := parseNounPhrase s then
    if !np.isTarget then
      let zs0 :=
        match np.filter.zones.owner, ctx.lastPlayer? with
        | .ofPlayer (.triggerPlayer .actor), some lp => { np.filter.zones with owner := .ofPlayer lp }
        | .matching { relation := .anyPlayer, pred := .thatPlayer }, some (.stepPlayers v) =>
          { np.filter.zones with owner := .ofPlayer (.stepPlayers v) }
        | .ofPlayer (.triggerPlayer .actor), none =>
          match ctx.triggerPlayerRole? with
          | some tp => { np.filter.zones with owner := .ofPlayer tp }
          | none => np.filter.zones
        | _, _ => np.filter.zones
      let mentionsTargetPlayer :=
        l.contains "target player controls" || l.contains "target opponent controls" ||
        l.contains "target player's " || l.contains "target opponent's "
      if mentionsTargetPlayer then
        let pf := if l.contains "target opponent" then PlayerFilter.opponent else PlayerFilter.any
        let (idx, c1) := ctx.pushTargetSlot { domain := .player pf }
        let c2 := { c1 with lastPlayer? := some (.target idx) }
        let zs' := if idx > 0 then remapZoneSetTarget0 idx zs0 else zs0
        let pred' := if idx > 0 then remapObjPredTarget0 idx np.filter.pred else np.filter.pred
        return some (.inZones zs' pred', c2)
      let pred0 :=
        if ctx.isSpell then
          match ctx.lastTargetSlot? with
          | some slot =>
            let rec replaceOtherThis : ObjectPred → ObjectPred
              | .otherThan .this => .otherThan (.target slot)
              | .all ps => .all (ps.map replaceOtherThis)
              | .any ps => .any (ps.map replaceOtherThis)
              | .not p => .not (replaceOtherThis p)
              | p => p
            replaceOtherThis np.filter.pred
          | none =>
            match ctx.lastActionVar? with
            | some v =>
              let rec replaceOtherThisStep : ObjectPred → ObjectPred
                | .otherThan .this => .otherThan (.stepVar v)
                | .all ps => .all (ps.map replaceOtherThisStep)
                | .any ps => .any (ps.map replaceOtherThisStep)
                | .not p => .not (replaceOtherThisStep p)
                | p => p
              replaceOtherThisStep np.filter.pred
            | none => np.filter.pred
        else np.filter.pred
      return some (.inZones zs0 pred0, ctx)
  return none

/-- Parse a damage recipient (`"any target"`, `"any other target"`, `"each opponent"`,
`"each creature"`, `"each creature and each player"`, `"target ..."`, `"it"`, etc.). -/
def parseRecipientWithCtx (ctx : DiscourseCtx) (raw : String) :
    Option (RecipientExpr × DiscourseCtx) := Id.run do
  let sl := LowerSlice.ofClean raw
  let s := sl.orig
  let l := sl.low
  if l.isEmpty then return none
  if l == "any target" then
    let (idx, ctx') := ctx.pushTargetSlot { domain := .anyTarget }
    return some (.targetSlot idx, ctx')
  if l == "any other target" then
    let (idx, ctx') := ctx.pushTargetSlot { domain := .anyTarget .any }
    return some (.targetSlot idx, ctx')
  if l == "each creature and each player" then
    return some (.both (.inZones .battlefield (.hasType .creature)) .eachPlayer, ctx)
  if l == "each creature and each opponent" then
    return some (.both (.inZones .battlefield (.hasType .creature)) .opponents, ctx)
  if l == "each other creature and each player" then
    return some (.both (.inZones .battlefield (.all #[.hasType .creature, .otherThan .this])) .eachPlayer, ctx)
  if l == "each other creature and each opponent" then
    return some (.both (.inZones .battlefield (.all #[.hasType .creature, .otherThan .this])) .opponents, ctx)
  if l == "each creature you don't control and each opponent" then
    return some (.both (.inZones .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)])) .opponents, ctx)
  if l == "each opponent and each planeswalker they control" then
    return some (.both (.inZones .battlefield (.all #[.hasType .planeswalker, .controlledBy .opponent])) .opponents, ctx)
  -- Compound `"<target1> and <target2>"` (e.g., `"up to one target creature or planeswalker and target player"`)
  if let some (lhs, rhs) := sl.splitFirstLow? " and " then
    let lhsLow := lower lhs
    let rhsLow := lower rhs
    if lhsLow.contains "target " && rhsLow.contains "target " then
      match parseTargetSlot lhs, parseTargetSlot rhs with
      | some s1, some s2 =>
        let (_, ctx1) := ctx.pushTargetSlot s1
        let (_, ctx2) := ctx1.pushTargetSlot s2
        return some (.allTargets, ctx2)
      | _, _ => pure ()
    -- Compound `"<objs> and <players>"` (non-targeted)
    if !lhsLow.contains "target " && !rhsLow.contains "target " then
      match parseObjWithCtx ctx lhs, parsePlayerWithCtx ctx rhs with
      | some (oe, c1), some (pe, c2) =>
        let _ := c1
        return some (.both oe pe, c2)
      | _, _ =>
        match parsePlayerWithCtx ctx lhs, parseObjWithCtx ctx rhs with
        | some (pe, _), some (oe, c2) => return some (.both oe pe, c2)
        | _, _ => pure ()
  -- Single target slot (`"target creature"`, `"target player"`, `"up to two targets"`, `"target creature or planeswalker"`, etc.)
  if l.contains "target " || sl.endsWithLow " target" || sl.endsWithLow " targets" then
    if let some slot := parseTargetSlot s then
      let (idx, ctx') := ctx.pushTargetSlot slot
      match slot.domain, slot.count with
      | .player _, .exact 1 | .player _, .upTo 1 => return some (.players (.target idx), ctx')
      | _, .exact 1 | _, .upTo 1 => return some (.targetSlot idx, ctx')
      | _, _ => return some (.allTargets, ctx')
  -- Player recipient (`"you"`, `"each opponent"`, `"each player"`, `"its controller"`, `"that player"`, ...)
  if let some (pe, ctx') := parsePlayerWithCtx ctx s then
    return some (.players pe, ctx')
  -- Object recipient (`"each creature"`, `"each attacking creature"`, `"it"`, `"this creature"`, ...)
  if let some (oe, ctx') := parseObjWithCtx ctx s then
    match oe with
    | .target idx => return some (.targetSlot idx, ctx')
    | _ => return some (.objects oe, ctx')
  return none

/-! ### `DestZoneSpec`, `MoveMods`, `MoveChoiceSpec` & `GrantPlayPermSpec` Parsers -/

/-- Parse a destination-zone phrase and trailing entry/move modifiers
(`"onto the battlefield [under your/its owner's/its controller's control] [tapped] [and attacking] [transformed] [with N <k> counter(s) on it] [with haste] [with no abilities] [as <type> in addition to its other types] [as a Food token]"`,
`"into your hand"`, `"to its owner's hand"`, `"into exile [linked to this permanent]"`,
`"on top of your library"`, `"on the bottom of its owner's library [in a random order]"`, etc.). -/
def parseDestZoneWithMods? (ctx : DiscourseCtx) (raw : String) :
    Option (DestZoneSpec × MoveMods × DiscourseCtx) := Id.run do
  let mut s := cleanClause raw
  let mut mods : MoveMods := {}
  let mut ctx' := ctx

  -- Iteratively peel trailing entry/move modifiers
  let mut progress := true
  while progress do
    progress := false
    let sl := LowerSlice.of s
    if let some b := (sl.dropSuffixLow? ", then shuffle").orElse (fun _ => sl.dropSuffixLow? " then shuffle") then
      mods := { mods with shuffleAfter := true }; s := b; progress := true
    else if let some b := sl.dropSuffixLow? " with no abilities" then
      mods := { mods with enterLoseAllAbilities := true }; s := b; progress := true
    else if let some (b, predefStr) := sl.splitLastLow? " as a " then
      if let some pw := dropSuffixCI? predefStr " token" then
        if let some pt := parsePredefinedTokenWord? pw then
          mods := { mods with enterAsPredefined? := some pt }; s := b; progress := true
    else if let some (b, tyModStr) := sl.splitLastLow? " as " then
      if let some core := dropSuffixCI? tyModStr " in addition to its other types" then
        let core := ((dropPrefixCI? core "a ").orElse fun _ => dropPrefixCI? core "an ") |>.getD core
        let mut tys : Array CardType := #[]
        let mut subs : Array CardSubtype := #[]
        let mut ok := true
        for w in splitWordsRaw core do
          if let some t := CardType.ofOracle? (lower w) then tys := tys.push t
          else if let some sb := CardSubtype.ofOracle? w then subs := subs.push sb
          else ok := false
        if ok && (!tys.isEmpty || !subs.isEmpty) then
          mods := { mods with enterTypeMod? := some { mode := .add, types := tys, subtypes := subs } }
          s := b; progress := true
    else if let some (lhsIf, ifPredPart) := sl.splitLastLow? " on it if it's " then
      if let some np := parseNounPhrase ifPredPart then
        let mut cursor := lhsIf
        let mut suffixAcc := ""
        while !progress do
          match splitLastUnquotedCI? cursor " with " with
          | none => break
          | some (b, tail) =>
            let ctrPart0 := if suffixAcc.isEmpty then tail else tail ++ " with " ++ suffixAcc
            let ctrClean := ctrPart0.replace " additional " " "
            let parsedIfCtr? : Option (CounterKind × ValueExpr) :=
              (parseCounterSpec? ctrClean).orElse fun _ => Id.run do
                let cNoWord := ((dropSuffixCI? ctrClean " counters").orElse fun _ => dropSuffixCI? ctrClean " counter") |>.getD ""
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
                          return some (k, v)
                return none
            if let some (k, v) := parsedIfCtr? then
              mods := { mods with enterCountersIf := #[(np.filter.pred, k, v)] ++ mods.enterCountersIf }
              s := b; progress := true
            else
              cursor := b
              suffixAcc := ctrPart0
    else if let some (b, after) := sl.splitLastLow? " with " then
      if !progress then
        let ctrClean0 :=
          (dropSuffixCI? after " on it").orElse (fun _ =>
          (dropSuffixCI? after " on them").orElse (fun _ => some after)) |>.getD after
        let ctrClean := ctrClean0.replace " additional " " "
        if let some (k, v) := parseCounterSpec? ctrClean then
          mods := { mods with enterCounters := mods.enterCounters.push (k, v) }
          s := b; progress := true
        else if let some kws := parseKeywordList? ctrClean0 then
          mods := { mods with enterKeywords := mods.enterKeywords ++ kws }
          s := b; progress := true
    else if let some b := (sl.dropSuffixLow? " tapped and attacking").orElse (fun _ => sl.dropSuffixLow? ", tapped and attacking") then
      mods := { mods with tapped := true, attacking := true }; s := b; progress := true
    else if let some b := (sl.dropSuffixLow? " tapped").orElse (fun _ => sl.dropSuffixLow? ", tapped") then
      mods := { mods with tapped := true }; s := b; progress := true
    else if let some b := (sl.dropSuffixLow? " attacking").orElse (fun _ => sl.dropSuffixLow? ", attacking") then
      mods := { mods with attacking := true }; s := b; progress := true
    else if let some b := sl.dropSuffixLow? " transformed" then
      mods := { mods with mayTransformOnEnter := true }; s := b; progress := true
    else if let some b := sl.dropSuffixLow? " face down" then
      mods := { mods with enterFaceDown := true }; s := b; progress := true
    else if let some b := sl.dropSuffixLow? " goaded" then
      mods := { mods with goaded := true }; s := b; progress := true
    else if let some b := sl.dropSuffixLow? " assimilated" then
      mods := { mods with assimilateOnEnter := true }; s := b; progress := true
    else if let some b := sl.dropSuffixLow? " linked to this permanent" then
      mods := { mods with linkToSource := true }; s := b; progress := true
    if !progress then
      if let some (b, hostStr) := sl.splitLastLow? " attached to " then
        if let some (hostObj, c2) := parseObjWithCtx ctx' hostStr then
          mods := { mods with attachTo? := some hostObj }; ctx' := c2; s := b; progress := true

  let sl := LowerSlice.of s
  let low := sl.low
  -- Battlefield (also handling `"to/onto the battlefield tapped [and attacking] under ... control"`)
  if low == "onto the battlefield" || low == "to the battlefield" then
    return some (.battlefield .controller, mods, ctx')
  if let some (ctrlRest, midTap, midAtk) :=
      ((sl.dropPrefixLow? "onto the battlefield tapped and attacking under ").map (·, true, true)).orElse fun _ =>
      ((sl.dropPrefixLow? "to the battlefield tapped and attacking under ").map (·, true, true)).orElse fun _ =>
      ((sl.dropPrefixLow? "onto the battlefield tapped under ").map (·, true, false)).orElse fun _ =>
      ((sl.dropPrefixLow? "to the battlefield tapped under ").map (·, true, false)).orElse fun _ =>
      ((sl.dropPrefixLow? "onto the battlefield under ").map (·, false, false)).orElse fun _ =>
      ((sl.dropPrefixLow? "to the battlefield under ").map (·, false, false)) then
    mods := { mods with tapped := mods.tapped || midTap, attacking := mods.attacking || midAtk }
    let ctrlCore := (dropSuffixCI? ctrlRest " control").getD ctrlRest
    let cl := lower ctrlCore
    if cl == "your" then
      return some (.battlefield .controller, mods, ctx')
    else if cl == "its owner's" || cl == "their owners'" || cl == "their owner's" then
      return some (.battlefield .owner, mods, ctx')
    else if cl == "its controller's" || cl == "their controllers'" || cl == "their controller's" then
      let obj := ctx'.lastSubject?.getD (if ctx'.isTrigger then .triggerSubject else .this)
      return some (.battlefield (.player (.controllerOf obj)), mods, ctx')
    else if let some (p, c2) := parsePossessivePlayerWithCtx ctx' ctrlCore then
      return some (.battlefield (.player p), mods, c2)
    return some (.battlefield .controller, mods, ctx')

  -- Hand
  if low == "into your hand" || low == "to your hand" then
    return some (.hand .controller, mods, ctx')
  if low == "to its owner's hand" || low == "into its owner's hand" ||
      low == "to their owners' hands" || low == "into their owners' hands" ||
      low == "to their owner's hand" then
    return some (.hand .owner, mods, ctx')
  if let some hRest := (sl.dropPrefixLow? "into ").orElse (fun _ => sl.dropPrefixLow? "to ") then
    if let some whoStr := (dropSuffixCI? hRest " hand").orElse (fun _ => dropSuffixCI? hRest " hands") then
      if let some (p, c2) := parsePossessivePlayerWithCtx ctx' whoStr then
        return some (.hand (.player p), mods, c2)

  -- Graveyard / Exile
  if low == "into your graveyard" || low == "into its owner's graveyard" ||
      low == "into their owners' graveyards" || low == "to your graveyard" ||
      low == "into a graveyard" || low == "into the graveyard" || low == "into their graveyard" then
    return some (.graveyard, mods, ctx')
  if low == "into exile" || low == "to exile" || low == "exile" then
    return some (.exile, mods, ctx')

  -- Library (top / bottom / bottom random / offset / shuffle)
  if low.contains "library" || low == "on top" ||
      sl.startsWithLow "second from the top" || sl.startsWithLow "third from the top" then
    if low == "on top" then
      return some (.library .owner .top false, mods, ctx')
    let whose : DestOwnerSpec :=
      if low.contains "your library" || low.contains "its owner's library" ||
          low.contains "their owners' libraries" || low.contains "their owner's library" ||
          low.contains "their library" then .owner
      else .owner
    let orBot := low.contains "or on the bottom" || low.contains "or bottom"
    if low.contains "second from the top" then
      return some (.library whose (.fromTop (.const 1)) orBot, mods, ctx')
    if low.contains "third from the top" then
      return some (.library whose (.fromTop (.const 2)) orBot, mods, ctx')
    if low.contains "top or bottom" || (low.contains "on top" && orBot) then
      return some (.library whose .top true, mods, ctx')
    if sl.startsWithLow "on top of " || sl.startsWithLow "to the top of " then
      return some (.library whose .top false, mods, ctx')
    if sl.startsWithLow "on the bottom of " || sl.startsWithLow "to the bottom of " then
      let pos : LibraryPosSpec :=
        if low.contains "random order" then .bottomRandom else .bottom
      return some (.library whose pos false, mods, ctx')
    if sl.startsWithLow "into " && low.contains "library" then
      return some (.library whose .shuffledIn false, mods, ctx')

  return none

/-- Parse a `GrantPlayPermSpec` (`"[Until ...,] You may cast/play [up to N of] <objs> [now] [until end of turn / until the end of your next turn / for as long as it/this permanent remains exiled] [without paying its/their mana cost(s)], [and mana of any type can be spent to cast it/them]"). -/
def parseGrantPlayPermClause? (ctx : DiscourseCtx) (raw : String) :
    Option (ObjectExpr × GrantPlayPermSpec × DiscourseCtx) := Id.run do
  let mut s := cleanClause raw
  let mut anyColor := false
  let mut free := false
  let mut castNow := false
  let mut allowLands := false
  let mut asFlashback := false
  let mut payLife := false
  let mut copyAndCast := false
  let mut exileOnResolve := false
  let mut dur : DurationExpr := .untilEndOfTurn
  let mut maxCasts? : Option Nat := none
  let mut maxTotalMv? : Option ValueExpr := none
  let mut cond? : Option Condition := none
  let mut filter? : Option ObjectPred := none
  let mut beneficiary? : Option PlayerExpr := none
  let mut extraGenericCost : Nat := 0
  let mut ctxWork := ctx

  -- Peel `" (with flashback)"` / `" with flashback"`
  if let some b := (dropSuffixCI? s " (with flashback)").orElse (fun _ => dropSuffixCI? s " with flashback") then
    asFlashback := true; s := b

  -- Peel leading duration (`"Until the end of your next turn, you may play ..."`, `"For as long as they remain exiled, ..."`)
  let mut hasDur := false
  let slLead := LowerSlice.of s
  if let some r := slLead.dropPrefixLow? "until the end of your next turn, " then
    dur := .untilEndOfNextTurnOf .you; hasDur := true; s := r
  else if let some r := slLead.dropPrefixLow? "until your next turn, " then
    dur := .untilNextTurnOf .you; hasDur := true; s := r
  else if let some r := slLead.dropPrefixLow? "until end of turn, " then
    dur := .untilEndOfTurn; hasDur := true; s := r
  else if let some r := (slLead.dropPrefixLow? "for as long as it remains exiled, ").orElse
      (fun _ => (slLead.dropPrefixLow? "for as long as they remain exiled, ").orElse
        (fun _ => (slLead.dropPrefixLow? "for as long as that card remains exiled, ").orElse
          (fun _ => slLead.dropPrefixLow? "for as long as this permanent remains exiled, "))) then
    dur := .whileInZone .this .exile; hasDur := true; s := r

  -- Peel `", and mana of any type can be spent to cast ..."`
  if let some (b, _) := (splitFirstUnquotedCI? s ", and mana of any type can be spent").orElse
      (fun _ => splitFirstUnquotedCI? s " and mana of any type can be spent") then
    anyColor := true
    s := b

  -- Peel `"by paying life equal to their mana value rather than paying their mana cost"` (`Inside Information`)
  if let some (b, _) := (splitFirstUnquotedCI? s " by paying life equal to ").orElse
      (fun _ => splitFirstUnquotedCI? s " paying life equal to ") then
    payLife := true; s := b

  -- Peel trailing `" if that spell's/its mana value is equal to or less than <V>"` (`Commander Spock`)
  -- or `" if <cond>"` (`Flameshape`: `"you may play them if you control a Wizard"`)
  if let some (b, cStr) := splitLastUnquotedCI? s " if " then
    let cSl := LowerSlice.of cStr
    let mvTail? : Option String :=
      (cSl.dropPrefixLow? "that spell's mana value is equal to or less than ").orElse fun _ =>
      (cSl.dropPrefixLow? "that spell's mana value is less than or equal to ").orElse fun _ =>
      (cSl.dropPrefixLow? "its mana value is equal to or less than ").orElse fun _ =>
      cSl.dropPrefixLow? "its mana value is less than or equal to "
    if let some mvStr := mvTail? then
      if let some mv := parseValueExpr mvStr then
        maxTotalMv? := some mv; s := b
    else if let some c := parseCondition cStr then
      cond? := some c; s := b

  -- Peel `"without paying its/their mana cost(s)"`
  for sfx in #[
    " without paying its mana cost",
    " without paying their mana costs",
    " without paying their mana cost"
  ] do
    if let some b := dropSuffixCI? s sfx then
      free := true; s := b
    else if let some (a, b) := splitFirstUnquotedCI? s sfx then
      free := true; s := (a ++ " " ++ b).trimAscii.copy

  -- Peel trailing duration clauses
  let slTrail := LowerSlice.of s
  if let some b := slTrail.dropSuffixLow? " until the end of your next turn" then
    dur := .untilEndOfNextTurnOf .you; hasDur := true; s := b
  else if let some b := slTrail.dropSuffixLow? " until your next turn" then
    dur := .untilNextTurnOf .you; hasDur := true; s := b
  else if let some b := (slTrail.dropSuffixLow? " until end of turn").orElse
      (fun _ => slTrail.dropSuffixLow? " this turn") then
    dur := .untilEndOfTurn; hasDur := true; s := b
  else if let some b := (slTrail.dropSuffixLow? " for the rest of the game").orElse
      (fun _ => (slTrail.dropSuffixLow? " for as long as it remains exiled").orElse
        (fun _ => (slTrail.dropSuffixLow? " for as long as they remain exiled").orElse
          (fun _ => (slTrail.dropSuffixLow? " for as long as that card remains exiled").orElse
            (fun _ => slTrail.dropSuffixLow? " for as long as this permanent remains exiled")))) then
    dur := if slTrail.low.contains "for the rest of the game" then .indefinite else .whileInZone .this .exile
    hasDur := true
    s := b
  else if let some b := slTrail.dropSuffixLow? " now" then
    castNow := true; s := b

  if let some b := dropSuffixCI? s " now" then
    castNow := true; s := b

  -- Peel `"<who> may play "` / `"<who> may cast "` (including `"you may play/cast"`)
  let mut objRaw := ""
  let slMay := LowerSlice.of s
  if let some r := slMay.dropPrefixLow? "you may play " then
    allowLands := true; objRaw := r
  else if let some r := slMay.dropPrefixLow? "you may cast " then
    objRaw := r
  else if let some (whoStr, r) := slMay.splitFirstLow? " may play " then
    if let some (who, c1) := parsePlayerWithCtx ctxWork whoStr then
      allowLands := true; objRaw := r; ctxWork := { c1 with lastPlayer? := if who != .you then some who else c1.lastPlayer? }
      if who != .you then beneficiary? := some who
    else return none
  else if let some (whoStr, r) := slMay.splitFirstLow? " may cast " then
    if let some (who, c1) := parsePlayerWithCtx ctxWork whoStr then
      objRaw := r; ctxWork := { c1 with lastPlayer? := if who != .you then some who else c1.lastPlayer? }
      if who != .you then beneficiary? := some who
    else return none
  else
    return none

  -- Peel `"up to N of "` / `"up to N spells "` / `"any number of spells "`
  if let some upRest := dropPrefixCI? objRaw "up to " then
    let uws := splitWordsRaw upRest
    if uws.size >= 3 && (lower uws[1]! == "of" || lower uws[1]! == "spells" || lower uws[1]! == "spell") then
      if let some n := parseNatWord? uws[0]! then
        maxCasts? := some n
        objRaw := String.intercalate " " (uws.extract 2 uws.size).toList
  else if let some anyRest := dropPrefixCI? objRaw "any number of " then
    objRaw := anyRest

  -- Peel `"<pred> [with total mana value <V> or less] from among <objs>"`
  if let some fromAmong := dropPrefixCI? objRaw "from among " then
    objRaw := fromAmong
  else if let some (predPart0, fromAmong) := splitFirstUnquotedCI? objRaw " from among " then
    let pLow0 := lower predPart0
    if (pLow0.startsWith "a " || pLow0.startsWith "an ") && maxCasts?.isNone then
      maxCasts? := some 1
    let mut predPart := predPart0
    if let some (b, mvPart) := splitFirstUnquotedCI? predPart " with total mana value " then
      let mvStr := (dropSuffixCI? mvPart " or less").getD mvPart
      if let some mv := parseValueExpr mvStr then
        maxTotalMv? := some mv; predPart := b
    let pCore := ((dropSuffixCI? predPart " spells").orElse fun _ =>
      (dropSuffixCI? predPart " spell").orElse fun _ =>
      (dropSuffixCI? predPart " cards").orElse fun _ =>
      dropSuffixCI? predPart " card") |>.getD predPart
    if !pCore.isEmpty && lower pCore != "spells" && lower pCore != "spell" then
      if let some np := parseNounPhrase pCore then
        filter? := some np.filter.pred
    objRaw := fromAmong

  -- Peel `"with total mana value <V> or less"` / `"with mana value less than or equal to <V>"`
  if let some (b, mvPart) := splitFirstUnquotedCI? objRaw " with total mana value " then
    let mvStr := (dropSuffixCI? mvPart " or less").getD mvPart
    let mvLow := lower mvStr
    let mvVal? : Option ValueExpr :=
      if mvLow == "that much" || mvLow == "that damage" then some .eventAmount
      else parseValueExpr mvStr
    if let some mv := mvVal? then
      maxTotalMv? := some mv
      objRaw := b
  else if let some (b, mvPart) := splitFirstUnquotedCI? objRaw " with mana value less than or equal to " then
    let mvLow := lower mvPart
    let mvVal? : Option ValueExpr :=
      if mvLow == "that damage" || mvLow == "that much" then some .eventAmount
      else parseValueExpr mvPart
    if let some mv := mvVal? then
      maxTotalMv? := some mv
      objRaw := b

  -- Normalize `"<type> spell from your graveyard"` -> `"<type> card in your graveyard"` (`Bilbo`)
  -- and `"a spell from their/your hand"` -> `"card in their/your hand"` (`Cmdr. Troi`)
  if let some pre := dropSuffixCI? objRaw " spell from your graveyard" then
    objRaw := pre ++ " card in your graveyard"
    castNow := true
  if lower objRaw == "a spell from their hand" then
    maxCasts? := maxCasts?.orElse (fun _ => some 1)
    let handOwner := beneficiary?.getD (ctxWork.lastPlayer?.getD .you)
    return some (.inZones (.handOf handOwner) .anyObject, {
      duration := dur, landsAllowed := allowLands, freeCast := free, anyManaColor := anyColor
      payLifeInsteadOfMana := payLife, copyAndCast, asFlashback, castNow := true
      exileOnResolveInstead := exileOnResolve, maxCasts?, maxTotalManaValue? := maxTotalMv?
      condition? := cond?, filter?, extraGenericCost, beneficiary?
    }, ctxWork)
  if lower objRaw == "a spell from your hand" then
    maxCasts? := maxCasts?.orElse (fun _ => some 1)
    return some (.inZones .yourHand .anyObject, {
      duration := dur, landsAllowed := allowLands, freeCast := free, anyManaColor := anyColor
      payLifeInsteadOfMana := payLife, copyAndCast, asFlashback, castNow := true
      exileOnResolveInstead := exileOnResolve, maxCasts?, maxTotalManaValue? := maxTotalMv?
      condition? := cond?, filter?, extraGenericCost, beneficiary?
    }, ctxWork)
  if let some handWhoRaw := dropPrefixCI? objRaw "card in " then
    if let some whoRaw := dropSuffixCI? handWhoRaw " hand" then
      if let some (handOwner, cH) := parsePossessivePlayerWithCtx ctxWork whoRaw then
        return some (.inZones (.handOf handOwner) .anyObject, {
          duration := dur, landsAllowed := allowLands, freeCast := free, anyManaColor := anyColor
          payLifeInsteadOfMana := payLife, copyAndCast, asFlashback, castNow := !hasDur && !asFlashback && !copyAndCast
          exileOnResolveInstead := exileOnResolve, maxCasts?, maxTotalManaValue? := maxTotalMv?
          condition? := cond?, filter?, extraGenericCost, beneficiary?
        }, cH)

  -- Resolve object expression
  let lObj := lower objRaw
  if lObj == "the copies" || lObj == "those copies" then
    copyAndCast := true
  if !hasDur && !asFlashback && !copyAndCast then
    castNow := true
  if lObj == "a card that player milled this way" || lObj == "a card that player exiled this way" ||
      lObj == "a card they milled this way" || lObj == "a card they exiled this way" then
    maxCasts? := maxCasts?.orElse (fun _ => some 1)
    let v := ctxWork.lastActionVar?.getD ⟨0⟩
    let ownerP := ctxWork.lastPlayer?.getD (.triggerPlayer .actor)
    let filtObj : ObjectExpr := .filter (.stepObjects v) (.ownedBy (.ofExpr ownerP))
    return some (filtObj, {
      duration := dur
      landsAllowed := allowLands
      freeCast := free
      anyManaColor := anyColor
      payLifeInsteadOfMana := payLife
      copyAndCast := copyAndCast
      asFlashback := asFlashback
      castNow := castNow
      exileOnResolveInstead := exileOnResolve
      maxCasts? := maxCasts?
      maxTotalManaValue? := maxTotalMv?
      condition? := cond?
      filter? := filter?
      extraGenericCost := extraGenericCost
      beneficiary? := beneficiary?
    }, ctxWork)
  let some (obj0, ctx') :=
    (match parseObjWithCtx ctxWork objRaw with
    | some res => some res
    | none =>
      if lObj == "the copy" || lObj == "that copy" || lObj == "the copies" || lObj == "those copies" ||
          lObj == "cards exiled this way" || lObj == "a card exiled this way" then
        some (ctxWork.lastActionVar?.map ObjectExpr.stepObjects |>.getD (if ctxWork.slots.isEmpty then .costPaidObjects else .triggerSubject), ctxWork)
      else if lObj == "this card" || lObj == "this permanent" then
        some (.this, ctxWork)
      else if lObj.startsWith "the exiled " || lObj.startsWith "that " || lObj.startsWith "those " then
        let base :=
          match ctxWork.lastActionVar? with
          | some v => ObjectExpr.stepObjects v
          | none => ctxWork.lastSubject?.getD .triggerSubject
        some (base, ctxWork)
      else none)
    | return none
  let obj : ObjectExpr :=
    match lObj, obj0, ctxWork.lastRevealUntilPred? with
    | "that card", .stepObjects v, some pred => .filter (.stepObjects v) pred
    | _, _, _ => obj0

  return some (obj, {
    duration := dur
    landsAllowed := allowLands
    freeCast := free
    anyManaColor := anyColor
    payLifeInsteadOfMana := payLife
    copyAndCast
    asFlashback
    castNow
    exileOnResolveInstead := exileOnResolve
    maxCasts?
    maxTotalManaValue? := maxTotalMv?
    condition? := cond?
    filter?
    extraGenericCost
    beneficiary?
  }, ctx')

/-! ### Duration Peeling, Discourse Conditions, Values & Divided Targets -/

/-- Parse a duration phrase with common one-shot shortcuts (`"this turn"`, `"until this leaves ..."`). -/
def parseDurOrDefault (raw : String) : Option DurationExpr :=
  let l := lower (cleanClause raw)
  if l == "until end of turn" || l == "this turn" then some .untilEndOfTurn
  else if l == "until your next turn" || l == "until the beginning of your next turn" then
    some (.untilNextTurnOf .you)
  else if l == "until the end of your next turn" then some (.untilEndOfNextTurnOf .you)
  else if l == "until end of combat" then some .untilEndOfCombat
  else if l == "for the rest of the game" then some .indefinite
  else if l == "until this leaves the battlefield" ||
      l == "until this permanent leaves the battlefield" ||
      l == "until this creature leaves the battlefield" ||
      l == "until this aura leaves the battlefield" ||
      l == "until this artifact leaves the battlefield" ||
      l == "until this enchantment leaves the battlefield" ||
      l == "for as long as this permanent remains on the battlefield" ||
      l == "for as long as you control this permanent" then
    some (.whileOnBattlefield .this)
  else if l == "for as long as this permanent remains exiled" ||
      l == "for as long as it remains exiled" then
    some (.whileInZone .this .exile)
  else parseDuration raw

private def trailingDurationSuffixes : Array (String × DurationExpr) := #[
  (" for as long as this permanent remains tapped", .whileTapped .this),
  (" for as long as this creature remains tapped", .whileTapped .this),
  (" for as long as this artifact remains tapped", .whileTapped .this),
  (" for as long as it remains tapped", .whileTapped .this),
  (" for as long as this remains tapped", .whileTapped .this),
  (" for as long as this permanent remains on the battlefield", .whileOnBattlefield .this),
  (" for as long as this creature remains on the battlefield", .whileOnBattlefield .this),
  (" for as long as this saga remains on the battlefield", .whileOnBattlefield .this),
  (" for as long as this enchantment remains on the battlefield", .whileOnBattlefield .this),
  (" for as long as this artifact remains on the battlefield", .whileOnBattlefield .this),
  (" for as long as this remains on the battlefield", .whileOnBattlefield .this),
  (" for as long as this permanent remains exiled", .whileInZone .this .exile),
  (" for as long as this card remains exiled", .whileInZone .this .exile),
  (" until this card is cast from exile", .whileInZone .this .exile),
  (" until this permanent is cast from exile", .whileInZone .this .exile),
  (" for the rest of the game", .indefinite),
  (" until the beginning of your next turn", .untilNextTurnOf .you),
  (" until the end of your next turn", .untilEndOfNextTurnOf .you),
  (" until your next turn", .untilNextTurnOf .you),
  (" until end of combat", .untilEndOfCombat),
  (" until end of turn", .untilEndOfTurn),
  (" until this permanent leaves the battlefield", .whileOnBattlefield .this),
  (" until this creature leaves the battlefield", .whileOnBattlefield .this),
  (" until this aura leaves the battlefield", .whileOnBattlefield .this),
  (" until this artifact leaves the battlefield", .whileOnBattlefield .this),
  (" until this enchantment leaves the battlefield", .whileOnBattlefield .this),
  (" until this leaves the battlefield", .whileOnBattlefield .this),
  (" this turn", .untilEndOfTurn)
]

private def trailingControlDurationSuffixes : Array String := #[
  " for as long as you control this permanent",
  " for as long as you control this creature",
  " for as long as you control this"
]

/-- Peel a trailing duration (`"until end of turn"`, `"until your next turn"`,
`"this turn"`, `"until this ... leaves the battlefield"`, `"for the rest of the game"`,
`"for as long as this permanent remains on the battlefield"`) from a clause via a
single `LowerSlice` pass (zero repeated lowercasing). -/
def peelTrailingDuration (raw : String) (ctx? : Option DiscourseCtx := none) : String × Option DurationExpr := Id.run do
  let sl := LowerSlice.ofClean raw
  for (sfx, dur) in trailingDurationSuffixes do
    if let some b := sl.dropSuffixLow? sfx then
      return (b, some dur)
  -- `" for as long as you control this permanent/creature"` (keep `can't become untapped` as `.whileOnBattlefield .this`)
  for sfx in trailingControlDurationSuffixes do
    if let some b := sl.dropSuffixLow? sfx then
      let dur : DurationExpr :=
        if (lower b).contains "can't become untapped" then .whileOnBattlefield .this
        else .whileControlledBy .this .you
      return (b, some dur)
  -- `" for as long as <obj> has a <kind> counter on it"` (`Minas Morgul, Dark Fortress`, `Promise of Loyalty`)
  if let some (before, after) := sl.splitLastLow? " for as long as " then
    if let some (objStr, ctrPart) := splitFirstUnquotedCI? after " has " then
      let cCore := (dropSuffixCI? ctrPart " on it").getD ctrPart
      if let some (k, _) := parseCounterSpec? cCore then
        let ctx := ctx?.getD {}
        let obj := (parseObjWithCtx ctx objStr).map Prod.fst |>.getD (.target (ctx.lastTargetSlot?.getD 0))
        return (before, some (.whileHasCounter obj k))
  -- `" until <player>'s next turn"` (`Construct a Cosmic Cube`, `Teferi's Reproach`)
  if let some (before, after) := sl.splitLastLow? " until " then
    if let some whoRaw := dropSuffixCI? after " next turn" then
      let ctx := ctx?.getD {}
      if let some (p, _) := parsePossessivePlayerWithCtx ctx whoRaw then
        return (before, some (.untilNextTurnOf p))
  return (sl.orig, none)

/-- Discourse-aware `Condition` parser delegating to unified `ExprGrammar.parseConditionWith`. -/
def parseInstrCondition? (raw : String) (cardName : String := "") (ctx? : Option DiscourseCtx := none) :
    Option Condition :=
  let ctx := ctx?.getD { cardName }
  parseConditionWith {
    mode := .instr
    cardName
    lastActionVar? := ctx.lastActionVar?
    lastSubject? := ctx.lastSubject?
    lastPlayer? := ctx.lastPlayer?
    triggerPlayerRole? := ctx.triggerPlayerRole?
    isTrigger := ctx.isTrigger
    isSelfTrigger := ctx.isSelfTrigger
    parseObj? := fun s => (parseObjWithCtx ctx s).map Prod.fst
    parsePlayer? := fun s => (parsePlayerWithCtx ctx s).map Prod.fst
    parsePossessivePlayer? := fun s => (parsePossessivePlayerWithCtx ctx s).map Prod.fst
    resolveStepMetric? := fun s => ctx.resolveStepMetric? s
  } raw

private def stepWayCountSuffixes : Array String := #[
  " destroyed this way", " exiled this way", " revealed this way",
  " discarded this way", " milled this way", " sacrificed this way",
  " returned this way", " tapped this way"
]

/-- Parse a `ValueExpr` with `DiscourseCtx` support (including `"that many"`,
`"that much"`, `"excess damage dealt this way"`, `"its power"`, `"twice its power"`,
`"target's loyalty"`, `"the number of ..."`, `"one plus ..."`, etc.). -/
partial def parseValueWithCtx (ctx : DiscourseCtx) (raw : String) : Option ValueExpr := Id.run do
  let sl := LowerSlice.ofClean raw
  let s := sl.orig
  let l := sl.low
  if let some (a, b) := sl.splitFirstLow? " plus " then
    match parseValueWithCtx ctx a, parseValueWithCtx ctx b with
    | some va, some vb => return some (.binary .add va vb)
    | _, _ => pure ()
  if l == "that much" && ctx.lastActionWasLife then
    if let some v := ctx.lastActionVar? then
      return some (.stepMetric .lifeChanged v)
  if let some rest := sl.dropPrefixLow? "the greatest mana value among " then
    if let some (obj, _) := parseObjWithCtx ctx rest then
      return some (.aggregate .max (.stat .manaValue) obj)
  if let some rest := sl.dropPrefixLow? "the number of colors among " then
    if let some (obj, _) := parseObjWithCtx ctx rest then
      return some (.colorCountAmong obj)
  if let some sm := ctx.resolveStepMetric? s then
    return some sm
  if l == "x" then return some .chosenX
  if l == "that many" || l == "that much" || l == "that amount" then
    return some (match ctx.lastActionVar? with | some v => .stepMetric .movedCount v | none => .eventAmount)
  if l == "that card's power" then
    match ctx.lastActionVar? with
    | some v => return some (.stepMetric .sumPower v)
    | none => pure ()
  let statObjFor (isThatRef : Bool) : ObjectExpr :=
    if isThatRef && ctx.isTrigger && !ctx.isSelfTrigger && !ctx.attachedHostCtx &&
        (ctx.lastSubject?.isNone || ctx.lastSubject? == some .this) then
      .triggerSubject
    else
      ctx.lastSubject?.getD (if ctx.isTrigger then .triggerSubject else .this)
  if l == "its power" || l == "that creature's power" || l == "that permanent's power" ||
      l == "that card's power" || l == "target's power" then
    let obj :=
      if l == "target's power" then .target (ctx.lastTargetSlot?.getD 0)
      else statObjFor (l != "its power")
    return some (.objectStat .power obj)
  if l == "target's loyalty" || l == "its loyalty" then
    let obj :=
      if l == "target's loyalty" then .target (ctx.lastTargetSlot?.getD 0)
      else ctx.lastSubject?.getD (if ctx.isTrigger then .triggerSubject else .this)
    return some (.objectStat .loyalty obj)
  if l == "this toughness" || l == "this permanent's toughness" || l == "this creature's toughness" then
    return some (.objectStat .toughness .this)
  if l == "this power" || l == "this permanent's power" || l == "this creature's power" then
    return some (.objectStat .power .this)
  if l == "the sacrificed creature's power" || l == "those exiled cards's power" then
    return some (.objectStat .power .costPaidObjects)
  if l == "twice its power" || l == "twice that creature's power" then
    let obj := statObjFor (l != "twice its power")
    return some (.binary .mul (.const 2) (.objectStat .power obj))
  if l == "its toughness" || l == "that creature's toughness" || l == "that permanent's toughness" then
    let obj := statObjFor (l != "its toughness")
    return some (.objectStat .toughness obj)
  if l == "its mana value" || l == "that creature's mana value" || l == "that permanent's mana value" ||
      l == "that spell's mana value" || l == "that card's mana value" || l == "that object's mana value" then
    let obj := statObjFor (l != "its mana value")
    return some (.objectStat .manaValue obj)
  if l == "the amount of mana spent to cast that spell" ||
      l == "the amount of mana spent to cast that object" then
    return some (.manaSpent .triggerSubject)
  if l == "the total power of those exiled cards" then
    let obj := match ctx.lastActionVar? with | some v => .stepObjects v | none => .costPaidObjects
    return some (.aggregate .sum (.stat .power) obj)
  if l == "the total mana value of those objects" || l == "the total mana value of those cards" then
    let obj := match ctx.lastActionVar? with | some v => .stepObjects v | none => .triggerSubject
    return some (.aggregate .sum (.stat .manaValue) obj)
  if l == "the total mana value of other spells you've cast this turn" then
    return some (.playerMetric .otherSpellsManaValueThisTurn .you)
  if l == "the number of cards moved this way" || l == "the number of creatures exiled this way" ||
      l == "the number of creatures destroyed this way" || l == "the number of permanents destroyed this way" ||
      l == "the number of cards drawn this way" then
    return some (match ctx.lastActionVar? with | some v => .stepMetric .movedCount v | none => .eventAmount)
  if l == "the excess damage dealt this way" || l == "that excess damage" then
    return some (.stepMetric .excessDamage (ctx.lastActionVar?.getD ⟨0⟩))
  if l == "the number of cards you've discarded this turn" then
    return some (.playerMetric .cardsDiscardedThisTurn .you)
  if let some rest := (sl.dropPrefixLow? "the number of cards that were put into ").orElse
      (fun _ => sl.dropPrefixLow? "the number of cards put into ") then
    if let some whoStr := (dropSuffixCI? rest " graveyard from target player's library this turn").orElse
        (fun _ => (dropSuffixCI? rest " graveyard from that player's library this turn").orElse
          (fun _ => dropSuffixCI? rest " graveyard from their library this turn")) then
      if let some (who, _) := parsePossessivePlayerWithCtx ctx whoStr then
        return some (.playerMetric .cardsMilledThisTurn who)
  if let some rest := sl.dropPrefixLow? "the number of " then
    let rSl := LowerSlice.of rest
    -- Filtered `"the number of <pred> destroyed/exiled/revealed/discarded/milled/sacrificed this way"`
    if let some v := ctx.lastActionVar? then
      for sfx in stepWayCountSuffixes do
        if let some predPart := rSl.dropSuffixLow? sfx then
          if let some np := parseNounPhrase predPart then
            let cleanedPred :=
              match np.filter.pred with
              | .isKind .card => .anyObject
              | .all ps =>
                let kept := ps.filter (· != .isKind .card)
                match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
              | other => other
            if cleanedPred != .anyObject then
              return some (.aggregate .count .one (.filter (.stepObjects v) cleanedPred))
            else
              return some (.stepMetric .movedCount v)
    if rSl.low == "creatures you control of the chosen type" then
      let subRef : SubtypeRef := match ctx.lastActionVar? with | some v => .fromStep v | none => .chosenOnSource
      return some (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .hasSubtype subRef])))
    if let some (ctrPart, onPart) := rSl.splitFirstLow? " counters on " then
      if let some (kind, _) := CounterKind.ofPrefix ((splitWordsRaw ctrPart).toList.map lower) then
        if let some (obj, _) := parseObjWithCtx ctx onPart then
          return some (.counterCount (some kind) obj)
    if let some attPart := rSl.dropSuffixLow? " attached to this permanent" then
      if let some np := parseNounPhrase attPart then
        return some (.aggregate .count .one (.inZones .battlefield (.all #[np.filter.pred, .attachedTo .this])))
    if rSl.startsWithLow "cards in " || rSl.low == "opponents you have" || rSl.low == "opponents" then
      if let some v := parseValueExpr s then
        return some v
    if let some (obj, _) := parseObjWithCtx ctx rest then
      return some (.aggregate .count .one obj)
  if let some n := parseNatWord? s then
    return some (.const (Int.ofNat n))
  if let some v := parseValueExpr s then
    return some v
  return none

/-- Divided-damage target-cap parser (CR 601.2d). -/
def parseDividedMaxTargets? (raw : String) : Option (Nat × TargetDomain) :=
  let l := lower (cleanClause raw)
  let dom : TargetDomain :=
    if l.contains "creature" && l.contains "planeswalker" then
      .object .battlefield (.any #[.hasType .creature, .hasType .planeswalker])
    else if l.contains "creature" then
      .object .battlefield (.hasType .creature)
    else .anyTarget
  if l.contains "one, two, or three" || l.contains "up to three" || l.contains "up to 3" then
    some (3, dom)
  else if l.contains "one or two" || l.contains "up to two" || l.contains "up to 2" then
    some (2, dom)
  else if l.contains "one target" || l.contains "up to one" || l.contains "up to 1" then
    some (1, dom)
  else if let some r := dropPrefixCI? l "up to " then
    let w := (splitWordsRaw r).getD 0 ""
    (parseNatWord? w).map fun n => (n, dom)
  else none

end Mtg.Engine.Parser
