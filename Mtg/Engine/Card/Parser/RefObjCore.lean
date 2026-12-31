import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.DiscourseBind

/-!
# Stage-4b-ii-a Discourse-Aware Player, Object & Recipient Resolution (`RefObjCore`)

Core `DiscourseCtx`-aware resolution (`parseExprCountRange?`, `parsePlayerWithCtx`,
`parsePossessivePlayerWithCtx`, `parseZoneSetWithCtx`, `parseObjWithCtx`,
`parseRecipientWithCtx`) narrowed onto `ExprNounValue` so it compiles in parallel
with `ExprDurationHistory`, `ExprCondition`, `CostKeywordGrammar`, and
`TokenEmblemGrammar`.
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
    if hws : ws.size >= 2 then
      match parseCountVal? ws[0] with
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
    if hws : ws.size >= 2 then
      match parseCountVal? ws[0] with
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
  if l == "each opponent" || l == "each opponent's" || l == "your opponents" || l == "opponents" ||
      l == "each of your opponents" || l == "each of your opponents'" then
    return some (.opponents, ctx)
  if l == "each other player" || l == "each other player's" then
    match ctx.lastPlayer? with
    | some lp => return some (.matching .anyPlayer (.not (.matchesExpr lp)), ctx)
    | none => return some (.matching .anyPlayer (.not (.matchesExpr .you)), ctx)
  if let some restWho := (sl.dropPrefixLow? "each player who ").orElse
      (fun _ => sl.dropPrefixLow? "each opponent who ") then
    let rel : PlayerRelation := if sl.startsWithLow "each opponent who " then .opponent else .anyPlayer
    let rwLow := lower restWho
    if rwLow == "lost life this turn" then
      return some (.matching rel (.metric .lifeLostThisTurn .ge (.const 1)), ctx)
    if rwLow == "voted for a choice you voted for" then
      return some (.matching rel .votedForYourChoice, ctx)
    if rwLow == "voted for a choice you didn't vote for" then
      return some (.matching rel .votedAgainstYourChoice, ctx)
    if let some byStr := dropPrefixCI? restWho "dealt combat damage this game by " then
      if let some np := parseNounPhrase byStr then
        return some (.matching rel (.wasDealtCombatDamageThisGameBy np.filter.pred), ctx)
    if rwLow == "gained life this turn" then
      return some (.matching rel (.metric .lifeGainedThisTurn .ge (.const 1)), ctx)
    if rwLow == "descended this turn" || rwLow == "has descended this turn" ||
        rwLow == "have descended this turn" then
      return some (.matching rel (.metric .timesDescendedThisTurn .ge (.const 1)), ctx)
    if rwLow == "didn't descend this turn" || rwLow == "hasn't descended this turn" ||
        rwLow == "haven't descended this turn" then
      return some (.matching rel (.not (.metric .timesDescendedThisTurn .ge (.const 1))), ctx)
    if rwLow == "doesn't have max speed" || rwLow == "don't have max speed" then
      return some (.matching rel (.not (.metric .speed .ge (.const 4))), ctx)
    if rwLow == "has max speed" || rwLow == "have max speed" then
      return some (.matching rel (.metric .speed .ge (.const 4)), ctx)
    if rwLow == "has a full party" || rwLow == "have a full party" then
      return some (.matching rel .hasFullParty, ctx)
    if let some pRest := (dropPrefixCI? restWho "has ").orElse (fun _ => dropPrefixCI? restWho "have ") then
      if let some nStr := dropSuffixCI? pRest " or more poison counters" then
        if let some n := parseNatWord? nStr then
          return some (.matching rel (.metric .poisonCounters .ge (.const (Int.ofNat n))), ctx)
      if let some nStr := dropSuffixCI? pRest " poison counters" then
        if let some (op, v) := parseCmpBound? nStr then
          return some (.matching rel (.metric .poisonCounters op v), ctx)
      if let some opStr := dropPrefixCI? pRest "poison counters " then
        if let some (op, v) := parseCmpBound? opStr then
          return some (.matching rel (.metric .poisonCounters op v), ctx)
    if rwLow == "doesn't control a legendary creature or planeswalker" ||
        rwLow == "doesn't control a legendary creature or a planeswalker" ||
        rwLow == "doesn't control a legendary creature or planeswalker permanent" then
      return some (.matching rel (.not (.controls { zones := .battlefield, pred := .any #[.all #[.hasSupertype .legendary, .hasType .creature], .hasType .planeswalker] } (.const 1))), ctx)
    if rwLow == "doesn't have a full party" || rwLow == "don't have a full party" then
      return some (.matching rel (.not .hasFullParty), ctx)
    if rwLow == "discarded their hand this way" || rwLow == "discarded a card this way" ||
        rwLow == "is that player" || rwLow == "did so" || rwLow == "did" then
      if let some v := ctx.lastActionVar? then
        return some (.matching rel (.matchesExpr (.stepPlayers v)), ctx)
    if let some mostRest := dropPrefixCI? restWho "controls the most " then
      if let some np := parseNounPhrase mostRest then
        return some (.matching rel (.controlsMost np.filter.pred), ctx)
    if let some ctrlRest := dropPrefixCI? restWho "controls " then
      if let some np := parseNounPhrase ctrlRest then
        return some (.matching rel (.controls np.filter (.const 1)), ctx)
  if let some byStr := sl.dropPrefixLow? "each opponent dealt combat damage this game by " then
    if let some np := parseNounPhrase byStr then
      return some (.matching .opponent (.wasDealtCombatDamageThisGameBy np.filter.pred), ctx)
  if let some byStr := sl.dropPrefixLow? "each player dealt combat damage this game by " then
    if let some np := parseNounPhrase byStr then
      return some (.matching .anyPlayer (.wasDealtCombatDamageThisGameBy np.filter.pred), ctx)
  if let some restWith := sl.dropPrefixLow? "each player with " then
    if let some lifeStr := dropSuffixCI? restWith " life" then
      if let some nStr := dropPrefixCI? lifeStr "exactly " then
        if let some n := parseNatWord? nStr then
          return some (.matching .anyPlayer (.metric .life .eq (.const (Int.ofNat n))), ctx)
      if let some (op, v) := parseCmpBound? lifeStr then
        return some (.matching .anyPlayer (.metric .life op v), ctx)
  if l == "each other opponent" || l == "each other opponent's" then
    let excl := ctx.triggerPlayerRole?.getD (.triggerPlayer .damagedPlayer)
    return some (.matching .opponent (.not (.matchesExpr excl)), ctx)
  if l == "each of that player's opponents" || l == "each of that player's opponents'" then
    let excl := ctx.lastPlayer?.orElse (fun _ => ctx.triggerPlayerRole?) |>.getD (.triggerPlayer .actor)
    return some (.matching .anyPlayer (.not (.matchesExpr excl)), ctx)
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
  if l == "the attacking player" || l == "attacking player" then
    return some (.attackingPlayer, ctx)
  if l == "that attacking player" ||
      l == "the controller of those creatures" || l == "the controller of that creature" ||
      l == "the controller of those permanents" || l == "the controller of that permanent" ||
      l == "that source's controller" then
    return some (.controllerOf .triggerSubject, ctx)
  if l == "the exiled card's owner" || l == "a card exiled with this permanent's owner" ||
      l == "cards exiled with this permanent's owner" then
    return some (.ownerOf (.linkedExile .this), ctx)
  if let some objRaw := sl.dropSuffixLow? "'s controller" then
    if let some obj := ctx.resolveObjectAnaphor? objRaw then
      return some (.controllerOf obj, ctx)
  if let some objRaw := sl.dropSuffixLow? "'s owner" then
    if let some obj := ctx.resolveObjectAnaphor? objRaw then
      return some (.ownerOf obj, ctx)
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
      match ctx.triggerPlayerRole? with
      | some tp => some (tp, ctx)
      | none =>
        match ctx.lastSubject? with
        | some (obj@(.target _)) => some (.controllerOf obj, ctx)
        | _ =>
          if ctx.isTrigger then some (.triggerPlayer .actor, ctx)
          else some (.you, ctx)
  else if l == "its controller's" || l == "their controller's" then
    let obj := ctx.lastSubject?.getD (if ctx.isTrigger then .triggerSubject else .this)
    some (.controllerOf obj, ctx)
  else if l == "its owner's" || l == "their owner's" || l == "their owners'" then
    let obj := ctx.lastSubject?.getD (if ctx.isTrigger then .triggerSubject else .this)
    some (.ownerOf obj, ctx)
  else if l == "each of those opponents'" || l == "each of those opponents" then
    some (ctx.triggerPlayerRole?.getD (.triggerPlayer .damagedPlayer), ctx)
  else if l == "that player's" || l == "that opponent's" then
    match ctx.lastPlayer? with
    | some p => some (p, ctx)
    | none =>
      match ctx.triggerPlayerRole? with
      | some tp => some (tp, ctx)
      | none =>
        match ctx.lastSubject? with
        | some (obj@(.target _)) => some (.controllerOf obj, ctx)
        | _ =>
          if ctx.isTrigger then some (.triggerPlayer .actor, ctx)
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
      match sl.splitLastLow? "'s " with
      | some (whoRaw, r) =>
        match parsePossessivePlayerWithCtx ctx (whoRaw ++ "'s") with
        | some (p, c2) => (.ofPlayer p, r, c2)
        | none => (.any, s, ctx)
      | none => (.any, s, ctx)
  -- Parse zone list separated by `", "`, `" and/or "`, `" or "`, `" and "`
  let zParts :=
    rest.replace ", and/or " "|" |>.replace " and/or " "|"
      |>.replace ", and " "|" |>.replace ", or " "|" |>.replace ", " "|"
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
private def remapTarget0Transform (idx : Nat) : ExprTransform := {
  onPlayerExpr := fun | .target 0 => .target idx | p => p
}

private def remapObjPredTarget0 (idx : Nat) (p : ObjectPred) : ObjectPred :=
  (remapTarget0Transform idx).mapObjectPred p

private def remapZoneSetTarget0 (idx : Nat) (zs : ZoneSetSpec) : ZoneSetSpec :=
  (remapTarget0Transform idx).mapZoneSetSpec zs

private def thisWaySuffixes : Array String := #[
  " that was destroyed this way",
  " that were destroyed this way",
  " that was exiled this way",
  " that were exiled this way",
  " that was milled this way",
  " that were milled this way",
  " that was discarded this way",
  " that were discarded this way",
  " that was put into a graveyard this way",
  " that were put into a graveyard this way",
  " put into a graveyard this way",
  " that was put into your graveyard this way",
  " that were put into your graveyard this way",
  " put into your graveyard this way",
  " destroyed this way",
  " exiled this way",
  " milled this way",
  " discarded this way"
]

@[noinline] private def parseObjLinkedAndSpecial? (ctx : DiscourseCtx)
    (sl : LowerSlice) : Option (ObjectExpr × DiscourseCtx) := Id.run do
  let l := sl.low
  -- `"each of those creatures you don't control"` / `"those creatures you don't control"` (`Lost in the Maze`)
  if l == "each of those creatures you don't control" || l == "those creatures you don't control" ||
      l == "each of those permanents you don't control" || l == "those permanents you don't control" then
    let base := ctx.lastSubject?.orElse (fun _ => ctx.lastActionVar?.map .stepObjects) |>.getD .allTargets
    return some (.filter base (.not (.controlledBy .you)), ctx)
  -- Explicit self-from-zone (`"this card from your graveyard"`, `"this card from your hand"`)
  if l == "this card from your graveyard" || l == "this card from your hand" ||
      l == "this card in your graveyard" || l == "this permanent from your graveyard" then
    return some (.this, ctx)
  -- Explicit linked objects (`"the Borg assimilated with this Saga"`, `"objects linked with this permanent"`, `"all other tokens created with this creature"`)
  if l == "all other tokens created with this creature" || l == "all other tokens created with this permanent" ||
      l == "all other tokens created with it" || l == "all other tokens created with this" ||
      l == "objects linked with this permanent other than those objects" ||
      l == "objects linked with this permanent except those objects" ||
      l == "objects linked with this other than those objects" then
    let curTok : ObjectExpr := match ctx.lastActionVar? with | some v => .stepObjects v | none => .this
    return some (.diff (.linkedObjects .this) curTok, ctx)
  if !l.contains " matching " &&
      (l.contains "assimilated with this" || sl.endsWithLow "assimilated with it" ||
       l == "objects linked with this permanent" || l == "objects linked with this" ||
       l == "objects linked with it") then
    return some (.linkedObjects .this, ctx)
  -- Explicit linked exile (`"a card exiled with this permanent"`, `"a creature card exiled with it"`, `"cards exiled with this permanent"`)
  if !l.contains " matching " && !l.contains "target " && !l.contains " and " && (l.contains "exiled with this" || sl.endsWithLow "exiled with it") then
    let pre? := (sl.splitFirstLow? " exiled with ").map Prod.fst
    match pre? with
    | some pre =>
      let pl := lower pre
      if pl == "a card" || pl == "cards" || pl == "the card" || pl == "the cards" || pl == "all cards" ||
          pl == "card" || pl == "each other card" || pl == "each other cards" then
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
  -- Explicit craft-exiled objects (`"the exiled card used to craft it"`, `"an exiled creature card used to craft this permanent"`)
  if !l.contains " matching " && !l.contains "target " && !l.contains " and " &&
      (l.contains "used to craft this" || sl.endsWithLow "used to craft it") then
    let pre? := (sl.splitFirstLow? " used to craft ").map Prod.fst
    match pre? with
    | some pre =>
      let pl := lower pre
      let plClean := ((dropPrefixCI? pl "the exiled ").orElse fun _ =>
        (dropPrefixCI? pl "an exiled ").orElse fun _ =>
        (dropPrefixCI? pl "a exiled ").orElse fun _ =>
        dropPrefixCI? pl "exiled ") |>.getD pl
      if plClean == "a card" || plClean == "cards" || plClean == "the card" || plClean == "the cards" ||
          plClean == "all cards" || plClean == "card" then
        return some (.craftedWith .this, ctx)
      else
        let npInput :=
          if pl.startsWith "the exiled " then "the " ++ (pre.drop 11).copy
          else if pl.startsWith "an exiled " then "a " ++ (pre.drop 10).copy
          else if pl.startsWith "a exiled " then "a " ++ (pre.drop 9).copy
          else if pl.startsWith "exiled " then (pre.drop 7).copy
          else pre
        if let some np := parseNounPhrase npInput then
          let cleanedPred :=
            match np.filter.pred with
            | .all ps =>
              let kept := ps.filter (· != .isKind .card)
              match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
            | .isKind .card => .anyObject
            | p => p
          if cleanedPred == .anyObject then return some (.craftedWith .this, ctx)
          else return some (.filter (.craftedWith .this) cleanedPred, ctx)
        else return some (.craftedWith .this, ctx)
    | none => return some (.craftedWith .this, ctx)
  -- `"the top card of <who> library"` / `"the top <N> cards of <who> library"` (`Parley`, `Commander Spock`, `Reality Shift`)
  if let some topRest := sl.dropPrefixLow? "the top " then
    if !l.contains " matching " then
      if let some halfRest := dropPrefixCI? topRest "half of " then
        let (libRaw, isUp) : String × Bool :=
          match (dropSuffixCI? halfRest ", rounded up").orElse (fun _ => dropSuffixCI? halfRest " rounded up") with
          | some pre => (pre, true)
          | none =>
            ((dropSuffixCI? halfRest ", rounded down").orElse (fun _ => dropSuffixCI? halfRest " rounded down") |>.getD halfRest, false)
        if let some whoRaw := dropSuffixCI? libRaw " library" then
          if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
            let halfCnt : ValueExpr := .binary (if isUp then .divCeil else .divFloor) (.playerMetric .librarySize who) (.const 2)
            return some (.topOfLibrary who halfCnt, ctx1)
      if let some libStr := dropPrefixCI? topRest "card of " then
        let whoRaw := (dropSuffixCI? libStr " library").getD libStr
        if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
          return some (.topOfLibrary who (.const 1), ctx1)
      if let some (cntStr, libStr) := (splitFirstUnquotedCI? topRest " cards of ").orElse
          (fun _ => splitFirstUnquotedCI? topRest " card of ") then
        let cnt := if cntStr.isEmpty then .const 1
          else (ctx.resolveStepMetric? cntStr).orElse (fun _ => parseCountVal? cntStr) |>.getD (.const 1)
        let whoRaw := (dropSuffixCI? libStr " library").getD libStr
        if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
          return some (.topOfLibrary who cnt, ctx1)
  -- `"the bottom card of <who> library"` / `"the bottom <N> cards of <who> library"` (`The Heron Moon`)
  if let some botRest := sl.dropPrefixLow? "the bottom " then
    if !l.contains " matching " then
      if let some libStr := dropPrefixCI? botRest "card of " then
        let whoRaw := (dropSuffixCI? libStr " library").getD libStr
        if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
          return some (.bottomOfLibrary who (.const 1), ctx1)
      if let some (cntStr, libStr) := (splitFirstUnquotedCI? botRest " cards of ").orElse
          (fun _ => splitFirstUnquotedCI? botRest " card of ") then
        let cnt := if cntStr.isEmpty then .const 1 else (parseCountVal? cntStr).getD (.const 1)
        let whoRaw := (dropSuffixCI? libStr " library").getD libStr
        if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
          return some (.bottomOfLibrary who cnt, ctx1)
  if l == "each creature in that band" || l == "the other creatures in that band" || l == "creatures in that band" then
    return some (.triggerBand, ctx)
  if l == "this permanent's resources" || l == "its resources" then
    return some (.linkedExile .this, ctx)
  -- `"your commander"` (`Command Beacon`) / `"all commanders you own from the command zone and from your graveyard"` (`Campfire`)
  if l == "all commanders you own from the command zone and from your graveyard" ||
      l == "commanders you own from the command zone and from your graveyard" ||
      l == "all commanders you own in the command zone and in your graveyard" ||
      l == "commanders you own in the command zone and in your graveyard" ||
      l == "commander card you own in your command or graveyard" ||
      l == "commanders you own in your command or graveyard" then
    return some (.inZones { zones := #[.command, .graveyard], owner := .matching .you } (.all #[.isCommander, .ownedBy .you]), ctx)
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
  -- Outer-scope target reference inside a targeted delayed trigger (`Swooping Pteranodon`)
  if l == "that previously targeted permanent" then
    return some (.outerTarget 0, ctx)
  if let some nStr := sl.dropPrefixLow? "outer target " then
    if !nStr.isEmpty && nStr.all Char.isDigit then
      if let some n := nStr.toNat? then
        if n >= 1 then
          return some (.outerTarget (n - 1), ctx)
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
  if (l == "the exiled card" || l == "the exiled cards") && ctx.lastActionVar?.isNone && ctx.lastSubject?.isNone then
    return some (.linkedExile .this, ctx)
  if l == "all permanent cards exiled this way" || l == "permanent cards exiled this way" then
    return some (.filter (.stepObjects (ctx.lastActionVar?.getD ⟨0⟩)) (.isKind .permanentCard), ctx)
  if l == "those cards that are still exiled" || l == "cards that are still exiled" then
    return some (.inZones .exile (.sameAs (.stepVar (ctx.lastActionVar?.getD ⟨0⟩))), ctx)
  if l == "creatures that convoked this spell" || l == "each creature that convoked this spell" ||
      l == "creatures that convoked this permanent" || l == "creatures that convoked it" ||
      l == "each creature that convoked it" || l == "each creature that convoked this permanent" then
    return some (.convokedByThis, ctx)
  if l == "the sacrificed creature" || l == "the sacrificed permanent" || l == "the sacrificed artifact" then
    let expr :=
      if ctx.lastActionWasSacrifice then ctx.lastActionVar?.map .stepObjects |>.getD .costPaidObjects
      else .costPaidObjects
    return some (expr, ctx)
  if l == "the exploited creature" && ctx.isTrigger then
    return some (.triggerSubject, ctx)
  if l == "the exiled cards that weren't cast this way" || l == "cards exiled this way" ||
      l == "all cards exiled this way" || l == "permanent exiled this way" || l == "card exiled this way" ||
      l == "creature exiled this way" || l == "creatures exiled this way" ||
      l == "each creature that had a +1/+1 counter put on it this way" ||
      l == "creatures that had a +1/+1 counter put on them this way" then
    return some (.stepObjects (ctx.lastActionVar?.getD ⟨0⟩), ctx)
  if let some preWay := thisWaySuffixes.findSome? sl.dropSuffixLow? then
    if let some np := parseNounPhrase preWay then
      let v := ctx.lastActionVar?.getD ⟨0⟩
      let pred := match np.filter.pred with
        | .isKind .card => .anyObject
        | p => p
      return some (if pred == .anyObject then .stepObjects v else .filter (.stepObjects v) pred, ctx)
  if let some preAmong := sl.dropSuffixLow? " from among those cards" then
    if let some np := parseNounPhrase preAmong then
      let pred := match np.filter.pred with
        | .isKind .card => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
        | p => p
      let base := match ctx.lastActionVar? with | some v => ObjectExpr.stepObjects v | none => .triggerSubject
      return some (if pred == .anyObject then base else .filter base pred, ctx)
  if l == "spells you've cast this turn" || l == "spells you cast this turn" ||
      l == "the spells you've cast this turn" || l == "the spells you cast this turn" then
    return some (.spellsCastThisTurn .you, ctx)
  if l == "the blighted creature" then
    let expr := ctx.lastActionVar?.map .stepObjects |>.getD .costPaidObjects
    return some (expr, ctx)
  if l == "the chosen creatures" || l == "those chosen creatures" ||
      l == "each of the chosen creatures" || l == "each of the chosen permanents" ||
      l == "the chosen permanents" then
    if ctx.slots.any (·.forEach?.isSome) || ctx.lastSubject? == some .allTargets then
      return some (.allTargets, ctx)
    let expr := ctx.lastActionVar?.map .stepObjects
      |>.orElse (fun _ => ctx.lastSubject?)
      |>.getD (if ctx.slots.size > 0 then .target (ctx.lastTargetSlot?.getD 0) else .allTargets)
    return some (expr, ctx)
  if l == "the chosen creature" || l == "the chosen permanent" || l == "the chosen card" ||
      l == "the chosen spell" ||
      l == "each chosen creature" || l == "each chosen permanent" || l == "those chosen cards" ||
      l == "each of those creatures" || l == "each of those permanents" || l == "each of those cards" then
    let expr := ctx.lastSubject?
      |>.orElse (fun _ => ctx.lastActionVar?.map .stepObjects)
      |>.getD (if ctx.slots.size > 0 then .target (ctx.lastTargetSlot?.getD 0) else .allTargets)
    return some (expr, ctx)
  -- `"all creatures that aren't of a type chosen this way"` (`Harsh Mercy`)
  if l == "all creatures that aren't of a type chosen this way" || l == "creatures that aren't of a type chosen this way" ||
      l == "creature that isn't of a type chosen this way" || l == "all creatures that aren't of any chosen type" ||
      l == "creatures that aren't of any chosen type" || l == "creature that isn't of any chosen type" then
    let v := ctx.lastActionVar?.getD ⟨0⟩
    return some (.inZones .battlefield (.all #[.hasType .creature, .not (.hasSubtype (.anyFromStep v))]), ctx)
  -- `"all creatures that aren't of the chosen type"` / `"creature that isn't of the chosen type"` (`Raise the Palisade`, `Kindred Judgment`)
  if l == "all creatures that aren't of the chosen type" || l == "creatures that aren't of the chosen type" ||
      l == "creature that isn't of the chosen type" || l == "creature that isn't permanent of the chosen type" ||
      l == "creature not (of the chosen type)" || l == "non-chosen-type creature" then
    let v := ctx.lastActionVar?.getD ⟨0⟩
    return some (.inZones .battlefield (.all #[.hasType .creature, .not (.hasSubtype (.fromStep v))]), ctx)
  -- `"<np> of that type"` / `"<np> of the chosen type"` (suffix or mid-string, when preceded by `"Choose a creature type"`)
  if !l.contains "isn't" && !l.contains "aren't" then
    if let some v := ctx.lastActionVar? then
      let chosenTypeBase? : Option String :=
        (sl.dropSuffixLow? " of that type").orElse fun _ =>
        (sl.dropSuffixLow? " of the chosen type").orElse fun _ =>
        ((sl.splitFirstLow? " of that type ").map fun (a, b) => a ++ " " ++ b).orElse fun _ =>
        (sl.splitFirstLow? " of the chosen type ").map fun (a, b) => a ++ " " ++ b
      if let some preType := chosenTypeBase? then
        if let some np := parseNounPhrase preType then
          return some (.inZones np.filter.zones (ObjectPred.andAll #[np.filter.pred, .hasSubtype (.fromStep v)]), ctx)
  -- `"<np> except for <exclNp>"` (`Ajani Unrelenting`: `"each creature except for tokens you control"`)
  if let some (npStr, excStr) := sl.splitFirstLow? " except for " then
    match parseNounPhrase npStr, parseNounPhrase excStr with
    | some np, some excNp =>
      return some (.inZones np.filter.zones (ObjectPred.andAll #[np.filter.pred, .not excNp.filter.pred]), ctx)
    | _, _ => pure ()
  return none

@[noinline] private def rebindStepVarPred (v : VarId) (pred : ObjectPred) : ObjectPred :=
  ({ onObjectPred := fun | .sameAs (.stepVar _) => .sameAs (.stepVar v) | p => p } : ExprTransform).mapObjectPred pred

@[noinline] private def rebindOtherThanThisPred (ref : ObjectRef) (pred : ObjectPred) : ObjectPred :=
  ({ onObjectPred := fun | .otherThan .this => .otherThan ref | p => p } : ExprTransform).mapObjectPred pred

@[noinline] private def rebindThatPlayerPred (lp : PlayerExpr) (pred : ObjectPred) : ObjectPred :=
  ({ onObjectPred := fun
      | .ownedBy { relation := .anyPlayer, pred := .thatPlayer } => .ownedBy (.ofExpr lp)
      | .controlledBy { relation := .anyPlayer, pred := .thatPlayer } => .controlledBy (.ofExpr lp)
      | p => p } : ExprTransform).mapObjectPred pred

@[noinline] private def parseObjTargetPhrase? (ctx : DiscourseCtx)
    (sl : LowerSlice) : Option (ObjectExpr × DiscourseCtx) := Id.run do
  let s := sl.orig
  let l := sl.low
  let sNoEach := (sl.dropPrefixLow? "each of ").getD s
  let (isSecond, isThird, slotStr) :=
    match dropPrefixCI? sNoEach "a second " with
    | some r => (true, false, r)
    | none =>
      match dropPrefixCI? sNoEach "second " with
      | some r => (true, false, r)
      | none =>
        match dropPrefixCI? sNoEach "a third " with
        | some r => (false, true, r)
        | none =>
          match dropPrefixCI? sNoEach "third " with
          | some r => (false, true, r)
          | none => (false, false, sNoEach)
  let (slotStrCore, exiledThisWay) : String × Bool :=
    match dropSuffixCI? slotStr " exiled this way" with
    | some pre => (pre, true)
    | none => (slotStr, false)
  if let some slot0Raw := parseTargetSlot slotStrCore then
    let slot0 : TargetSlot :=
      let dom0 :=
        if exiledThisWay then
          match slot0Raw.domain, ctx.lastActionVar? with
          | .object _ pred, some v =>
            let flat := match pred with | .all ps => ps | p => #[p]
            .object .exile (ObjectPred.andAll (flat.push (.sameAs (.stepVar v))))
          | d, _ => d
        else
          match slot0Raw.domain, ctx.lastActionVar? with
          | .object zs pred, some v => .object zs (rebindStepVarPred v pred)
          | d, _ => d
      let dom1 :=
        if ctx.slots.size > 0 && (ctx.isSpell || !ctx.isTrigger) then
          match dom0 with
          | .object zs pred =>
            let prevSlotIdx := ctx.lastTargetSlot?.getD (ctx.slots.size - 1)
            let attTr : ExprTransform := {
              onObjectPred := fun
                | .attachedTo .triggerSubject wasLki => .attachedTo (.target prevSlotIdx) wasLki
                | p => p
            }
            .object zs (attTr.mapObjectPred pred)
          | d => d
        else dom0
      { slot0Raw with domain := dom1 }
    let prevIsObjectSlot : Bool :=
      match ctx.slots.back? with
      | some s => match s.domain with | .player _ => false | _ => true
      | none => false
    let (slot, otherDistinct) : TargetSlot × Bool :=
      if prevIsObjectSlot && !l.contains "other than this" then
        match slot0.domain with
        | .object zs (.all ps) =>
          if ps.contains (.otherThan .this) then
            let kept := ps.filter (· != .otherThan .this)
            let pred' := match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
            ({ slot0 with domain := .object zs pred' }, true)
          else (slot0, false)
        | .object zs (.otherThan .this) =>
          ({ slot0 with domain := .object zs .anyObject }, true)
        | _ => (slot0, false)
      else (slot0, false)
    let (idx, ctx1) := ctx.pushTargetSlot slot
    let ctx2 :=
      if isThird && idx >= 2 then
        { ctx1 with crossConstraints :=
            ctx1.crossConstraints.push { slots := #[idx - 2, idx], relation := .distinct }
              |>.push { slots := #[idx - 1, idx], relation := .distinct } }
      else if (isSecond || otherDistinct) && idx > 0 then
        { ctx1 with crossConstraints := ctx1.crossConstraints.push { slots := #[idx - 1, idx], relation := .distinct } }
      else ctx1
    let ctx2 :=
      match slot.domain with
      | .object { zones := #[.graveyard], owner := .matching { relation := .opponent, pred := .any } } _ =>
        if ctx2.lastPlayer?.isNone then { ctx2 with lastPlayer? := some (.ownerOf (.target idx)) }
        else ctx2
      | _ => ctx2
    let expr : ObjectExpr :=
      if idx > 0 then .target idx
      else match slot.count with
        | .exact 1 | .upTo 1 => .target idx
        | _ => .allTargets
    return some (expr, ctx2)
  if let some spec := parseTargetSpec slotStr then
    if spec.slots.size >= 2 then
      let base := ctx.slots.size
      let mut cAcc := ctx
      for sl in spec.slots do
        let (_, cNext) := cAcc.pushTargetSlot sl
        cAcc := cNext
      for cc in spec.crossSlotConstraints do
        cAcc := { cAcc with crossConstraints := cAcc.crossConstraints.push { cc with slots := cc.slots.map (· + base) } }
      return some (.allTargets, { cAcc with lastSubject? := some .allTargets })
  return none

@[noinline] private def parseObjNounPhrase? (ctx : DiscourseCtx)
    (sl : LowerSlice) : Option (ObjectExpr × DiscourseCtx) :=
  let s := sl.orig
  let l := sl.low
  match parseNounPhrase s with
  | none => none
  | some np =>
    if np.isTarget then none
    else
      let zs0 :=
        match np.filter.zones.owner, ctx.lastPlayer? with
        | .ofPlayer (.triggerPlayer .actor), some lp => { np.filter.zones with owner := .ofPlayer lp }
        | .matching { relation := .anyPlayer, pred := .thatPlayer }, some lp =>
          { np.filter.zones with owner := .ofPlayer lp }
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
        some (.inZones zs' pred', c2)
      else
        let pred0 :=
          if ctx.isSpell then
            let replRef? : Option ObjectRef :=
              match ctx.lastTargetSlot?, ctx.lastActionVar? with
              | some slot, _ => some (.target slot)
              | none, some v => some (.stepVar v)
              | none, none => none
            match replRef? with
            | some ref => rebindOtherThanThisPred ref np.filter.pred
            | none => np.filter.pred
          else np.filter.pred
        let pred1 :=
          match ctx.lastPlayer? with
          | some (.target _) | none => pred0
          | some lp => rebindThatPlayerPred lp pred0
        some (.inZones zs0 pred1, ctx)

@[noinline] private def parseObjTargetAndNounPhrase? (ctx : DiscourseCtx)
    (sl : LowerSlice) : Option (ObjectExpr × DiscourseCtx) :=
  let s := sl.orig
  let l := sl.low
  -- Check `"all <X>"` / `"each <X>"` / `"other <X>"` vs anaphora vs targets
  if let some anaph := ctx.resolveObjectAnaphor? s then
    some (anaph, ctx)
  else if (l.contains "target " || sl.endsWithLow " targets") then
    match parseObjTargetPhrase? ctx sl with
    | some res => some res
    | none =>
      match parseSimpleObjectExpr? s with
      | some oe => some (oe, ctx)
      | none => parseObjNounPhrase? ctx sl
  else
    match parseSimpleObjectExpr? s with
    | some oe => some (oe, ctx)
    | none => parseObjNounPhrase? ctx sl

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
  -- Explicit self-from-zone (checked before `"other than"` so nothing interferes)
  if l == "this card from your graveyard" || l == "this card from your hand" ||
      l == "this card in your graveyard" || l == "this permanent from your graveyard" then
    return some (.this, ctx)
  -- Set difference (`"<A> other than <B>"`, e.g. `"Wizard token you control other than those cards"`)
  -- When `<A>` contains `"target "` and `<B>` is `"that creature"`/`"that permanent"`, apply `.otherThan .triggerSubject`
  -- directly to the target domain (e.g. `Pawpatch Recruit`) before pushing the target slot so `bStr` isn't captured by `<A>`.
  if let some (aStr, bStr) := sl.splitFirstLow? " other than " then
    let bLow := lower bStr
    if (lower aStr).contains "target " && (bLow == "that creature" || bLow == "that permanent") then
      if let some slot0 := parseTargetSlot aStr then
        let exclRef : ObjectRef :=
          match ctx.lastSubject? with
          | some (.target i) => .target i
          | some (.stepObjects v) => .stepVar v
          | _ => .triggerSubject
        let dom' :=
          match slot0.domain with
          | .object zs (.all ps) => .object zs (ObjectPred.andAll (rankObjectPreds (ps.push (.otherThan exclRef))))
          | .object zs p => .object zs (ObjectPred.andAll (rankObjectPreds #[p, .otherThan exclRef]))
          | other => other
        let (idx, ctx1) := ctx.pushTargetSlot { slot0 with domain := dom' }
        return some (.target idx, { ctx1 with lastTargetSlot? := some idx, lastSubject? := some (.target idx) })
    if bLow == "those cards" || bLow == "it" || bLow == "them" || bLow == "that token" || bLow == "that creature" ||
        bLow.startsWith "the objects from step " then
      let aCtx :=
        if bLow.startsWith "the objects from step " && lower aStr == "those cards" then
          { ctx with lastActionVar? := some ⟨0⟩ }
        else ctx
      if let some (aObj, ctx1) := parseObjWithCtx aCtx aStr then
        if let some (bObj, ctx2) := parseObjWithCtx ctx1 bStr then
          return some (.diff aObj bObj, ctx2)
  if let some res := parseObjLinkedAndSpecial? ctx sl then
    return some res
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
      let pred0? : Option ObjectPred :=
        (parseNounPhrase predStr).map (·.filter.pred)
          |>.orElse (fun _ => (CardSubtype.ofOracle? predStr).map fun sub => .hasSubtype (.literal sub))
      if let some pred0 := pred0? then
        let pred' :=
          if ctx.lastActionVar?.isNone && ctx.lastPlayer?.isNone then pred0
          else
            let tr : ExprTransform := {
              onObjectPred := fun (p : ObjectPred) =>
                let p : ObjectPred :=
                  match p, ctx.lastActionVar? with
                  | .sameAs (.stepVar _), some v => .sameAs (.stepVar v)
                  | _, _ => p
                match p, ctx.lastPlayer? with
                | .ownedBy { relation := .anyPlayer, pred := .thatPlayer }, some lp => .ownedBy (.ofExpr lp)
                | _, _ => p
            }
            tr.mapObjectPred pred0
        return some (.filter baseObj pred', ctx)
  -- `"<np> other than those cards/objects"` (`Command the Stage`) — skip target phrases (`Secret Invasion`)
  if !l.contains "target " then
    if let some (npStr, exclStr) := sl.splitLastLow? " other than " then
      if lower exclStr != "the chosen permanent" then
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
            let predAtoms := match np.filter.pred with
              | .all ps => #[.otherThan exclRef] ++ ps
              | p => #[.otherThan exclRef, p]
            return some (.inZones np.filter.zones (ObjectPred.andAll predAtoms), ctx)
  -- `"for each opponent, up to one target creature that player controls"` (`Hapatra`, `Celebrate the Mountain-king`, `Windgrace's Judgment`)
  if sl.startsWithLow "for each opponent, " || sl.startsWithLow "for each player, " ||
      sl.startsWithLow "for any number of opponents, " || sl.startsWithLow "for any number of players, " then
    if let some slot := parseTargetSlot s then
      let (_, ctx1) := ctx.pushTargetSlot slot
      return some (.allTargets, ctx1)
  -- Multi-slot target list (`Decimate`: `"target artifact, target creature, target enchantment, and target land"`)
  if (s.contains ',' || (s.splitOn " and ").length >= 3) && l.contains "target " then
    if let some spec := parseTargetSpec s then
      if spec.slots.size >= 2 then
        let base := ctx.slots.size
        let mut cAcc := ctx
        for sl in spec.slots do
          let (_, cNext) := cAcc.pushTargetSlot sl
          cAcc := cNext
        for cc in spec.crossSlotConstraints do
          cAcc := { cAcc with crossConstraints := cAcc.crossConstraints.push { cc with slots := cc.slots.map (· + base) } }
        return some (.allTargets, { cAcc with lastSubject? := some .allTargets })
  -- Union `"<self/anaph/in-zone> and <target/anaph>"` (`U.S.S. Defiant`: `"it and up to one target creature you control"`, `Kang`: `"this permanent and that creature"`, `Cloak and Dagger`: `"nonland card in that player's hand and up to one target creature target opponent controls"`)
  if let some (lhsU, rhsU) := sl.splitFirstLow? " and " then
    let lhsLow := lower lhsU
    let rhsLow := lower rhsU
    let lhsIsSelfOrAnaph :=
      DiscourseCtx.isSelfPhrase lhsLow || lhsLow == "it" || lhsLow == "that creature" ||
      lhsLow == "that permanent" || lhsLow == "target"
    let lhsIsInZone := lhsLow.contains " in " && !lhsLow.contains "target "
    let lhsIsTarget := lhsLow.contains "target " && rhsLow.contains "target "
    let rhsIsObjUnion :=
      rhsLow.contains "target " || rhsLow == "that creature" || rhsLow == "that permanent" ||
      rhsLow == "it" || DiscourseCtx.isSelfPhrase rhsLow
    if (lhsIsSelfOrAnaph || lhsIsInZone || lhsIsTarget) && rhsIsObjUnion then
      let lhsRes? : Option (ObjectExpr × DiscourseCtx) :=
        if DiscourseCtx.isSelfPhrase lhsLow then some (.this, ctx)
        else if lhsLow == "it" && ctx.lastSubject?.isNone then some (.this, ctx)
        else if lhsIsSelfOrAnaph then (ctx.resolveObjectAnaphor? lhsU).map (·, ctx)
        else parseObjWithCtx ctx lhsU
      if let some (aObj, ctx0) := lhsRes? then
        if let some (bObj, ctx1) := parseObjWithCtx ctx0 rhsU then
          return some (.union #[aObj, bObj], ctx1)
  -- Definite `"the <slot description>"` matching an already-allocated target slot (`Hog-Monkey Rampage`: `"the creature you control"`)
  if sl.startsWithLow "the " && !l.contains "target " && !ctx.slots.isEmpty then
    let afterThe := (s.drop 4).trimAscii.copy
    if let some np := parseNounPhrase ("a " ++ afterThe) then
      for i in [0 : ctx.slots.size] do
        if hi : i < ctx.slots.size then
          match ctx.slots[i].domain with
          | .object zs pred =>
            if zs == np.filter.zones && pred == np.filter.pred then
              return some (.target i, { ctx with lastSubject? := some (.target i) })
          | _ => pure ()
  -- Discourse-aware `"creatures that were blocked by <obj> this combat"` / `"creatures blocked by <obj>"` (`Ride Down`)
  for sep in #[" that were blocked by ", " that was blocked by ", " blocked by "] do
    if let some (basePart, rhsRaw) := sl.splitLastLow? sep then
      let rhsClean := (dropSuffixCI? rhsRaw " this combat").getD rhsRaw
      let obj? : Option ObjectExpr :=
        if lower rhsClean == "target" then some (.target 0)
        else ctx.resolveObjectAnaphor? rhsClean
      if let some refObj := obj? then
        if let some np := parseNounPhrase basePart then
          if !np.isTarget then
            let pred' := ObjectPred.andAll #[np.filter.pred, .combatRole (.blockedByObject refObj)]
            return some (.inZones np.filter.zones pred', ctx)
  -- Discourse-aware stat comparison suffix (`"each creature you control with power less than or equal to that land's power"` / `"creatures you control with power target's power or less"` / `"all creatures with power greater than target creature's power"` / `"all creatures with power greater than or equal to the chosen number"`)
  for (statW, sk) in #[(" with power ", StatKind.power), (" with toughness ", .toughness), (" with mana value ", .manaValue)] do
    if let some (basePart, boundPart) := sl.splitLastLow? statW then
      let bSl := LowerSlice.of boundPart
      let cmpAndVal? : Option (CmpOp × String) :=
        (bSl.dropPrefixLow? "less than or equal to ").map (.le, ·)
        |>.orElse (fun _ => (bSl.dropPrefixLow? "greater than or equal to ").map (.ge, ·))
        |>.orElse (fun _ => (bSl.dropPrefixLow? "less than ").map (.lt, ·))
        |>.orElse (fun _ => (bSl.dropPrefixLow? "greater than ").map (.gt, ·))
        |>.orElse (fun _ => (bSl.dropSuffixLow? " or less").map (.le, ·))
        |>.orElse (fun _ => (bSl.dropSuffixLow? " or greater").map (.ge, ·))
      if let some (op, valStr) := cmpAndVal? then
        let vSl := LowerSlice.of valStr
        let (rhsStat?, ctx1) : Option ValueExpr × DiscourseCtx := Id.run do
          if vSl.low == "the chosen number" then
            return (some (.stepMetric .chosenNumber (ctx.lastActionVar?.getD ⟨0⟩)), ctx)
          for (sfx, rsk) in #[("'s power", StatKind.power), ("'s toughness", .toughness), ("'s mana value", .manaValue)] do
            if let some objRaw := vSl.dropSuffixLow? sfx then
              if lower objRaw == "target" then
                return (some (.objectStat rsk (.target 0)), ctx)
              else if (lower objRaw).startsWith "target " then
                if let some (refObj, c1) := parseObjTargetAndNounPhrase? ctx (LowerSlice.ofClean objRaw) then
                  return (some (.objectStat rsk refObj), c1)
              else if let some refObj := ctx.resolveObjectAnaphor? objRaw then
                return (some (.objectStat rsk refObj), ctx)
          return (none, ctx)
        if let some rhsV := rhsStat? then
          if let some np := parseNounPhrase basePart then
            if !np.isTarget then
              let pred' := ObjectPred.andAll #[np.filter.pred, .stat sk op rhsV false]
              return some (.inZones np.filter.zones pred', ctx1)
  match parseObjTargetAndNounPhrase? ctx sl with
  | some res => return some res
  | none =>
    if let some (lhsU, rhsU) := sl.splitFirstLow? " and " then
      if let some (aObj, ctx0) := parseObjWithCtx ctx lhsU then
        if let some (bObj0, ctx1) := parseObjWithCtx ctx0 rhsU then
          let (ctxFinal, bObj) : DiscourseCtx × ObjectExpr :=
            match aObj, bObj0 with
            | .target idx, .inZones zb predB =>
              let ctxFixed :=
                if hidx : idx < ctx1.slots.size then
                  match ctx1.slots[idx].domain with
                  | .object z0 pred0 =>
                    if z0 == .battlefield && zb != .battlefield && (lower lhsU).endsWith " card" then
                      { ctx1 with slots := ctx1.slots.set idx { ctx1.slots[idx] with domain := .object zb pred0 } hidx }
                    else ctx1
                  | _ => ctx1
                else ctx1
              let tr : ExprTransform := {
                onObjectPred := fun
                  | .otherThan .this => .otherThan (.target idx)
                  | .shares ch .triggerSubject => .shares ch (.target idx)
                  | .shares ch .this => .shares ch (.target idx)
                  | p => p
              }
              let predB' :=
                match tr.mapObjectPred predB with
                | .all ps =>
                  if ps.contains (.isKind .card) && ps.contains (.otherThan (.target idx)) then
                    let cardPs := ps.filter (· == .isKind .card)
                    let nonCardPs := ps.filter (· != .isKind .card)
                    .all (cardPs ++ nonCardPs)
                  else .all ps
                | other => other
              (ctxFixed, .inZones zb predB')
            | _, _ => (ctx1, bObj0)
          match aObj, bObj with
          | .inZones za (.hasType ta), .inZones zb (.hasType tb) =>
            if za == zb then return some (.inZones za (.any #[.hasType ta, .hasType tb]), ctxFinal)
          | _, _ => pure ()
          return some (.union #[aObj, bObj], ctxFinal)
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
  if l == "any other target" || l == "another target" then
    if ctx.slots.size > 0 then
      let (idx, ctx1) := ctx.pushTargetSlot { domain := .anyTarget .any }
      let ctx' := { ctx1 with crossConstraints := ctx1.crossConstraints.push { slots := #[idx - 1, idx], relation := .distinct } }
      return some (.targetSlot idx, ctx')
    else
      let (idx, ctx') := ctx.pushTargetSlot { domain := .anyTarget (.otherThan .this) }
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
  if l == "each opponent and each battle they protect" then
    return some (.both (.inZones .battlefield (.all #[.hasType .battle, .protectedBy .opponent])) .opponents, ctx)
  if l == "each opponent and each creature they control" then
    return some (.both (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .opponent])) .opponents, ctx)
  if l == "the player or planeswalker it's attacking" ||
      l == "the player or planeswalker this creature is attacking" ||
      l == "the player or planeswalker this permanent is attacking" then
    return some (.defendingTargetOf .this, ctx)
  if l == "the player or planeswalker that creature is attacking" ||
      l == "the player or planeswalker that permanent is attacking" ||
      l == "the player or planeswalker that attacking creature is attacking" then
    return some (.defendingTargetOf .triggerSubject, ctx)
  -- `"<who> or a planeswalker that player controls"` (`Vial Smasher the Fierce`)
  if let some (whoStr, _) := sl.splitFirstLow? " or a planeswalker that player controls" then
    if let some (pe, ctx') := parsePlayerWithCtx ctx whoStr then
      return some (.playerOrControlledPlaneswalker pe, ctx')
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
  -- Single target slot (`"target creature"`, `"target player"`, `"up to two targets"`, `"each of up to two other targets"`, `"target creature or planeswalker"`, etc.)
  if l.contains "target " || sl.endsWithLow " target" || sl.endsWithLow " targets" then
    let sSlot := (sl.dropPrefixLow? "each of ").getD s
    if let some slot0 := parseTargetSlot sSlot then
      let (slot, otherDistinct) : TargetSlot × Bool :=
        if ctx.slots.size > 0 && !l.contains "other than this" then
          match slot0.domain with
          | .anyTarget (.otherThan .this) => ({ slot0 with domain := .anyTarget .any }, true)
          | _ => (slot0, false)
        else (slot0, false)
      let (idx, ctx1) := ctx.pushTargetSlot slot
      let ctx' :=
        if otherDistinct && idx > 0 then
          { ctx1 with crossConstraints := ctx1.crossConstraints.push { slots := #[idx - 1, idx], relation := .distinct } }
        else ctx1
      match slot.domain, slot.count with
      | .player _, .exact 1 | .player _, .upTo 1 => return some (.players (.target idx), ctx')
      | .player _, _ => return some (if idx > 0 then .players (.target idx) else .allTargets, ctx')
      | _, .exact 1 | _, .upTo 1 => return some (.targetSlot idx, ctx')
      | _, _ => return some (if idx > 0 then .targetSlot idx else .allTargets, ctx')
  -- Player recipient (`"you"`, `"each opponent"`, `"each player"`, `"its controller"`, `"that player"`, ...)
  if let some (pe, ctx') := parsePlayerWithCtx ctx s then
    return some (.players pe, ctx')
  -- Object recipient (`"each creature"`, `"each attacking creature"`, `"it"`, `"this creature"`, ...)
  if let some (oe, ctx') := parseObjWithCtx ctx s then
    match oe with
    | .target idx => return some (.targetSlot idx, ctx')
    | .allTargets => return some (.allTargets, ctx')
    | _ => return some (.objects oe, ctx')
  return none


end Mtg.Engine.Parser
