import Mtg.Engine.Card.Parser.SearchLibraryGrammar
import Mtg.Engine.Card.Parser.RefObjValue

/-!
# Stage-4b-ii Library Inspection & Search Grammar (CR 701.23)

Re-exports `SearchLibraryGrammar` (`parseSearchLibrarySeq?`,
`parseRestPlacement?`) alongside the decomposed compositional sub-grammar for
`InspectLibrarySpec` (`"look at the top N"`, `"reveal the top N"`,
`"reveal/exile cards from the top of ... until ..."`, `"mill N cards. Put ...
from among them ..."`, `"separate them into two piles"`, `"exile all but the
bottom card"`, `"choose N cards from outside the game"`).
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### `InspectLibrarySpec` Decomposed Helpers -/

private def stripCardKindPred : ObjectPred → ObjectPred
  | .isKind .card => .anyObject
  | .all ps =>
    let kept := ps.filter (· != .isKind .card)
    match kept.toList with
    | [] => .anyObject
    | [p] => p
    | _ => .all kept
  | other => other

/-- Parse `"You may choose/reveal [exactly] N card(s) ... from outside the game"`
(`Extrapolate the Impossible`). -/
@[noinline] private def parseInspectOutsideGame? (ctx : DiscourseCtx) (sents : Array String) (idx : Nat)
    (s0 l0 : String) : Option (Instruction × Nat × DiscourseCtx) := Id.run do
  let outsideRest? :=
    (pDropPrefixCI? s0 "you may choose ").orElse fun _ =>
    (pDropPrefixCI? s0 "choose ").orElse fun _ =>
    (pDropPrefixCI? s0 "you may reveal exactly ").orElse fun _ =>
    (pDropPrefixCI? s0 "you may reveal ").orElse fun _ =>
    pDropPrefixCI? s0 "reveal exactly "
  let some r := outsideRest? | return none
  if !(pLower r).contains "from outside the game" then return none
  let isOpt := l0.startsWith "you may "
  let ws := pWords r
  let n := (ws[0]?.bind parseNatWord?).getD 1
  let mut action : InspectAction := .none
  let mut consumed : Nat := 1
  let mut ctx1 := ctx
  let mut chooser : PlayerExpr := .you
  if h : idx + consumed < sents.size then
    let s1Clean := pClean sents[idx + consumed]
    let s1Low := pLower s1Clean
    if let some (whoStr, _) := pSplitFirstCI? s1Clean " chooses one of them" then
      let wLow := pLower whoStr
      if wLow == "an opponent" || wLow == "opponent" then
        chooser := .opponents
      else if let some (p, c2) := parsePlayerWithCtx ctx1 whoStr then
        chooser := p
        ctx1 := c2
      consumed := consumed + 1
    else if s1Low.contains "chooses one of them" then
      chooser := .opponents
      consumed := consumed + 1
  if h : idx + consumed < sents.size then
    let sNext := pClean sents[idx + consumed]
    let putRest? :=
      (pDropPrefixCI? sNext "you put ").orElse (fun _ => pDropPrefixCI? sNext "put ")
    if let some takeRest := putRest? then
      if let some (whatPart, destPart) := pSplitFirstCI? takeRest " from among them " then
        let (cnt, fRaw0) := (parseExprCountRange? whatPart).getD (.exact (.const 1), whatPart)
        let fRaw := ((pDropSuffixCI? fRaw0 " card(s)").orElse fun _ =>
          (pDropSuffixCI? fRaw0 " cards").orElse fun _ => pDropSuffixCI? fRaw0 " card") |>.getD fRaw0
        let pred :=
          if pLower fRaw == "permanent" || fRaw.isEmpty then .anyObject
          else (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred) |>.getD .anyObject
        if let some (dest, mods, c2) := parseDestZoneWithMods? ctx1 destPart then
          action := .takeMatching pred cnt dest mods
          ctx1 := c2
          consumed := consumed + 1
      else if let some destPart := pDropPrefixCI? takeRest "that card " then
        if let some (dest, mods, c2) := parseDestZoneWithMods? ctx1 destPart then
          action := .takeMatching .anyObject (.exact (.const 1)) dest mods
          ctx1 := c2
          consumed := consumed + 1
  let core : Instruction := .player (.inspectLibrary {
    source := .outsideTheGame .you n
    chooser
    action
    rest := .leaveInPlace
  })
  return some (if isOpt then .optional .you none core .noop else core, consumed, ctx1)

private structure InspectSourceParse where
  source : InspectSource
  ctx : DiscourseCtx
  inlinePiles? : Option String := none
  inlineAction? : Option String := none
  inlineRest? : Option RestPlacement := none
  inlineMoveAll? : Option (DestZoneSpec × MoveMods) := none

/-- Parse `"Look at / Reveal the top <N> card(s) of <player>'s library ..."`. -/
@[noinline] private def parseInspectTopCardsSource? (ctx : DiscourseCtx) (s0 : String) :
    Option InspectSourceParse := Id.run do
  let (ctx0, topRest?) : DiscourseCtx × Option (Bool × String) :=
    match pDropPrefixCI? s0 "look at the top " with
    | some r => (ctx, some (false, r))
    | none =>
      match pDropPrefixCI? s0 "reveal the top " with
      | some r => (ctx, some (true, r))
      | none =>
        match pSplitFirstCI? s0 " reveals the top " with
        | some (wStr, r) =>
          match parsePlayerWithCtx ctx wStr with
          | some (p, c) => ({ c with lastPlayer? := some p }, some (true, r))
          | none => (ctx, none)
        | none =>
          match pSplitFirstCI? s0 " looks at the top " with
          | some (wStr, r) =>
            match parsePlayerWithCtx ctx wStr with
            | some (p, c) => ({ c with lastPlayer? := some p }, some (false, r))
            | none => (ctx, none)
          | none => (ctx, none)
  if topRest?.isNone then
    let lookOrRev? : Option (Bool × String) :=
      (pDropPrefixCI? s0 "look at ").map (false, ·)
      |>.orElse fun _ => (pDropPrefixCI? s0 "reveal ").map (true, ·)
    if let some (rev, rLook) := lookOrRev? then
      if let some (cntPart, libPart) := (pSplitFirstCI? rLook " cards from the top of ").orElse
          (fun _ => pSplitFirstCI? rLook " card from the top of ") then
        let cnt? : Option ValueExpr :=
          if pLower (pClean cntPart) == "that many" then some .eventAmount
          else (parseCountVal? cntPart).orElse (fun _ => parseValueExpr cntPart)
        if let some cnt := cnt? then
          let whoRaw := (pDropSuffixCI? libPart " library").getD libPart
          if let some (who, c1) := parsePossessivePlayerWithCtx ctx whoRaw then
            return some { source := .topCards who cnt rev, ctx := { c1 with lastPlayer? := some who } }
  let some (rev, r00) := topRest? | return none
  let ctx := ctx0
  let mut inlineRest? : Option RestPlacement := none
  let mut inlineMoveAll? : Option (DestZoneSpec × MoveMods) := none
  let (r01, exFaceDown) :=
    match (pDropSuffixCI? r00 " and exile them face down").orElse
        (fun _ => (pDropSuffixCI? r00 ", then exile them face down").orElse
          (fun _ => (pDropSuffixCI? r00 ", then exile those cards face down").orElse
            (fun _ => (pDropSuffixCI? r00 " and exile those cards face down").orElse
              (fun _ => (pDropSuffixCI? r00 " and exile it face down").orElse
                (fun _ => pDropSuffixCI? r00 ", then exile it face down"))))) with
    | some a => (a, true)
    | none => (r00, false)
  if exFaceDown then
    inlineMoveAll? := some (.exile, { enterFaceDown := true, controllerMayLookAt := !rev })
  let (r01b, backAnyOrder) :=
    match pDropSuffixCI? r01 ", then put them back in any order" with
    | some a => (a, true)
    | none => (r01, false)
  if backAnyOrder then
    inlineRest? := some .topAnyOrder
  let (r0, inlAct?) :=
    let cands : Array (String × String) := #[
      (", put ", "put "), (", exile ", "exile "), (", cloak ", "cloak "),
      (", then put ", "put "), (", then exile ", "exile "), (", then cloak ", "cloak ")
    ].filterMap fun (sep, pfx) =>
      (pSplitFirstCI? r01b sep).map fun (a, b) =>
        let b' := match pSplitFirstCI? b ", then shuffle" with
          | some (b1, _) => b1
          | none => b
        (a, pfx ++ b')
    match cands.foldl (fun (best : Option (String × String)) cur =>
        match best with
        | none => some cur
        | some b => if cur.1.length < b.1.length then some cur else some b) none with
    | some (a, act) => (a, some act)
    | none => (r01b, none)
  if (pLower r01b).endsWith ", then shuffle" && inlAct?.isSome then
    inlineRest? := some .shuffleIntoLibrary
  let (r, sepPart?) :=
    match pSplitFirstCI? r0 " and separate them into " with
    | some (a, b) => (a, some b)
    | none => (r0, none)
  let (rNoWhere, topWhereX?) : String × Option ValueExpr :=
    match pSplitFirstCI? r ", where x is " with
    | some (a, b) => (a, parseValueWithCtx ctx (replaceCardNameOutsideQuotes b ctx.cardName "this permanent"))
    | none => (r, none)
  if let some (cntPart, libPart) := (pSplitFirstCI? rNoWhere " cards of ").orElse
      (fun _ => pSplitFirstCI? rNoWhere " card of ") then
    let cnt0 :=
      if cntPart.isEmpty then .const 1
      else (parseCountVal? cntPart).getD (.const 1)
    let cnt := match topWhereX?, cnt0 with | some wv, .chosenX => wv | _, v => v
    let whoRaw := (pDropSuffixCI? libPart " library").getD libPart
    if let some (who, c1) := parsePossessivePlayerWithCtx ctx whoRaw then
      return some {
        source := .topCards who cnt rev
        ctx := c1
        inlinePiles? := sepPart?
        inlineAction? := inlAct?
        inlineRest?
        inlineMoveAll?
      }
  else if let some libPart := pDropPrefixCI? rNoWhere "card of " then
    let whoRaw := (pDropSuffixCI? libPart " library").getD libPart
    if let some (who, c1) := parsePossessivePlayerWithCtx ctx whoRaw then
      return some {
        source := .topCards who (.const 1) rev
        ctx := c1
        inlinePiles? := sepPart?
        inlineAction? := inlAct?
        inlineRest?
        inlineMoveAll?
      }
  return none

/-- Parse `"Reveal/Exile cards from the top of <player>'s library until ..."`. -/
@[noinline] private def parseInspectRevealUntilSource? (ctx : DiscourseCtx) (s0 : String) :
    Option InspectSourceParse := Id.run do
  let ruInfo? : Option (Bool × Option String × String) :=
    match pDropPrefixCI? s0 "reveal cards from the top of " with
    | some r => some (false, none, r)
    | none =>
      match pDropPrefixCI? s0 "exile cards from the top of " with
      | some r => some (true, none, r)
      | none =>
        match pSplitFirstCI? s0 " exiles cards from the top of " with
        | some (wStr, r) => some (true, some wStr, r)
        | none =>
          match pSplitFirstCI? s0 " reveals cards from the top of " with
          | some (wStr, r) => some (false, some wStr, r)
          | none => none
  let some (exileWhile, subjWho?, r) := ruInfo? | return none
  let ctxSubj :=
    match subjWho? with
    | some wStr =>
      match parsePlayerWithCtx ctx wStr with
      | some (p, c) => { c with lastPlayer? := some p }
      | none => ctx
    | none => ctx
  let some (libPart, untilPart0) := (pSplitFirstCI? r " library until you reveal ").orElse
      (fun _ => (pSplitFirstCI? r " library until you exile ").orElse
        (fun _ => (pSplitFirstCI? r " library until they have exiled ").orElse
          (fun _ => (pSplitFirstCI? r " library until you have exiled ").orElse
            (fun _ => (pSplitFirstCI? r " library until they exile ").orElse
              (fun _ => (pSplitFirstCI? r " library until they reveal ").orElse
                (fun _ => (pDropPrefixCI? r "it until you reveal ").map ("your", ·) |>.orElse
                  (fun _ => (pDropPrefixCI? r "it until you exile ").map ("your", ·)))))))) | return none
  let some (who, c1) := parsePossessivePlayerWithCtx ctxSubj libPart | return none
  -- Peel optional inline `", put ..."` (`Synthetic Destiny`) / `", then puts ..."` (`Consuming Aberration`) and `", where X is <V>"` (`Dack Fayden`)
  let (untilPart1, ruInlineAct?) :=
    match pSplitFirstCI? untilPart0 ", put " with
    | some (a, b) => (a, some ("put " ++ b))
    | none =>
      match (pSplitFirstCI? untilPart0 ", then puts ").orElse (fun _ => pSplitFirstCI? untilPart0 ", then put ") with
      | some (a, b) => (a, some ("put " ++ b))
      | none => (untilPart0, none)
  let (untilPart2, whereXVal?) : String × Option ValueExpr :=
    match pSplitFirstCI? untilPart1 ", where x is " with
    | some (a, b) => (a, parseValueWithCtx c1 b)
    | none => (untilPart1, none)
  let untilPart := (pDropSuffixCI? untilPart2 " this way").getD untilPart2
  let uLow := pLower (pClean untilPart)
  if uLow == "a card of the chosen kind" || uLow == "a card matching the chosen kind" then
    let v := c1.lastActionVar?.getD ⟨0⟩
    return some {
      source := .revealUntil who (.matchesChosenLandOrNonland v) (.const 1) exileWhile
      ctx := { c1 with lastPlayer? := some who }
      inlineAction? := ruInlineAct?
    }
  if exileWhile then
    if let some mvRest := pDropPrefixCI? untilPart "cards with total mana value " then
      if let some (.ge, v) := parseCmpBound? mvRest then
        return some {
          source := .exileUntilTotalMv who v
          ctx := { c1 with lastPlayer? := some who }
          inlineAction? := ruInlineAct?
        }
  -- Multi-item disjunction `"a <A> card, a <B> card, or a <C> card"` (`An Unearthly Child`)
  if ((pLower untilPart).startsWith "a " || (pLower untilPart).startsWith "an ") &&
      ((pLower untilPart).contains ", or a " || (pLower untilPart).contains ", or an ") then
    if let some np := parseNounPhrase untilPart then
      return some {
        source := .revealUntil who (stripCardKindPred np.filter.pred) (.const 1) exileWhile
        ctx := { c1 with lastPlayer? := some who }
        inlineAction? := ruInlineAct?
      }
  -- Parse `"<count> <pred> card(s)"`
  let mut uCore := untilPart
  for sfx in #[" card cards", " card card", " cards", " card"] do
    if pLower uCore == "permanent card" then break
    if let some b := pDropSuffixCI? uCore sfx then
      uCore := if (sfx == " card card" || sfx == " card cards") && pLower b == "permanent" then "permanent card" else b
      break
  let (mCnt0, predStr) : ValueExpr × String :=
    if let some rest := (pDropPrefixCI? uCore "a ").orElse (fun _ => pDropPrefixCI? uCore "an ") then
      (.const 1, rest)
    else if let some (vPart, pPart) := pSplitLastCI? uCore " creature" then
      if vPart.isEmpty then (.const 1, uCore)
      else
        let v := (c1.resolveStepMetric? vPart).orElse (fun _ => parseCountVal? vPart) |>.getD (.const 1)
        (v, ("creature " ++ pPart).trimAscii.copy)
    else
      let ws := pWords uCore
      if hws : ws.size >= 2 then
        match parseCountVal? ws[0] with
        | some v => (v, String.intercalate " " (ws.extract 1 ws.size).toList)
        | none => (.const 1, uCore)
      else (.const 1, uCore)
  let mCnt0Resolved :=
    match whereXVal?, mCnt0 with
    | some wv, .chosenX => wv
    | _, v => v
  let sharesSacPred? : Option ObjectPred :=
    match pSplitFirstCI? predStr " that shares a creature type with " with
    | some (headStr, refStr) =>
      let rLow := pLower refStr
      if rLow == "the sacrificed creature" || rLow == "that creature" || rLow == "it" then
        let refObj : ObjectExpr :=
          match c1.lastActionVar? with
          | some v => .stepObjects v
          | none => .triggerSubject
        let headPred : ObjectPred :=
          let hClean := pClean headStr
          if pLower hClean == "creature" || pLower hClean == "creature card" then .hasType .creature
          else (parseNounPhrase hClean).map (·.filter.pred) |>.getD (.hasType .creature)
        some (.all #[headPred, .shares .creatureType refObj])
      else none
    | none => none
  let rawPred0 :=
    match sharesSacPred? with
    | some sp => sp
    | none =>
      if predStr.isEmpty then .anyObject
      else if (pLower predStr).endsWith "card" || (pLower predStr).endsWith "cards" then
        (parseNounPhrase predStr).map (·.filter.pred) |>.getD .anyObject
      else
        (parseNounPhrase (predStr ++ " card")).map (·.filter.pred)
          |>.orElse (fun _ => (parseNounPhrase predStr).map (·.filter.pred))
          |>.getD .anyObject
  let (rawPred, mCnt) : ObjectPred × ValueExpr :=
    match c1.lastActionVar? with
    | some v =>
      let pLow := pLower predStr
      if pLow.contains "of the chosen type" || pLow.contains "of that type" then
        let subTr : ExprTransform := {
          onSubtypeRef := fun | .chosenOnSource => .fromStep v | sr => sr
        }
        (subTr.mapObjectPred rawPred0, subTr.mapValueExpr mCnt0Resolved)
      else (rawPred0, mCnt0Resolved)
    | none => (rawPred0, mCnt0Resolved)
  return some {
    source := .revealUntil who (stripCardKindPred rawPred) mCnt exileWhile
    ctx := { c1 with lastPlayer? := some who }
    inlineAction? := ruInlineAct?
  }

/-- Parse `"Mill N cards"` followed by `"from among them/the milled cards/those cards"`. -/
@[noinline] private def parseInspectMillSource? (ctx : DiscourseCtx) (sents : Array String) (idx : Nat)
    (s0 l0 : String) : Option InspectSourceParse := Id.run do
  if !(l0.startsWith "mill " || l0.startsWith "you mill " || l0.contains " mills ") then return none
  let hasFromAmong (t : String) : Bool :=
    t.contains "from among them" || t.contains "from among the milled cards" ||
    t.contains "from among those cards" || t.contains "revealed this way" ||
    ((t.contains "put " || t.contains "puts ") && t.contains "milled this way")
  let hasNextFromAmong :=
    match sents[idx + 1]? with
    | some s1 => hasFromAmong (pLower s1)
    | none => false
  if !(hasNextFromAmong || hasFromAmong l0) then return none
  let (millHead, millInlineRest?) :=
    match pSplitFirstCI? s0 ", then " with
    | some (a, b) => (a, some b)
    | none => (s0, none)
  let some (who, cntStr, c1) :=
    (match (pDropPrefixCI? millHead "mill ").orElse (fun _ => pDropPrefixCI? millHead "you mill ") with
    | some r => some (PlayerExpr.you, r, ctx)
    | none =>
      match pSplitFirstCI? millHead " mills " with
      | some (wStr, r) =>
        match parsePlayerWithCtx ctx wStr with
        | some (w, c) => some (w, r, c)
        | none => none
      | none => none)
    | return none
  let nStr := ((pDropSuffixCI? cntStr " cards").orElse fun _ => pDropSuffixCI? cntStr " card") |>.getD cntStr
  let some cnt := parseCountVal? nStr | return none
  return some {
    source := .millCards who cnt
    ctx := c1
    inlineAction? := millInlineRest?
  }

/-- Parse pile-split follow-up sentences (`Fact or Fiction` / `Riddles in the Dark`). -/
@[noinline] private def parseInspectPileSplit (ctxIn : DiscourseCtx) (sents : Array String)
    (idx consumedIn : Nat) (src : InspectSource) (pileDesc : String)
    (restPlaceIn : RestPlacement) : Instruction × Nat × DiscourseCtx := Id.run do
  let isFaceDownUp := (pLower pileDesc).contains "face-down"
  let mut splitter : PlayerExpr := if isFaceDownUp then .you else .opponents
  let mut chooser : PlayerExpr := if isFaceDownUp then .opponents else .you
  let mut d1 : DestZoneSpec := .hand .controller
  let mut d2 : DestZoneSpec := .graveyard
  let mut ctx1 := ctxIn
  let mut consumed := consumedIn
  let mut restPlace := restPlaceIn
  if h : idx + consumed < sents.size then
    let s1 := pClean sents[idx + consumed]
    if (pLower s1).contains "chooses one of the piles" || (pLower s1).contains "chooses one of those piles" then
      if (pLower s1).startsWith "an opponent" then
        chooser := .opponents; splitter := .you
      else if (pLower s1).startsWith "you" then
        chooser := .you; splitter := .opponents
      consumed := consumed + 1
  if h : idx + consumed < sents.size then
    let s2 := pClean sents[idx + consumed]
    if let some pRest := (pDropPrefixCI? s2 "put that pile ").orElse (fun _ => pDropPrefixCI? s2 "put one pile ") then
      if let some (dest1Str, dest2Str) := pSplitFirstCI? pRest " and the other " then
        if let some (dd1, _, c2) := parseDestZoneWithMods? ctx1 dest1Str then
          d1 := dd1; ctx1 := c2
        if let some (dd2, _, c3) := parseDestZoneWithMods? ctx1 dest2Str then
          d2 := dd2; ctx1 := c3
        consumed := consumed + 1
  if h : idx + consumed < sents.size then
    if let some rp := parseRestPlacement? sents[idx + consumed] then
      restPlace := rp
      consumed := consumed + 1
  let action : InspectAction := .splitIntoPiles splitter chooser 2 d1 d2 isFaceDownUp
  return (.player (.inspectLibrary { source := src, action, rest := restPlace }), consumed, ctx1)

private def adjustInspectDest (byRevealer : Bool) (destRaw : String) (d : DestZoneSpec) :
    DestZoneSpec :=
  if byRevealer && d == .battlefield .controller && !(pLower destRaw).contains "under your" then
    .battlefield .owner
  else d

@[noinline] private def parseInspectSpecialAction? (s l : String) (byRevealer : Bool)
    (c : DiscourseCtx) : Option (InspectAction × DiscourseCtx) := Id.run do
  -- `"Assimilate that card"` / `"Assimilate it"` (`The Borg Queen`)
  if l == "assimilate that card" || l == "assimilate it" then
    return some (.moveAll (.battlefield .controller) { assimilateOnEnter := true }, c)
  -- `"Assimilate one of the <pred> revealed this way"` (`Gift of Perfection`)
  if let some aRest := pDropPrefixCI? s "assimilate one of the " then
    if let some predPart0 := pDropSuffixCI? aRest " revealed this way" then
      let predPart :=
        ((pDropSuffixCI? predPart0 " cards").orElse fun _ => pDropSuffixCI? predPart0 " card") |>.getD predPart0
      let rawPred := (parseNounPhrase predPart).map (·.filter.pred)
        |>.orElse (fun _ => (parseNounPhrase (predPart ++ " card")).map (·.filter.pred))
        |>.getD .anyObject
      return some (.takeMatching (stripCardKindPred rawPred) (.exact (.const 1)) (.battlefield .controller) { assimilateOnEnter := true } false false, c)
  -- `"If it's <pred>, you may [reveal it and ]put it <dest>"` (`Herald's Horn`, `Risen Reef`)
  if let some ifRest := (pDropPrefixCI? s "if it's ").orElse (fun _ => pDropPrefixCI? s "if it is ") then
    let revAndPut? : Option (String × String × Bool) :=
      (pSplitFirstCI? ifRest ", you may reveal it and put it ").map (fun (a, b) => (a, b, true))
      |>.orElse fun _ => (pSplitFirstCI? ifRest ", you may put it ").map (fun (a, b) => (a, b, false))
    if let some (predStr, putRest, doRev) := revAndPut? then
      let rawPred := (parseNounPhrase predStr).map (·.filter.pred) |>.getD .anyObject
      if let some (d, m, c2) := parseDestZoneWithMods? c putRest then
        return some (.takeMatching (stripCardKindPred rawPred) (.upTo (.const 1)) (adjustInspectDest byRevealer putRest d) m doRev false, c2)
  -- `"Put one of them <d1>, put one of them <d2>, and exile one of them"` (`Expressive Iteration`)
  -- and `"Put one of those cards <d1>, one <d2>, and one <d3>"` (`Telling Time`)
  if (l.startsWith "put one of them " || l.startsWith "put one of those cards ") &&
      (l.contains ", and exile one of them" || l.contains ", and put one of them " || l.contains ", and one ") then
    let segs := s.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    if segs.length >= 2 then
      let mut picks : Array (DestZoneSpec × MoveMods) := #[]
      let mut cCur := c
      let mut ok := true
      for seg0 in segs do
        let seg := (pDropPrefixCI? seg0 "and ").getD seg0
        let segLow := pLower seg
        if segLow == "exile one of them" then
          picks := picks.push (.exile, {})
        else
          let dStr? : Option String :=
            (pDropPrefixCI? seg "put one of them ").orElse fun _ =>
            (pDropPrefixCI? seg "put one of those cards ").orElse fun _ =>
            pDropPrefixCI? seg "one "
          match dStr? with
          | some dStr =>
            match parseDestZoneWithMods? cCur dStr with
            | some (d, m, cN) => picks := picks.push (d, m); cCur := cN
            | none => ok := false; break
          | none => ok := false; break
      if ok && !picks.isEmpty then
        return some (.sequentialPicks picks, cCur)
  -- `"For each of those colors, you may exile a card of that color from among the revealed cards"` (`Sanar, Innovative First-Year`)
  if l == "for each of those colors, you may exile a card of that color from among the revealed cards" then
    return some (.exileOnePerControlledColor { duration := .untilEndOfTurn, landsAllowed := false }, c)
  -- `"For each card type, you may put a card of that type from among the revealed cards <dest>"` (`Atraxa, Grand Unifier`)
  -- and `"For each card type, you may exile a card of that type from among them"` (`Portent of Calamity`)
  if l == "for each card type, you may exile a card of that type from among them" ||
      l == "for each card type, you may exile a card of that type from among the revealed cards" then
    return some (.takeOnePerCardType .exile, c)
  if let some destPart := pDropPrefixCI? s "for each card type, you may put a card of that type from among the revealed cards " then
    if let some (d, _, c2) := parseDestZoneWithMods? c destPart then
      return some (.takeOnePerCardType (adjustInspectDest byRevealer destPart d), c2)
  -- `Hurkyl, Master Wizard`: `"For each card type among <objs>, you may put a card of that type from among the revealed cards <dest>"`
  if let some amongRest := pDropPrefixCI? s "for each card type among " then
    if let some (objsPart, destPart) := pSplitFirstCI? amongRest ", you may put a card of that type from among the revealed cards " then
      let oLow := pLower (cleanClause objsPart)
      let ofObjs? : Option ObjectExpr :=
        if oLow == "noncreature spells you've cast this turn" ||
            oLow == "noncreature spells you cast this turn" ||
            oLow == "spells you've cast this turn matching noncreature permanent" ||
            oLow == "spells you've cast this turn matching noncreature permanents" then
          some (.filter (.spellsCastThisTurn .you) (.not (.hasType .creature)))
        else (parseObjWithCtx c objsPart).map Prod.fst
      if let (some ofObjs, some (d, _, c2)) := (ofObjs?, parseDestZoneWithMods? c destPart) then
        return some (.takeOnePerCardType (adjustInspectDest byRevealer destPart d) (some ofObjs), c2)
  -- `"Put one of those cards <dest> for each opponent[ goaded]"`
  if let some r := pDropPrefixCI? s "put one of those cards " then
    if let some (dStr, tail) := pSplitFirstCI? r " for each opponent" then
      if let some (d, m0, c2) := parseDestZoneWithMods? c dStr then
        let m := if (pLower tail).contains "goaded" then { m0 with goaded := true } else m0
        return some (.distributeEachOpponent (adjustInspectDest byRevealer dStr d) m, c2)
  return none

@[noinline] private def parseInspectMoveAllAction? (s : String) (byRevealer : Bool)
    (c : DiscourseCtx) : Option (InspectAction × DiscourseCtx) := Id.run do
  -- Filtered `"Put all/each <pred> revealed this way / milled this way / from among them <dest>"` (e.g. `Branching Timeline`, `Greensleeves`, `Grub's Command`)
  if let some rAllRev := (pDropPrefixCI? s "put all ").orElse (fun _ => pDropPrefixCI? s "put each ") then
    let allSplit? :=
      (pSplitFirstCI? rAllRev " revealed this way ").orElse fun _ =>
      (pSplitFirstCI? rAllRev " milled this way ").orElse fun _ =>
      pSplitFirstCI? rAllRev " from among them "
    if let some (predPart, destPart) := allSplit? then
      let pLow := pLower predPart
      if pLow != "cards" && pLow != "card" && pLow != "creature cards" && pLow != "creature card" then
        if let some np := parseNounPhrase predPart then
          if let some (d, m, c2) := parseDestZoneWithMods? c destPart then
            return some (.moveAll (adjustInspectDest byRevealer destPart d) m (stripCardKindPred np.filter.pred), c2)
  -- `"Exile that card"` (`Creative Technique`)
  if pLower s == "exile that card" then
    return some (.moveAll .exile {}, c)
  -- `"Put all of them <dest>"` / `"Put all [creature] cards revealed this way <dest>"` / `"Put that card <dest>"` / `"Put those creature/land cards <dest>"`
  let moveAllRest? : Option String :=
    (pDropPrefixCI? s "put all of them ").orElse fun _ =>
    (pDropPrefixCI? s "put all revealed cards ").orElse fun _ =>
    (pDropPrefixCI? s "put that card ").orElse fun _ =>
    (pDropPrefixCI? s "put those cards ").orElse fun _ =>
    (pDropPrefixCI? s "put those creature cards ").orElse fun _ =>
    (pDropPrefixCI? s "put those land cards ").orElse fun _ =>
    (match pDropPrefixCI? s "put all " with
    | some r =>
      match pSplitFirstCI? r " revealed this way " with
      | some (_, destPart) => some destPart
      | none => none
    | none => none)
  if let some r := moveAllRest? then
    if let some (d, m, c2) := parseDestZoneWithMods? c r then
      return some (.moveAll (adjustInspectDest byRevealer r d) m, c2)
  return none

@[noinline] private def parseInspectTakeMatchingAction? (s : String) (c : DiscourseCtx) :
    Option (InspectAction × DiscourseCtx) := Id.run do
  -- `"You may reveal <pred> card from among them and put it <dest>"` / `"[Reveal it and ]put <count> <pred> card(s) from among them/of them/the milled cards/those cards [at random] <dest>"`
  let mut revTaken := false
  let mut atRand := false
  let mut isMay := false
  let mut work := s
  if let some r := pDropPrefixCI? work "you may " then isMay := true; work := r
  if let some r := (pDropPrefixCI? work "reveal it and ").orElse (fun _ => pDropPrefixCI? work "reveal them and ") then
    revTaken := true; work := r
  if let some r := pDropPrefixCI? work "reveal " then
    if let some (whatPart, splitRest) := pSplitFirstCI? r " from among them, put all " then
      if let some (spDest1, restDest2) := pSplitFirstCI? splitRest " and the rest " then
        if let some (spPart0, d1Str) := pSplitFirstCI? spDest1 " revealed this way " then
          let (cnt0, fRaw0) := (parseExprCountRange? whatPart).getD (.upTo (.const 1), whatPart)
          let cnt := if isMay then match cnt0 with | .exact v => .upTo v | other => other else cnt0
          let fRaw :=
            if pLower fRaw0 == "permanent card" || pLower fRaw0 == "permanent cards" ||
                pLower fRaw0 == "permanent card(s)" then "permanent card"
            else ((pDropSuffixCI? fRaw0 " card(s)").orElse fun _ =>
              (pDropSuffixCI? fRaw0 " cards").orElse fun _ => pDropSuffixCI? fRaw0 " card") |>.getD fRaw0
          let rawPred :=
            if fRaw.isEmpty then .anyObject
            else (parseNounPhrase fRaw).map (·.filter.pred)
              |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
              |>.getD .anyObject
          let spPart := ((pDropSuffixCI? spPart0 " cards").orElse fun _ => pDropSuffixCI? spPart0 " card") |>.getD spPart0
          let spPred := (parseNounPhrase spPart).map (·.filter.pred) |>.getD .anyObject
          match parseDestZoneWithMods? c d1Str, parseDestZoneWithMods? c restDest2 with
          | some (sd, sm, c2), some (d2, m2, c3) =>
            let _ := c2
            return some (.takeMatching (stripCardKindPred rawPred) cnt d2 m2 true false none (some (stripCardKindPred spPred, sd, sm)), c3)
          | _, _ => pure ()
    if let some (whatPart, putPart) :=
        (pSplitFirstCI? r " from among them and put ").orElse
          (fun _ => (pSplitFirstCI? r " from among them, then put ").orElse
            (fun _ => (pSplitFirstCI? r " from among those cards and put ").orElse
              (fun _ => pSplitFirstCI? r " from among those cards, then put "))) then
      revTaken := true
      let destPart :=
        (pDropPrefixCI? putPart "the revealed cards ").orElse
          (fun _ => (pDropPrefixCI? putPart "the revealed card ").orElse
            (fun _ => (pDropPrefixCI? putPart "that card ").orElse
              (fun _ => (pDropPrefixCI? putPart "those cards ").orElse
                (fun _ => (pDropPrefixCI? putPart "it ").orElse
                  (fun _ => pDropPrefixCI? putPart "them "))))) |>.getD putPart
      let parseRevealItem (wStr : String) : ObjectPred × ExprCountRange :=
        let (cnt0, fRaw0) := (parseExprCountRange? wStr).getD (.upTo (.const 1), wStr)
        let cnt := if isMay then match cnt0 with | .exact v => .upTo v | other => other else cnt0
        let fRaw :=
          if pLower fRaw0 == "permanent card" || pLower fRaw0 == "permanent cards" ||
              pLower fRaw0 == "permanent card(s)" then "permanent card"
          else ((pDropSuffixCI? fRaw0 " card(s)").orElse fun _ =>
            (pDropSuffixCI? fRaw0 " cards").orElse fun _ => pDropSuffixCI? fRaw0 " card") |>.getD fRaw0
        let rawPred :=
          if fRaw.isEmpty then .anyObject
          else (parseNounPhrase fRaw).map (·.filter.pred)
            |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
            |>.getD .anyObject
        (stripCardKindPred rawPred, cnt)
      if let some (d, m, c2) := parseDestZoneWithMods? c destPart then
        if let some (w1, w2) := pSplitFirstCI? whatPart " and/or " then
          let (p1, c1r) := parseRevealItem w1
          let (p2, c2r) := parseRevealItem w2
          return some (.takeMatching p1 c1r d m revTaken false (some (p2, c2r, d, m)), c2)
        let (p1, c1r) := parseRevealItem whatPart
        return some (.takeMatching p1 c1r d m revTaken false, c2)
  if let some r := (pDropPrefixCI? work "put ").orElse (fun _ => pDropPrefixCI? work "return ") then
    -- Dual take in one sentence (`Bounty of Skemfar`):
    -- `"put <what1> from among them <dest1> and <what2> from among them <dest2>"`
    if let some (lhsTake, rhsTake) := pSplitFirstCI? r " and " then
      if (pLower lhsTake).contains " from among them" && (pLower rhsTake).contains " from among them" then
        let mkOne (part : String) : Option (ObjectPred × ExprCountRange × DestZoneSpec × MoveMods × DiscourseCtx) :=
          match pSplitFirstCI? part " from among them" with
          | some (wPart, dPart0) =>
            let dPart := dPart0.trimAscii.copy
            let (cnt0, fRaw0) : ExprCountRange × String :=
              if let some nv := parseCountVal? wPart then (.exact nv, "")
              else (parseExprCountRange? wPart).getD (.upTo (.const 1), wPart)
            let cnt : ExprCountRange := if isMay then match cnt0 with | .exact v => .upTo v | other => other else cnt0
            let fRaw :=
              if pLower fRaw0 == "permanent card" || pLower fRaw0 == "permanent cards" then "permanent card"
              else ((pDropSuffixCI? fRaw0 " card(s)").orElse fun _ =>
                (pDropSuffixCI? fRaw0 " cards").orElse fun _ => pDropSuffixCI? fRaw0 " card") |>.getD fRaw0
            let rawPred : ObjectPred :=
              if fRaw.isEmpty then .anyObject
              else (parseNounPhrase fRaw).map (·.filter.pred)
                |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
                |>.getD .anyObject
            (parseDestZoneWithMods? c dPart).map fun (d, m, c2) => (stripCardKindPred rawPred, cnt, d, m, c2)
          | none => none
        match mkOne lhsTake, mkOne rhsTake with
        | some (p1, c1r, d1, m1, _), some (p2, c2r, d2, m2, c3) =>
          return some (.takeMatching p1 c1r d1 m1 revTaken atRand (some (p2, c2r, d2, m2)), c3)
        | _, _ => pure ()
    -- `"Put any number of those <pred> cards <dest>"` (`Aurora Awakener`)
    if let some anyRest := pDropPrefixCI? r "any number of those " then
      let cardSplit? :=
        (pSplitFirstCI? anyRest " cards ").orElse fun _ => pSplitFirstCI? anyRest " card "
      if let some (predPart0, destPart) := cardSplit? then
        let predPart := if pLower predPart0 == "permanent" then "permanent card" else predPart0
        let rawPred :=
          if predPart.isEmpty then .anyObject
          else (parseNounPhrase predPart).map (·.filter.pred)
            |>.orElse (fun _ => (parseNounPhrase (predPart ++ " card")).map (·.filter.pred))
            |>.getD .anyObject
        if let some (d, m, c2) := parseDestZoneWithMods? c destPart then
          return some (.takeMatching (stripCardKindPred rawPred) .anyNumber d m revTaken atRand none none none none, c2)
    let fromSplit? :=
      (pSplitFirstCI? r " from among them").orElse fun _ =>
      (pSplitFirstCI? r " from among the milled cards").orElse fun _ =>
      (pSplitFirstCI? r " from among those cards").orElse fun _ =>
      (pSplitFirstCI? r " revealed this way").orElse fun _ =>
      (pSplitFirstCI? r " of those cards").orElse fun _ =>
      pSplitFirstCI? r " of them"
    if let some (whatPart0, destPart0) := fromSplit? then
      let mut whatPart := whatPart0
      let mut destPart := destPart0.trimAscii.copy
      let mut gc? : Option GroupTargetConstraint := none
      if let some (wPre, mvRest) := pSplitLastCI? whatPart " with total mana value " then
        let vStr? :=
          (pDropSuffixCI? mvRest " or less").orElse fun _ =>
          pDropPrefixCI? mvRest "less than or equal to "
        if let some vStr := vStr? then
          if let some v := parseValueExpr vStr then
            gc? := some (.totalManaValueAtMost v)
            whatPart := wPre
      else if let some wPre := pDropSuffixCI? whatPart " with different powers" then
        gc? := some .distinctPowers
        whatPart := wPre
      else if let some wPre := pDropSuffixCI? whatPart " with different names" then
        gc? := some .distinctNames
        whatPart := wPre
      if let some d := pDropPrefixCI? destPart "at random " then
        atRand := true; destPart := d
      if let some d := pDropPrefixCI? destPart "back " then
        destPart := d
      if let some w := pDropPrefixCI? whatPart "a random " then
        atRand := true; whatPart := "a " ++ w
      -- Dual `"a Saga card and/or a land card from among them <dest>"` (`Eivor, Wolf-Kissed`)
      if let some (w1, w2) := pSplitFirstCI? whatPart " and/or " then
        let w1Low := pLower w1
        if w1Low.endsWith " card" || w1Low.endsWith " cards" then
          if let some (d, m, c2) := parseDestZoneWithMods? c destPart then
            let parseOneWhat (wStr : String) : ObjectPred × ExprCountRange := Id.run do
              let (cnt0, fRaw0) := (parseExprCountRange? wStr).getD (.upTo (.const 1), wStr)
              let cnt := if isMay then match cnt0 with | .exact v => .upTo v | other => other else cnt0
              let mut fRaw := fRaw0
              for sfx in #[" card card(s)", " card(s)", " cards", " card"] do
                if pLower fRaw == "permanent card" || pLower fRaw == "permanent cards" then break
                if let some b := pDropSuffixCI? fRaw sfx then
                  fRaw := if (sfx == " card card(s)" || sfx == " card(s)") && pLower b == "permanent" then "permanent card" else b
                  break
              let rawPred :=
                if fRaw.isEmpty then .anyObject
                else (parseNounPhrase fRaw).map (·.filter.pred)
                  |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
                  |>.getD .anyObject
              return (stripCardKindPred rawPred, cnt)
            let (p1, c1r) := parseOneWhat w1
            let (p2, c2r) := parseOneWhat w2
            return some (.takeMatching p1 c1r d m revTaken atRand (some (p2, c2r, d, m)) none gc? none, c2)
      let (cnt0, fRaw0) : ExprCountRange × String :=
        if let some rAll := pDropPrefixCI? whatPart "all " then (.anyNumber, rAll)
        else if let some nv := parseCountVal? whatPart then (.exact nv, "")
        else (parseExprCountRange? whatPart).getD (.upTo (.const 1), whatPart)
      let cnt := if isMay then match cnt0 with | .exact v => .upTo v | other => other else cnt0
      let mut fRaw := fRaw0
      if !(pLower fRaw).contains " card or " then
        for sfx in #[" card card(s)", " card(s)", " cards", " card"] do
          if pLower fRaw == "permanent card" || pLower fRaw == "permanent cards" then break
          if let some b := pDropSuffixCI? fRaw sfx then
            fRaw := if (sfx == " card card(s)" || sfx == " card(s)") && pLower b == "permanent" then "permanent card" else b
            break
      let rawPred :=
        if fRaw.isEmpty then .anyObject
        else (parseNounPhrase fRaw).map (·.filter.pred)
          |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
          |>.getD .anyObject
      if let some (d, m, c2) := parseDestZoneWithMods? c destPart then
        return some (.takeMatching (stripCardKindPred rawPred) cnt d m revTaken atRand none none gc? none, c2)
    else if let some oneDest := pDropPrefixCI? r "one " then
      if let some (d, m, c2) := parseDestZoneWithMods? c oneDest then
        return some (.takeMatching .anyObject (.exact (.const 1)) d m revTaken atRand none none none none, c2)
    else if let some cardDest := (pDropPrefixCI? r "that card ").orElse (fun _ => pDropPrefixCI? r "it ") then
      if let some (d, m, c2) := parseDestZoneWithMods? c cardDest then
        let cnt : ExprCountRange := if isMay then .upTo (.const 1) else .exact (.const 1)
        return some (.takeMatching .anyObject cnt d m revTaken atRand none none none none, c2)
  if let some r := pDropPrefixCI? work "cloak " then
    let fromSplit? :=
      (pSplitFirstCI? r " of them").orElse fun _ =>
      (pSplitFirstCI? r " of those cards").orElse fun _ =>
      pSplitFirstCI? r " from among them"
    if let some (whatPart, tailPart) := fromSplit? then
      if (pClean tailPart).isEmpty then
        let (cnt0, fRaw0) : ExprCountRange × String :=
          if let some nv := parseCountVal? whatPart then (.exact nv, "")
          else (parseExprCountRange? whatPart).getD (.upTo (.const 1), whatPart)
        let cnt := if isMay then match cnt0 with | .exact v => .upTo v | other => other else cnt0
        let rawPred :=
          if fRaw0.isEmpty then .anyObject
          else (parseNounPhrase fRaw0).map (·.filter.pred)
            |>.orElse (fun _ => (parseNounPhrase (fRaw0 ++ " card")).map (·.filter.pred))
            |>.getD .anyObject
        return some (.takeMatching (stripCardKindPred rawPred) cnt (.battlefield .controller) { enterAsCloak := true } revTaken atRand none none none none, c)
  if let some r := pDropPrefixCI? work "exile " then
    let fromSplit? :=
      (pSplitFirstCI? r " from among them").orElse fun _ =>
      (pSplitFirstCI? r " of those cards").orElse fun _ =>
      pSplitFirstCI? r " of them"
    if let some (whatPart, tailPart) := fromSplit? then
      let tLow := pLower (pClean tailPart)
      let isFaceDown := tLow == "face down"
      if tLow.isEmpty || isFaceDown then
        let (cnt0, fRaw0) : ExprCountRange × String :=
          if let some nv := parseCountVal? whatPart then (.exact nv, "")
          else (parseExprCountRange? whatPart).getD (.upTo (.const 1), whatPart)
        let cnt := if isMay then match cnt0 with | .exact v => .upTo v | other => other else cnt0
        let rawPred :=
          if fRaw0.isEmpty then .anyObject
          else (parseNounPhrase fRaw0).map (·.filter.pred)
            |>.orElse (fun _ => (parseNounPhrase (fRaw0 ++ " card")).map (·.filter.pred))
            |>.getD .anyObject
        return some (.takeMatching (stripCardKindPred rawPred) cnt .exile { enterFaceDown := isFaceDown } revTaken atRand none none none none, c)
  return none

/-- Parse a take/moveAll/distribute sentence (optionally also carrying inline
`"and the rest ..."` / `", then shuffle..."` / `"and lose life equal to ... mana value"`). -/
@[noinline] private def parseInspectActionSent? (rawSent : String) (c : DiscourseCtx) :
    Option (InspectAction × Option RestPlacement × Bool × DiscourseCtx) :=
  let s00 := pClean rawSent
  let s0 := ((pDropPrefixCI? s00 "then ").orElse fun _ => pDropPrefixCI? s00 "if you do, ") |>.getD s00
  -- Strip optional player subject (`"The player puts ..."`, `"That player puts ..."`, `"You put ..."`, `"puts ..."`)
  let (s1, byRevealer) : String × Bool :=
    match (pDropPrefixCI? s0 "the player puts ").orElse (fun _ => pDropPrefixCI? s0 "that player puts ") with
    | some r => ("put " ++ r, true)
    | none =>
      match pDropPrefixCI? s0 "puts " with
      | some r => ("put " ++ r, true)
      | none =>
        match pDropPrefixCI? s0 "you put " with
        | some r => ("put " ++ r, false)
        | none => (s0, false)
  -- Split optional inline `" and lose life equal to that permanent's/its mana value"` (`Jhoira`)
  let (s1b, loseMvLife) : String × Bool :=
    match (pSplitFirstCI? s1 " and lose life equal to ").orElse (fun _ => pSplitFirstCI? s1 " and you lose life equal to ") with
    | some (a, b) =>
      if (pLower b).contains "mana value" then (a, true) else (s1, false)
    | none => (s1, false)
  -- Split optional inline rest placement (`" and the rest ..."`, `" and the other ..."`, `", then shuffle the rest ..."`, `", then shuffle"`)
  -- Preserve split-destination `"reveal ... from among them, put all ... and the rest ..."` (`Zimone's Experiment`).
  let (s, extraRest?) : String × Option RestPlacement :=
    if (pLower s1b).contains " from among them, put all " then (s1b, none)
    else match (pSplitFirstCI? s1b ", then put the rest ").orElse
        (fun _ => (pSplitFirstCI? s1b " and put the rest ").orElse
          (fun _ => (pSplitFirstCI? s1b " and the rest ").orElse
            (fun _ => (pSplitFirstCI? s1b " and put all other cards revealed this way ").orElse
              (fun _ => (pSplitFirstCI? s1b " and all other cards revealed this way ").orElse
                (fun _ => (pSplitFirstCI? s1b " and put all other cards ").orElse
                  (fun _ => (pSplitFirstCI? s1b " and all other cards ").orElse
                    (fun _ => (pSplitFirstCI? s1b " and put the other ").orElse
                      (fun _ => pSplitFirstCI? s1b " and the other ")))))))) with
    | some (a, b) => (a, parseRestPlacement? ("put the rest " ++ b))
    | none =>
      match (pSplitFirstCI? s1b ", then shuffle the rest").orElse
          (fun _ => pSplitFirstCI? s1b ", then shuffle all other cards") with
      | some (a, _) => (a, some .shuffleIntoLibrary)
      | none =>
        match pDropSuffixCI? s1b ", then shuffle" with
        | some a => (a, some .shuffleIntoLibrary)
        | none => (s1b, none)
  let l := pLower s
  let parsed? :=
    (parseInspectSpecialAction? s l byRevealer c).orElse fun _ =>
    (parseInspectMoveAllAction? s byRevealer c).orElse fun _ =>
    parseInspectTakeMatchingAction? s c
  parsed?.map fun (act, c2) => (act, extraRest?, loseMvLife, c2)

/-! ### `InspectLibrarySpec` Entry Point -/

private structure InspectTrailState where
  action : InspectAction
  restPlace : RestPlacement
  altCondAction? : Option (Condition × InspectAction) := none
  ctx : DiscourseCtx
  consumed : Nat

@[noinline] private def foldInspectTrailingSentences (sents : Array String) (idx : Nat)
    (src : InspectSource) (st0 : InspectTrailState) : InspectTrailState := Id.run do
  let mut action := st0.action
  let mut restPlace := st0.restPlace
  let mut ctx1 := st0.ctx
  let mut consumed := st0.consumed

  -- Fold trailing play permission onto `sequentialPicks` (Expressive Iteration) or `revealUntil` (Codie)
  if h : idx + consumed < sents.size then
    let nxtClean := pClean sents[idx + consumed]
    if !(pLower nxtClean).contains "exiled with " then
      if let some (_, gpp0, c2) := parseGrantPlayPermClause? ctx1 nxtClean then
        match action with
        | .sequentialPicks picks byOpp =>
          if hp : 0 < picks.size then
            let lastIdx := picks.size - 1
            let (dLast, mLast) := picks[lastIdx]'(by omega)
            if dLast == .exile && mLast.grantPlayPerm?.isNone then
              action := .sequentialPicks (picks.set lastIdx (dLast, { mLast with grantPlayPerm? := some gpp0 }) (by omega)) byOpp
              ctx1 := c2
              consumed := consumed + 1
        | .takeMatching pred cnt .exile m rev rand sec? split? gc? attachEq? =>
          if m.grantPlayPerm?.isNone then
            let (gpp, extraAnyMana) :=
              match sents[idx + consumed + 1]? with
              | some sAny =>
                let sAnyLow := pLower (pClean sAny)
                if sAnyLow.startsWith "mana of any type can be spent" ||
                    sAnyLow.startsWith "you may spend mana as though it were mana of any" then
                  ({ gpp0 with anyManaColor := true }, 1)
                else (gpp0, 0)
              | none => (gpp0, 0)
            action := .takeMatching pred cnt .exile { m with grantPlayPerm? := some gpp } rev rand sec? split? gc? attachEq?
            ctx1 := c2
            consumed := consumed + 1 + extraAnyMana
        | .moveAll .exile m flt =>
          if m.grantPlayPerm?.isNone then
            let (gpp, extraAnyMana) :=
              match sents[idx + consumed + 1]? with
              | some sAny =>
                let sAnyLow := pLower (pClean sAny)
                if sAnyLow.startsWith "mana of any type can be spent" ||
                    sAnyLow.startsWith "you may spend mana as though it were mana of any" then
                  ({ gpp0 with anyManaColor := true }, 1)
                else (gpp0, 0)
              | none => (gpp0, 0)
            action := .moveAll .exile { m with grantPlayPerm? := some gpp } flt
            ctx1 := c2
            consumed := consumed + 1 + extraAnyMana
        | .exileOnePerControlledColor _ =>
          action := .exileOnePerControlledColor gpp0
          ctx1 := c2
          consumed := consumed + 1
        | .none =>
          match src with
          | .revealUntil _ _ _ _ =>
            let nextIsPutTheRest : Bool :=
              match sents[idx + consumed + 1]? with
              | some sRest =>
                let rl := pLower (pClean sRest)
                rl.startsWith "put the rest " || rl.startsWith "shuffle the rest " ||
                  rl.startsWith "put all revealed cards "
              | none => false
            if !gpp0.castNow || nextIsPutTheRest then
              action := .moveAll .exile { grantPlayPerm? := some gpp0 }
              ctx1 := c2
              consumed := consumed + 1
          | .exileUntilTotalMv _ _ =>
            action := .moveAll .exile { grantPlayPerm? := some gpp0 }
            ctx1 := c2
            consumed := consumed + 1
          | _ => pure ()
        | _ => pure ()

  -- Check optional `"If an Equipment is put onto the battlefield this way, you may attach it to <obj>."` (`Armored Skyhunter`, `Gilgamesh`)
  let checkAttachEq (act : InspectAction) (cons : Nat) : InspectAction × Nat :=
    if h : idx + cons < sents.size then
      let nxtClean := pClean sents[idx + cons]
      let eqTgt? :=
        (pDropPrefixCI? nxtClean "if an equipment is put onto the battlefield this way, you may attach it to ").orElse
          fun _ => pDropPrefixCI? nxtClean "when you put one or more equipment onto the battlefield this way, you may attach one of them to "
      match eqTgt? >>= parseNounPhrase with
      | some np =>
        match act with
        | .takeMatching pred cnt d m rev rand sec? split? gc? none =>
          (.takeMatching pred cnt d m rev rand sec? split? gc? (some np.filter.pred), cons + 1)
        | _ => (act, cons)
      | none => (act, cons)
    else (act, cons)
  let (actEq1, consEq1) := checkAttachEq action consumed
  action := actEq1; consumed := consEq1

  -- Check optional `"An opponent chooses a [nonland] card exiled this way. You may cast up to two spells from among the other cards exiled this way without paying their mana costs."` (`Plargg and Nassari`)
  if h : idx + consumed + 1 < sents.size then
    let nxt1 := pClean (sents[idx + consumed]'(by omega))
    let nxt2 := pClean sents[idx + consumed + 1]
    if let some (chWhoStr, chTail) := pSplitFirstCI? nxt1 " chooses " then
      let chTailLow := pLower chTail
      if chTailLow == "a card exiled this way" || chTailLow == "a nonland card exiled this way" then
        let chooser : PlayerExpr :=
          if pLower chWhoStr == "an opponent" then .opponents
          else (parsePlayerWithCtx ctx1 chWhoStr).map Prod.fst |>.getD .opponents
        let nxt2Norm := nxt2.replace "the other cards exiled this way" "those cards"
        let fakeCtx := { ctx1 with lastActionVar? := some ⟨0⟩ }
        if let some (_, gpp, _) := parseGrantPlayPermClause? fakeCtx nxt2Norm then
          action := .excludeOneThenCast chooser gpp
          consumed := consumed + 2

  -- Check optional `"If you do, it becomes plotted."` / `"It becomes plotted."` (`Make Your Own Luck`)
  if h : idx + consumed < sents.size then
    let nxtLow := pLower (pClean sents[idx + consumed])
    if nxtLow == "if you do, it becomes plotted" || nxtLow == "it becomes plotted" then
      match action with
      | .takeMatching pred cnt .exile m rev rand sec? split? gc? attachEq? =>
        action := .takeMatching pred cnt .exile { m with becomesPlotted := true } rev rand sec? split? gc? attachEq?
        consumed := consumed + 1
      | .moveAll .exile m flt =>
        action := .moveAll .exile { m with becomesPlotted := true } flt
        consumed := consumed + 1
      | _ => pure ()

  -- Check optional `"If it's a double-faced card, you may transform it."` (`Nick Fury`)
  if h : idx + consumed < sents.size then
    let nxtLow := pLower (pClean sents[idx + consumed])
    if nxtLow == "if it's a double-faced card, you may transform it" ||
        nxtLow == "if it is a double-faced card, you may transform it" ||
        nxtLow == "if it's a double-faced card, you may convert it" ||
        nxtLow == "if it is a double-faced card, you may convert it" then
      match action with
      | .takeMatching pred cnt d m rev rand =>
        action := .takeMatching pred cnt d { m with mayTransformOnEnter := true } rev rand
        consumed := consumed + 1
      | .moveAll d m flt =>
        action := .moveAll d { m with mayTransformOnEnter := true } flt
        consumed := consumed + 1
      | _ => pure ()

  -- Check optional `"They're goaded for the rest of the game. For each of those permanents, choose a different opponent. Each opponent gains control ..."` (`Dack Fayden`)
  if h : idx + consumed < sents.size then
    let nxtLow := pLower (pClean sents[idx + consumed])
    if nxtLow.contains "goaded for the rest of the game" then
      let mut goaded := true
      let mut adv := 1
      if (sents[idx + consumed + adv]?.map (fun s => (pLower s).contains "choose a different opponent")).getD false then
        adv := adv + 1
      if (sents[idx + consumed + adv]?.map (fun s => (pLower s).contains "gains control of the permanent for which they were chosen")).getD false then
        adv := adv + 1
        match action with
        | .moveAll d m _ =>
          action := .distributeEachOpponent d { m with goaded }
          consumed := consumed + adv
        | _ => pure ()

  -- Check optional `"If <cond>, <altTake> instead."` / `"If <cond>, instead <altTake>."` / `"If <cond>, you may instead <altTake>."`
  let mut altCondAction? : Option (Condition × InspectAction) := none
  if h : idx + consumed < sents.size then
    let nxt := pClean sents[idx + consumed]
    if let some ifRest := pDropPrefixCI? nxt "if " then
      if let some (cStr, body0) := pSplitFirstCI? ifRest ", " then
        let body? : Option String :=
          (pDropSuffixCI? body0 " instead").orElse fun _ =>
          (pDropPrefixCI? body0 "instead ").orElse fun _ =>
          (pDropPrefixCI? body0 "you may instead ").map ("you may " ++ ·)
        if let some body := body? then
          match parseCondition cStr, parseInspectActionSent? body ctx1 with
          | some cond, some (altAct, _, _, c2) =>
            altCondAction? := some (cond, altAct)
            ctx1 := c2
            consumed := consumed + 1
          | _, _ => pure ()

  -- Check optional `"Put the rest ..."` / `"Shuffle the rest ..."` / `"Then shuffle."` / `"Put each other card exiled this way ..."` / `"If you don't put the card onto the battlefield, put it into your hand"` sentence
  if h : idx + consumed < sents.size then
    let nxtLow := pLower (pClean sents[idx + consumed])
    if nxtLow == "then shuffle" || nxtLow == "shuffle" then
      restPlace := .shuffleIntoLibrary
      consumed := consumed + 1
      -- Allow trailing `"You may cast the exiled cards this turn."` after `"Then shuffle."` (`Sanar, Innovative First-Year`)
      if h2 : idx + consumed < sents.size then
        let nxt2 := pClean sents[idx + consumed]
        if let some (_, gpp0, c2) := parseGrantPlayPermClause? ctx1 nxt2 then
          match action with
          | .exileOnePerControlledColor _ =>
            action := .exileOnePerControlledColor gpp0
            ctx1 := c2
            consumed := consumed + 1
          | _ => pure ()
    else if let some rp := parseRestPlacement? sents[idx + consumed] then
      restPlace := rp
      consumed := consumed + 1

  let (actEq2, consEq2) := checkAttachEq action consumed
  action := actEq2; consumed := consEq2

  -- Check optional `"Return that creature to its owner's hand at end of combat."` (`Arthur, Marigold Knight`)
  if h : idx + consumed < sents.size then
    let nxtClean := pClean sents[idx + consumed]
    let nxtLow := pLower nxtClean
    if let some retRest := pDropPrefixCI? nxtClean "return that creature " then
      if let some destPart := pDropSuffixCI? retRest " at end of combat" then
        if let some (retDest, _, _) := parseDestZoneWithMods? ctx1 destPart then
          match action with
          | .takeMatching pred cnt d m rev rand sec? split? gc? eq? =>
            action := .takeMatching pred cnt d { m with delayedReturn? := some (.toZoneAtStep .endOfCombat retDest) } rev rand sec? split? gc? eq?
            consumed := consumed + 1
          | _ => pure ()
    else if nxtLow == "return that creature to its owner's hand at end of combat" then
      match action with
      | .takeMatching pred cnt d m rev rand sec? split? gc? eq? =>
        action := .takeMatching pred cnt d { m with delayedReturn? := some (.toZoneAtStep .endOfCombat (.hand .owner)) } rev rand sec? split? gc? eq?
        consumed := consumed + 1
      | _ => pure ()

  return { action, restPlace, altCondAction?, ctx := ctx1, consumed }

/-- Parse an `InspectLibrarySpec` starting at `sents[idx]`, consuming 1–4 sentences
(`look at the top N ...`, `reveal the top N ...`, `reveal/exile cards from the top of ... until ...`,
`mill N cards. Put ... from among them ...`, `exile all but the bottom card of ...`,
`choose N cards from outside the game. Put ...`). -/
def parseInspectLibrarySeq? (ctx : DiscourseCtx) (sents : Array String) (idx : Nat) :
    Option (Instruction × Nat × DiscourseCtx) := Id.run do
  let some s0Raw := sents[idx]? | return none
  let s0 := pClean s0Raw
  let l0 := pLower s0

  -- 0a. `"Exile the top <N> cards of your library in a face-down pile, then exile the top <N> cards of your library in a face-up pile. An opponent chooses one of those piles. Put that pile <d1>. Look at the cards in the other pile. <cast>. Put the rest <d2>."` (`Abstract Performance`)
  if let some fdRest := pDropPrefixCI? s0 "exile the top " then
    if let some (cntStr, _) := pSplitFirstCI? fdRest " cards of your library in a face-down pile, then exile the top " then
      if h5 : idx + 5 < sents.size then
        if let some cnt := parseCountVal? cntStr then
          let s1 := pClean (sents[idx + 1]'(by omega))
          let s2 := pClean (sents[idx + 2]'(by omega))
          let s3 := pLower (pClean (sents[idx + 3]'(by omega)))
          let s4 := pClean (sents[idx + 4]'(by omega))
          let s5 := pClean sents[idx + 5]
          if let some (chWhoStr, _) := pSplitFirstCI? s1 " chooses one of those piles" then
            if s3 == "look at the cards in the other pile" then
              if let some d1Str := pDropPrefixCI? s2 "put that pile " then
                if let some d2Str := pDropPrefixCI? s5 "put the rest " then
                  let chooser : PlayerExpr :=
                    if pLower chWhoStr == "an opponent" then .opponents
                    else (parsePlayerWithCtx ctx chWhoStr).map Prod.fst |>.getD .opponents
                  let fakeCtx := { ctx with lastActionVar? := some ⟨0⟩ }
                  match parseDestZoneWithMods? ctx d1Str,
                        parseGrantPlayPermClause? fakeCtx s4,
                        parseDestZoneWithMods? ctx d2Str with
                  | some (d1, _, _), some (_, gpp, _), some (d2, _, _) =>
                    return some (.player (.inspectLibrary {
                      source := .topCards .you cnt false
                      action := .faceDownFaceUpPiles cnt chooser d1 gpp d2
                      rest := .leaveInPlace
                    }), 6, ctx)
                  | _, _, _ => pure ()

  -- 0a2. `Chaos Is My Plaything`: `"Each player reveals cards from the top of their library until they reveal a permanent card, puts it onto the battlefield, and puts the rest on the bottom of their library in a random order"`
  if l0 == "each player reveals cards from the top of their library until they reveal a permanent card, puts it onto the battlefield, and puts the rest on the bottom of their library in a random order" ||
      l0 == "then each player reveals cards from the top of their library until they reveal a permanent card, puts it onto the battlefield, and puts the rest on the bottom of their library in a random order" then
    let (vP, ctx1) := ctx.allocLoopVar
    return some (.forEach (.eachPlayer .any false) vP (.player (.inspectLibrary {
      source := .revealUntil (.stepPlayers vP) (.isKind .permanentCard) (.const 1) false
      action := .moveAll (.battlefield (.player (.stepPlayers vP))) {}
      rest := .bottomRandom
      chooser := .stepPlayers vP
    })), 1, ctx1)

  -- 0b. `"As many times as you choose, you may exile the top card of your library"` (`Dance with Calamity`)
  if l0 == "as many times as you choose, you may exile the top card of your library" then
    return some (.player (.inspectLibrary {
      source := .exileAsManyAsYouChoose .you
      action := .none
      rest := .leaveInPlace
    }), 1, ctx)

  -- 1. `"Exile all but the bottom [card | N cards] of <player>'s library[ face down]"`
  -- and `"<player> exiles all but the bottom [card | N cards] of their library[ face down]"`
  let (s0ExBot, exBotFaceDown) :=
    match pDropSuffixCI? s0 " face down" with
    | some pre => (pre, true)
    | none => (s0, false)
  let allButBotSpec? : Option (PlayerExpr × Nat × DiscourseCtx) := Id.run do
    if let some libWho := (pDropPrefixCI? s0ExBot "exile all but the bottom card of ").orElse
        (fun _ => pDropPrefixCI? s0ExBot "exile all cards from ") then
      let whoRaw := (pDropSuffixCI? libWho " library except the bottom card").orElse
        (fun _ => pDropSuffixCI? libWho " library") |>.getD libWho
      if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
        return some (who, 1, ctx1)
    if let some restBot := pDropPrefixCI? s0ExBot "exile all but the bottom " then
      if let some (nStr, libWho) := pSplitFirstCI? restBot " cards of " then
        if let some n := parseNatWord? nStr then
          let whoRaw := (pDropSuffixCI? libWho " library").getD libWho
          if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
            return some (who, n, ctx1)
    if let some (whoStr, restBot) := (pSplitFirstCI? s0ExBot " exiles all but the bottom ").orElse
        (fun _ => pSplitFirstCI? s0ExBot " exile all but the bottom ") then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some _ := pDropPrefixCI? restBot "card of " then
          return some (who, 1, ctx1)
        if let some (nStr, _) := pSplitFirstCI? restBot " cards of " then
          if let some n := parseNatWord? nStr then
            return some (who, n, ctx1)
    return none
  if let some (who, keepN, ctx1) := allButBotSpec? then
    return some (.player (.inspectLibrary {
      source := .allButBottom who keepN
      action := .moveAll .exile { enterFaceDown := exBotFaceDown }
      rest := .leaveInPlace
    }), 1, ctx1)

  -- 2. `"You may choose/reveal [exactly] N card(s) ... from outside the game"`
  if let some res := parseInspectOutsideGame? ctx sents idx s0 l0 then
    return some res

  -- 3. Parse source sentence: `topCards`, `revealUntil` (incl. optional `"You may reveal ..."`), or `millCards`
  let (srcParse?, isMayReveal) : Option InspectSourceParse × Bool :=
    match parseInspectTopCardsSource? ctx s0 with
    | some sp => (some sp, false)
    | none =>
      match parseInspectRevealUntilSource? ctx s0 with
      | some sp => (some sp, false)
      | none =>
        match pDropPrefixCI? s0 "you may " with
        | some s0NoMay =>
          match parseInspectTopCardsSource? ctx s0NoMay with
          | some sp => (some sp, true)
          | none =>
            match parseInspectRevealUntilSource? ctx s0NoMay with
            | some sp => (some sp, true)
            | none => (parseInspectMillSource? ctx sents idx s0 l0, false)
        | none => (parseInspectMillSource? ctx sents idx s0 l0, false)
  let some sp := srcParse? | return none

  let src := sp.source
  let mut ctx1 := sp.ctx
  let mut inlinePiles? := sp.inlinePiles?
  let mut consumed : Nat := 1
  let mut action : InspectAction :=
    match sp.inlineMoveAll? with
    | some (d, m) => .moveAll d m
    | none => .none
  let mut restPlace : RestPlacement := sp.inlineRest?.getD .leaveInPlace

  -- Check next-sentence pile split (`Fact or Fiction`)
  if inlinePiles?.isNone then
    if h : idx + consumed < sents.size then
      let nxtClean := pClean sents[idx + consumed]
      let nxtLow := pLower nxtClean
      if nxtLow.contains "separates those cards into two piles" || nxtLow.contains "separates them into two piles" then
        inlinePiles? := some nxtClean
        consumed := consumed + 1

  -- Handle pile split (`Fact or Fiction` / `Riddles in the Dark`)
  if let some pileDesc := inlinePiles? then
    return some (parseInspectPileSplit ctx1 sents idx consumed src pileDesc restPlace)

  let mut loseLifeMv := false
  let mut chooser : PlayerExpr := .you
  -- Check inline action first (`Through the Forest Gate`, `Synthetic Destiny`, mill inline)
  if let some inlineTake := sp.inlineAction? then
    if let some (act, er?, lmv, c2) := parseInspectActionSent? inlineTake ctx1 then
      action := act; ctx1 := c2; loseLifeMv := loseLifeMv || lmv
      if let some er := er? then restPlace := er
  else if sp.inlineMoveAll?.isNone then
    -- Two-sentence split-destination reveal (`Zimone's Experiment`):
    -- `"You may reveal <what> from among them, then put the rest ..."` + `"Put all <p1> cards revealed this way <d1> and put all <p2> cards revealed this way <d2>."`
    let mut handledSplitReveal := false
    if h2 : idx + consumed + 1 < sents.size then
      let sRev := pClean (sents[idx + consumed]'(by omega))
      let sPut := pClean sents[idx + consumed + 1]
      if let some revRest0 := (pDropPrefixCI? sRev "you may reveal ").orElse (fun _ => pDropPrefixCI? sRev "reveal ") then
        let isMayRev := (pLower sRev).startsWith "you may "
        if let some (whatPart, restPart) := pSplitFirstCI? revRest0 " from among them, then " then
          if let some rp := parseRestPlacement? restPart then
            if let some (lhsPut, rhsPut) := pSplitFirstCI? sPut " and put all " then
              if let some p1Rest := pDropPrefixCI? lhsPut "put all " then
                match pSplitFirstCI? p1Rest " revealed this way ", pSplitFirstCI? rhsPut " revealed this way " with
                | some (p1Part0, d1Str), some (_, d2Str) =>
                  let (cnt0, fRaw0) := (parseExprCountRange? whatPart).getD (.upTo (.const 1), whatPart)
                  let cnt := if isMayRev then match cnt0 with | .exact v => .upTo v | other => other else cnt0
                  let fRaw := ((pDropSuffixCI? fRaw0 " card(s)").orElse fun _ =>
                    (pDropSuffixCI? fRaw0 " cards").orElse fun _ => pDropSuffixCI? fRaw0 " card") |>.getD fRaw0
                  let rawPred := (parseNounPhrase fRaw).map (·.filter.pred)
                    |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
                    |>.getD .anyObject
                  let p1Part := ((pDropSuffixCI? p1Part0 " cards").orElse fun _ => pDropSuffixCI? p1Part0 " card") |>.getD p1Part0
                  let p1Pred := (parseNounPhrase p1Part).map (·.filter.pred) |>.getD .anyObject
                  match parseDestZoneWithMods? ctx1 d1Str, parseDestZoneWithMods? ctx1 d2Str with
                  | some (sd, sm, _), some (d2, m2, c3) =>
                    action := .takeMatching (stripCardKindPred rawPred) cnt d2 m2 true false none (some (stripCardKindPred p1Pred, sd, sm))
                    restPlace := rp
                    ctx1 := c3
                    consumed := consumed + 2
                    handledSplitReveal := true
                  | _, _ => pure ()
                | _, _ => pure ()
    -- Three-sentence conditional-alt-destination reveal (`Whiskervale Forerunner`):
    -- `"You may reveal <what> from among them. You may put it <altDest> if <cond>. If you don't [put it ...], put it <dest>."`
    if !handledSplitReveal then
      if h3 : idx + consumed + 2 < sents.size then
        let sRev := pClean (sents[idx + consumed]'(by omega))
        let sAlt := pClean (sents[idx + consumed + 1]'(by omega))
        let sFall := pClean sents[idx + consumed + 2]
        if let some revRest0 := pDropPrefixCI? sRev "you may reveal " then
          if let some whatPart := pDropSuffixCI? revRest0 " from among them" then
            if let some altRest := pDropPrefixCI? sAlt "you may put it " then
              if let some (altDestStr, condStr) := pSplitFirstCI? altRest " if " then
                if let some (_, fallDestStr) := pSplitFirstCI? sFall ", put it " then
                  let (cnt0, fRaw0) := (parseExprCountRange? whatPart).getD (.upTo (.const 1), whatPart)
                  let cnt := match cnt0 with | .exact v => .upTo v | other => other
                  let fRaw := ((pDropSuffixCI? fRaw0 " card(s)").orElse fun _ =>
                    (pDropSuffixCI? fRaw0 " cards").orElse fun _ => pDropSuffixCI? fRaw0 " card") |>.getD fRaw0
                  let rawPred := (parseNounPhrase fRaw).map (·.filter.pred)
                    |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
                    |>.getD .anyObject
                  match parseCondition condStr, parseDestZoneWithMods? ctx1 altDestStr, parseDestZoneWithMods? ctx1 fallDestStr with
                  | some cond, some (ad, am, _), some (d, m, c3) =>
                    action := .takeMatching (stripCardKindPred rawPred) cnt d m true false none none none none (some (cond, ad, am))
                    ctx1 := c3
                    consumed := consumed + 3
                    handledSplitReveal := true
                  | _, _, _ => pure ()
    -- Three-sentence optional split-destination reveal (`Break Out`):
    -- `"You may reveal <what> from among them. If that card has mana value <N> or less, you may put it <splitDest>[ and it gains <kws> until end of turn]. If you didn't put the revealed card onto the battlefield this way, put it <dest>."`
    if !handledSplitReveal then
      if h3 : idx + consumed + 2 < sents.size then
        let sRev := pClean (sents[idx + consumed]'(by omega))
        let sSplit := pClean (sents[idx + consumed + 1]'(by omega))
        let sFall := pClean sents[idx + consumed + 2]
        if let some revRest0 := pDropPrefixCI? sRev "you may reveal " then
          if let some whatPart := pDropSuffixCI? revRest0 " from among them" then
            if let some ifRest := pDropPrefixCI? sSplit "if that card has mana value " then
              if let some (mvPart, putSplitRest0) := pSplitFirstCI? ifRest ", you may put it " then
                if let some (_, fallDestStr) := pSplitFirstCI? sFall ", put it " then
                  let (putSplitRest, eotKws) : String × Array KeywordAbility :=
                    match pSplitFirstCI? putSplitRest0 " and it gains " with
                    | some (dPart, kwTail) =>
                      let kwStr := (pDropSuffixCI? kwTail " until end of turn").getD kwTail
                      match parseKeywordList? kwStr with
                      | some kws => (dPart, kws)
                      | none => (putSplitRest0, #[])
                    | none => (putSplitRest0, #[])
                  let (cnt0, fRaw0) := (parseExprCountRange? whatPart).getD (.upTo (.const 1), whatPart)
                  let cnt := match cnt0 with | .exact v => .upTo v | other => other
                  let fRaw := ((pDropSuffixCI? fRaw0 " card(s)").orElse fun _ =>
                    (pDropSuffixCI? fRaw0 " cards").orElse fun _ => pDropSuffixCI? fRaw0 " card") |>.getD fRaw0
                  let rawPred := (parseNounPhrase fRaw).map (·.filter.pred)
                    |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
                    |>.getD .anyObject
                  match parseCmpBound? mvPart, parseDestZoneWithMods? ctx1 putSplitRest, parseDestZoneWithMods? ctx1 fallDestStr with
                  | some (op, mvVal), some (sd, sm, _), some (d, m, c3) =>
                    let sm' := if eotKws.isEmpty then sm else { sm with enterKeywordsUntilEot := sm.enterKeywordsUntilEot ++ eotKws }
                    action := .takeMatching (stripCardKindPred rawPred) cnt d m true false none
                      (some (.stat .manaValue op mvVal false, sd, sm')) none none none true
                    ctx1 := c3
                    consumed := consumed + 3
                    handledSplitReveal := true
                  | _, _, _ => pure ()
    -- Two-sentence reveal + put (`Knight-Errant of Eos`):
    -- `"You may reveal <what> from among them[, where X is <val>]."` + `"Put the revealed cards <dest>[, then shuffle]."`
    if !handledSplitReveal then
      if h2 : idx + consumed + 1 < sents.size then
        let sRev := pClean (sents[idx + consumed]'(by omega))
        let sPut := pClean sents[idx + consumed + 1]
        if let some revRest0 := pDropPrefixCI? sRev "you may reveal " then
          let (revRest1, whereXVal?) : String × Option ValueExpr :=
            match pSplitFirstCI? revRest0 ", where x is " with
            | some (a, b) => (a, parseValueWithCtx ctx1 (replaceCardNameOutsideQuotes b ctx1.cardName "this permanent"))
            | none => (revRest0, none)
          if let some whatPart := pDropSuffixCI? revRest1 " from among them" then
            let (sPutMain, hasShuffle) : String × Bool :=
              match pDropSuffixCI? sPut ", then shuffle" with
              | some a => (a, true)
              | none => (sPut, false)
            if let some destStr := (pDropPrefixCI? sPutMain "put the revealed cards ").orElse
                (fun _ => pDropPrefixCI? sPutMain "put the revealed card ") then
              let (cnt0, fRaw0) := (parseExprCountRange? whatPart).getD (.upTo (.const 1), whatPart)
              let cnt := match cnt0 with | .exact v => .upTo v | other => other
              let fRaw := ((pDropSuffixCI? fRaw0 " card(s)").orElse fun _ =>
                (pDropSuffixCI? fRaw0 " cards").orElse fun _ => pDropSuffixCI? fRaw0 " card") |>.getD fRaw0
              let rawPred0 := (parseNounPhrase fRaw).map (·.filter.pred)
                |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
                |>.getD .anyObject
              let rawPred := match whereXVal? with
                | some xv =>
                  let tr : ExprTransform := { onValueExpr := fun | .chosenX => xv | v => v }
                  tr.mapObjectPred rawPred0
                | none => rawPred0
              if let some (d, m, c2) := parseDestZoneWithMods? ctx1 destStr then
                action := .takeMatching (stripCardKindPred rawPred) cnt d m true false
                if hasShuffle then restPlace := .shuffleIntoLibrary
                ctx1 := c2
                consumed := consumed + 2
                handledSplitReveal := true
    -- Alternating opponent picks (`Memories Returning`):
    -- `"Put one of them <d1>. Then choose an opponent. They put one [of them] <d2>. Then you put one [of them] <d3>. Then they put one [of them] <d4>.[ Put the other/rest <d5>.]"`
    if !handledSplitReveal then
      if h4 : idx + consumed + 4 < sents.size then
        let p0 := pClean (sents[idx + consumed]'(by omega))
        let p1 := pLower (pClean (sents[idx + consumed + 1]'(by omega)))
        let p2 := pClean (sents[idx + consumed + 2]'(by omega))
        let p3 := pClean (sents[idx + consumed + 3]'(by omega))
        let p4 := pClean sents[idx + consumed + 4]
        if p1 == "then choose an opponent" || p1 == "choose an opponent" then
          let d0? := pDropPrefixCI? p0 "put one of them "
          let d2? := (pDropPrefixCI? p2 "they put one of them ").orElse fun _ => pDropPrefixCI? p2 "they put one "
          let d3? := (pDropPrefixCI? p3 "then you put one of them ").orElse fun _ => pDropPrefixCI? p3 "then you put one "
          let d4? := (pDropPrefixCI? p4 "then they put one of them ").orElse fun _ => pDropPrefixCI? p4 "then they put one "
          match d0? >>= parseDestZoneWithMods? ctx1, d2? >>= parseDestZoneWithMods? ctx1,
                d3? >>= parseDestZoneWithMods? ctx1, d4? >>= parseDestZoneWithMods? ctx1 with
          | some (d0, m0, _), some (d2, m2, _), some (d3, m3, _), some (d4, m4, c4) =>
            action := .sequentialPicks #[(d0, m0), (d2, m2), (d3, m3), (d4, m4)] #[false, true, false, true]
            ctx1 := c4
            consumed := consumed + 5
            if h5 : idx + consumed < sents.size then
              let p5 := pClean sents[idx + consumed]
              if let some restD := (pDropPrefixCI? p5 "put the other ").orElse fun _ => pDropPrefixCI? p5 "put the rest " then
                if let some rp := parseRestPlacement? ("put the rest " ++ restD) then
                  restPlace := rp
                  consumed := consumed + 1
            handledSplitReveal := true
          | _, _, _, _ => pure ()
    -- Opponent chooses a matching card (`Animal Magnetism`):
    -- `"An opponent chooses <what> from among them. Put that card <dest>[ and the rest <rest>]."`
    if !handledSplitReveal then
      if h2 : idx + consumed + 1 < sents.size then
        let sCh := pClean (sents[idx + consumed]'(by omega))
        let sPut := pClean sents[idx + consumed + 1]
        if let some (whoStr, chRest) := pSplitFirstCI? sCh " chooses " then
          if let some whatPart := pDropSuffixCI? chRest " from among them" then
            let chWho? : Option PlayerExpr :=
              if pLower whoStr == "an opponent" || pLower whoStr == "opponent" then some .opponents
              else (parsePlayerWithCtx ctx1 whoStr).map Prod.fst
            if let some chWho := chWho? then
              if let some (putAct, er?, lmv, c2) := parseInspectActionSent? sPut ctx1 then
                match putAct with
                | .moveAll d m _ | .takeMatching .anyObject (.exact (.const 1)) d m _ _ none none none none none false =>
                  let (cnt0, fRaw0) := (parseExprCountRange? whatPart).getD (.exact (.const 1), whatPart)
                  let fRaw :=
                    if pLower fRaw0 == "permanent card" || pLower fRaw0 == "permanent cards" then "permanent card"
                    else ((pDropSuffixCI? fRaw0 " card(s)").orElse fun _ =>
                      (pDropSuffixCI? fRaw0 " cards").orElse fun _ => pDropSuffixCI? fRaw0 " card") |>.getD fRaw0
                  let rawPred :=
                    if fRaw.isEmpty then .anyObject
                    else (parseNounPhrase fRaw).map (·.filter.pred)
                      |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
                      |>.getD .anyObject
                  chooser := chWho
                  action := .takeMatching (stripCardKindPred rawPred) cnt0 d m false false
                  ctx1 := c2
                  consumed := consumed + 2
                  loseLifeMv := loseLifeMv || lmv
                  if let some er := er? then restPlace := er
                  handledSplitReveal := true
                | _ => pure ()
    if !handledSplitReveal then
      if h : idx + consumed < sents.size then
        if let some (act, er?, lmv, c2) := parseInspectActionSent? sents[idx + consumed] ctx1 then
          action := act; ctx1 := c2; consumed := consumed + 1; loseLifeMv := loseLifeMv || lmv
          if let some er := er? then restPlace := er
          -- Optional second take sentence (`Wakanda Forever!`)
          match action with
          | .takeMatching p1 c1 d1 m1 rev1 rand1 none none =>
            if h2 : idx + consumed < sents.size then
              if let some (.takeMatching p2 c2r d2 m2 _ _ none none, er2?, lmv2, c3) :=
                  parseInspectActionSent? sents[idx + consumed] ctx1 then
                action := .takeMatching p1 c1 d1 m1 rev1 rand1 (some (p2, c2r, d2, m2)) none
                ctx1 := c3; consumed := consumed + 1; loseLifeMv := loseLifeMv || lmv2
                if let some er2 := er2? then restPlace := er2
          | _ => pure ()

  let trail := foldInspectTrailingSentences sents idx src
    { action, restPlace, ctx := ctx1, consumed }
  action := trail.action
  restPlace := trail.restPlace
  ctx1 := trail.ctx
  consumed := trail.consumed

  let wrapLoseMv (baseI : Instruction) (cIn : DiscourseCtx) : Instruction × DiscourseCtx :=
    if !loseLifeMv then (baseI, cIn)
    else
      let (v, cOut) := cIn.allocVar
      (.bind v baseI (.life (.lose .you (.aggregate .sum (.stat .manaValue) (.stepObjects v)))), cOut)

  let wrapOpt (i : Instruction) : Instruction :=
    if isMayReveal then .optional .you none i .noop else i
  match trail.altCondAction? with
  | some (cond, altAct) =>
    let baseI := Instruction.ifCond cond
      (.player (.inspectLibrary { source := src, chooser, action := altAct, rest := restPlace }))
      (.player (.inspectLibrary { source := src, chooser, action, rest := restPlace }))
    let (resI, ctxOut) := wrapLoseMv (wrapOpt baseI) ctx1
    return some (resI, consumed, ctxOut)
  | none =>
    match src, action, restPlace with
    | .millCards _ _, .none, .leaveInPlace =>
      if !loseLifeMv then return none
    | .topCards _ _ _, .none, .leaveInPlace =>
      if isMayReveal && !loseLifeMv then return none
    | _, _, _ => pure ()
    let baseI := Instruction.player (.inspectLibrary { source := src, chooser, action, rest := restPlace })
    let (resI, ctxOut) := wrapLoseMv (wrapOpt baseI) ctx1
    return some (resI, consumed, ctxOut)

end Mtg.Engine.Parser
