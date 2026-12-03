import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprGrammar
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.CostKeywordGrammar
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.RefObjGrammar

/-!
# Stage-4b-ii Library Search & Inspection Grammar (CR 701.23)

Compositional sub-grammars for:
- `SearchLibrarySpec` (`"search your library [and/or graveyard] for ..."`, CR 701.23).
- `InspectLibrarySpec` (`"look at the top N"`, `"reveal the top N"`, `"reveal/exile cards
  from the top of ... until ..."`, `"mill N cards. Put ... from among them ..."`,
  `"separate them into two piles"`, `"exile all but the bottom card"`, `"choose N cards from
  outside the game"`).
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### `SearchLibrarySpec` Parser (CR 701.23) -/

/-- Parse a `"search <zones> for <count> <filter> card(s) ..."` clause (plus optional
following `"If <cond>, untap it."` or `"If you search your library this way, shuffle."`
sentences), returning `(Instruction × consumedSentences × DiscourseCtx)`. -/
def parseSearchLibrarySeq? (ctx : DiscourseCtx) (sents : Array String) (idx : Nat) :
    Option (Instruction × Nat × DiscourseCtx) := Id.run do
  if idx >= sents.size then return none
  let sent := pClean sents[idx]!
  -- Split optional `"<player> searches "` vs `"search "`
  let some (searcher, afterSearch, ctx1) :=
    (match pDropPrefixCI? sent "search " with
    | some r => some (PlayerExpr.you, r, ctx)
    | none =>
      match pSplitFirstCI? sent " searches " with
      | some (whoStr, r) =>
        match parsePlayerWithCtx ctx whoStr with
        | some (who, c1) => some (who, r, c1)
        | none => none
      | none => none)
    | return none

  let some (zonesRaw, restFor) := pSplitFirstCI? afterSearch " for " | return none
  let some (zones, ctx2) := parseZoneSetWithCtx ctx1 zonesRaw | return none

  -- Separate `"<count> <filter> card(s) [with different names]"` from `, reveal ... / , put ... / , exile ... / and put ...`
  -- Try explicit action separators first so comma-separated lists like `"an Aura, Equipment, or Spacecraft card, reveal it..."` stay intact (`Federation Resupply`).
  let (specPart, afterSpec) :=
    match pSplitFirstCI? restFor ", reveal " with
    | some (a, b) => (a, "reveal " ++ b)
    | none =>
      match pSplitFirstCI? restFor ", put " with
      | some (a, b) => (a, "put " ++ b)
      | none =>
        match pSplitFirstCI? restFor ", exile " with
        | some (a, b) => (a, "exile " ++ b)
        | none =>
          match pSplitFirstCI? restFor ", shuffle" with
          | some (a, b) => (a, "shuffle" ++ b)
          | none =>
            match pSplitFirstCI? restFor ", then " with
            | some (a, b) => (a, "then " ++ b)
            | none =>
              match pSplitFirstCI? restFor ", " with
              | some (a, b) => (a, b)
              | none =>
                match pSplitFirstCI? restFor " and put " with
                | some (a, b) => (a, "put " ++ b)
                | none => (restFor, "")

  let mut specCore := pClean specPart
  let mut gc? : Option GroupTargetConstraint := none
  if let some b := pDropSuffixCI? specCore " with different names" then
    gc? := some .distinctNames; specCore := b
  else if let some b := pDropSuffixCI? specCore " of different card types" then
    gc? := some .distinctCardTypes; specCore := b

  -- Parse count (`up to N`, `up to X`, `up to that many/much`, `a/an`, `N`)
  let (count, filterRaw0) : ExprCountRange × String :=
    if let some r := pDropPrefixCI? specCore "up to " then
      if let some r2 := (pDropPrefixCI? r "that many ").orElse
          (fun _ => (pDropPrefixCI? r "that much ").orElse
            (fun _ => pDropPrefixCI? r "the number of cards moved this way ")) then
        (.upTo (ctx2.resolveStepMetric? "that many" |>.getD .eventAmount), r2)
      else if let some (vStr, rest) := pSplitFirstCI? r " basic land" then
        let v := (ctx2.resolveStepMetric? vStr).orElse (fun _ => parseCountVal? vStr) |>.getD (.const 1)
        (.upTo v, ("basic land " ++ rest).trimAscii.copy)
      else
        let ws := pWords r
        if ws.size >= 2 then
          match parseCountVal? ws[0]! with
          | some v => (.upTo v, String.intercalate " " (ws.extract 1 ws.size).toList)
          | none => (.upTo (.const 1), r)
        else (.upTo (.const 1), r)
    else if let some r := pDropPrefixCI? specCore "any number of " then
      (.anyNumber, r)
    else if let some r := (pDropPrefixCI? specCore "that many ").orElse (fun _ => pDropPrefixCI? specCore "that much ") then
      (.upTo (ctx2.resolveStepMetric? "that many" |>.getD .eventAmount), r)
    else if let some r := (pDropPrefixCI? specCore "a ").orElse (fun _ => pDropPrefixCI? specCore "an ") then
      (.upTo (.const 1), r)
    else
      let ws := pWords specCore
      if ws.size >= 2 then
        match parseCountVal? ws[0]! with
        | some v => (.upTo v, String.intercalate " " (ws.extract 1 ws.size).toList)
        | none => (.upTo (.const 1), specCore)
      else (.upTo (.const 1), specCore)

  -- Clean trailing `" card"` / `" cards"` / `" card card"` (keeping `"permanent card"` intact)
  let mut filterRaw := filterRaw0.trimAscii.copy
  if pLower filterRaw != "permanent card" && pLower filterRaw != "permanent cards" then
    if let some b := (pDropSuffixCI? filterRaw " cards").orElse (fun _ => pDropSuffixCI? filterRaw " card") then
      filterRaw := b
  -- Parse object predicate (also handling `"basic Plains, Island, or Swamp land"` list)
  let rawFilterPred : ObjectPred :=
    if filterRaw.isEmpty || pLower filterRaw == "any" then .anyObject
    else
      match parseNounPhrase filterRaw with
      | some np => np.filter.pred
      | none =>
        match parseNounPhrase (filterRaw ++ " card") with
        | some np => np.filter.pred
        | none => .anyObject
  let filterPred : ObjectPred :=
    match rawFilterPred with
    | .isKind .card => .anyObject
    | .all ps =>
      let kept := ps.filter (· != .isKind .card)
      match kept.toList with
      | [] => .anyObject
      | [p] => p
      | _ => .all kept
    | other => other

  -- Parse `, [reveal it/them,] [put it/them <dest> [and one <dest2>]], [then shuffle]`
  let mut after := afterSpec
  let mut reveal := false
  let mut shuffle := false
  let mut dest : DestZoneSpec := .hand .controller
  let mut mods : MoveMods := {}
  let mut secondDest? : Option (DestZoneSpec × MoveMods) := none
  let mut ctx3 := ctx2
  let mut consumed : Nat := 1

  if let some r := (pDropPrefixCI? after "reveal it, ").orElse
      (fun _ => (pDropPrefixCI? after "reveal them, ").orElse
        (fun _ => (pDropPrefixCI? after "reveal that card, ").orElse
          (fun _ => pDropPrefixCI? after "reveal those cards, "))) then
    reveal := true; after := r

  -- Special pattern: `"then shuffle and put that card on top"`
  if (pLower after).startsWith "then shuffle and put " && (pLower after).contains "on top" then
    shuffle := true
    dest := .library .owner .top false
  else
    -- Peel trailing `", then shuffle"` / `"then shuffle"`
    if let some b := (pDropSuffixCI? after ", then shuffle").orElse
        (fun _ => (pDropSuffixCI? after ", then shuffle your library").orElse
          (fun _ => pDropSuffixCI? after " then shuffle")) then
      shuffle := true; after := b
    if pLower after == "exile them" || pLower after == "exile it" then
      dest := .exile
      mods := { mods with linkToSource := true }
    else
      -- Parse `"put it/them/that card/one <dest> [and one/the other <dest2>]"`
      let putBody :=
        ((pDropPrefixCI? after "put it ").orElse fun _ =>
         (pDropPrefixCI? after "put them ").orElse fun _ =>
         (pDropPrefixCI? after "put that card ").orElse fun _ =>
         (pDropPrefixCI? after "put those cards ").orElse fun _ =>
         pDropPrefixCI? after "put one ").getD after
      let (d1Raw, d2Raw?) :=
        match (pSplitFirstCI? putBody " and one ").orElse (fun _ => pSplitFirstCI? putBody " and the other ") with
        | some (a, b) => (a, some b)
        | none => (putBody, none)
      if let some (d1, m1, c3) := parseDestZoneWithMods? ctx3 d1Raw then
        dest := d1; mods := m1; ctx3 := c3
      if let some d2Str := d2Raw? then
        if let some (d2, m2, c4) := parseDestZoneWithMods? ctx3 d2Str then
          secondDest? := some (d2, m2); ctx3 := c4

  -- Optional next sentence: `"If you search your library this way, shuffle."` or `"Then shuffle."`
  if idx + consumed < sents.size then
    let nxtLow := pLower (pClean sents[idx + consumed]!)
    if nxtLow == "then shuffle" || nxtLow == "shuffle" ||
        nxtLow == "if you search your library this way, shuffle" ||
        nxtLow == "if you searched your library this way, shuffle" then
      shuffle := true
      consumed := consumed + 1

  -- Optional next sentence: `"If <cond>, untap it."`
  let mut untapIf? : Option Condition := none
  if idx + consumed < sents.size then
    let nxt := pClean sents[idx + consumed]!
    if let some restIf := pDropPrefixCI? nxt "if " then
      if let some (cStr, thenStr) := pSplitFirstCI? restIf ", " then
        let tl := pLower thenStr
        if tl == "untap it" || tl == "untap that land" then
          if let some cond := parseCondition cStr then
            untapIf? := some cond
            consumed := consumed + 1

  return some (.player (.searchLibrary {
    searcher, zones, filter := filterPred, count, groupConstraint? := gc?
    dest, mods, secondDest?, reveal, shuffle, untapIf?
  }), consumed, ctx3)

/-! ### `InspectLibrarySpec` Parser -/

/-- Parse a `"put the rest ..."` / `"shuffle the rest ..."` / `"exile the rest"` sentence into `RestPlacement`. -/
def parseRestPlacement? (raw : String) : Option RestPlacement :=
  let l := pLower (pClean raw)
  if l.contains "back in any order" || (l.contains "top" && l.contains "any order") then some .topAnyOrder
  else if l.contains "bottom" && l.contains "random order" then some .bottomRandom
  else if l.contains "bottom" && l.contains "any order" then some .bottomAnyOrder
  else if l.contains "bottom" then some .bottomRandom
  else if l.contains "graveyard" then some .graveyard
  else if l.startsWith "exile the rest" || l.contains "into exile" then some .exile
  else if l.contains "shuffle" && l.contains "library" then some .shuffleIntoLibrary
  else none

/-- Parse an `InspectLibrarySpec` starting at `sents[idx]`, consuming 1–4 sentences
(`look at the top N ...`, `reveal the top N ...`, `reveal/exile cards from the top of ... until ...`,
`mill N cards. Put ... from among them ...`, `exile all but the bottom card of ...`,
`choose N cards from outside the game. Put ...`). -/
def parseInspectLibrarySeq? (ctx : DiscourseCtx) (sents : Array String) (idx : Nat) :
    Option (Instruction × Nat × DiscourseCtx) := Id.run do
  if idx >= sents.size then return none
  let s0 := pClean sents[idx]!
  let l0 := pLower s0

  -- 1. `"Exile all but the bottom card of <player>'s library"`
  if let some libWho := (pDropPrefixCI? s0 "exile all but the bottom card of ").orElse
      (fun _ => pDropPrefixCI? s0 "exile all cards from ") then
    let whoRaw := (pDropSuffixCI? libWho " library except the bottom card").orElse
      (fun _ => pDropSuffixCI? libWho " library") |>.getD libWho
    if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
      return some (.player (.inspectLibrary {
        source := .allButBottom who
        action := .moveAll .exile
        rest := .leaveInPlace
      }), 1, ctx1)

  -- 2. `"You may choose/reveal [exactly] N card(s) ... from outside the game"` (`Extrapolate the Impossible`)
  let outsideRest? :=
    (pDropPrefixCI? s0 "you may choose ").orElse fun _ =>
    (pDropPrefixCI? s0 "choose ").orElse fun _ =>
    (pDropPrefixCI? s0 "you may reveal exactly ").orElse fun _ =>
    (pDropPrefixCI? s0 "you may reveal ").orElse fun _ =>
    pDropPrefixCI? s0 "reveal exactly "
  if let some r := outsideRest? then
    if (pLower r).contains "from outside the game" then
      let isOpt := l0.startsWith "you may "
      let ws := pWords r
      let n := (ws[0]?.bind parseNatWord?).getD 1
      let mut action : InspectAction := .none
      let mut consumed : Nat := 1
      let mut ctx1 := ctx
      let mut chooser : PlayerExpr := .you
      if idx + consumed < sents.size then
        let s1Clean := pClean sents[idx + consumed]!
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
      if idx + consumed < sents.size then
        let sNext := pClean sents[idx + consumed]!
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

  -- 3. Parse source sentence: `topCards`, `revealUntil`, or `millCards` (only when followed by `"from among them"`)
  let mut src? : Option InspectSource := none
  let mut inlinePiles? : Option String := none
  let mut ctx1 := ctx

  -- 3a. `"Look at / Reveal the top <N> card(s) of <player>'s library [and exile them face down / and separate them into ...]"`
  let mut inlineAction? : Option String := none
  let mut inlineRest? : Option RestPlacement := none
  let mut inlineMoveAll? : Option (DestZoneSpec × MoveMods) := none
  let topRest? : Option (Bool × String) :=
    match pDropPrefixCI? s0 "look at the top " with
    | some r => some (false, r)
    | none =>
      match pDropPrefixCI? s0 "reveal the top " with
      | some r => some (true, r)
      | none => none
  if let some (rev, r00) := topRest? then
    let (r01, exFaceDown) :=
      match pDropSuffixCI? r00 " and exile them face down" with
      | some a => (a, true)
      | none =>
        match pDropSuffixCI? r00 " and exile it face down" with
        | some a => (a, true)
        | none => (r00, false)
    if exFaceDown then
      inlineMoveAll? := some (.exile, { enterFaceDown := true })
    let (r01b, backAnyOrder) :=
      match pDropSuffixCI? r01 ", then put them back in any order" with
      | some a => (a, true)
      | none => (r01, false)
    if backAnyOrder then
      inlineRest? := some .topAnyOrder
    let (r0, inlAct?) :=
      match pSplitFirstCI? r01b ", put " with
      | some (a, b) =>
        match pSplitFirstCI? b ", then shuffle" with
        | some (b1, _) => (a, some ("put " ++ b1))
        | none => (a, some ("put " ++ b))
      | none => (r01b, none)
    if (pLower r01b).endsWith ", then shuffle" && inlAct?.isSome then
      inlineRest? := some .shuffleIntoLibrary
    inlineAction? := inlAct?
    let (r, sepPart?) :=
      match pSplitFirstCI? r0 " and separate them into " with
      | some (a, b) => (a, some b)
      | none => (r0, none)
    let (rNoWhere, topWhereX?) : String × Option ValueExpr :=
      match pSplitFirstCI? r ", where x is " with
      | some (a, b) => (a, parseValueExpr b)
      | none => (r, none)
    if let some (cntPart, libPart) := (pSplitFirstCI? rNoWhere " cards of ").orElse
        (fun _ => pSplitFirstCI? rNoWhere " card of ") then
      let cnt0 :=
        if cntPart.isEmpty then .const 1
        else (parseCountVal? cntPart).getD (.const 1)
      let cnt := match topWhereX?, cnt0 with | some wv, .chosenX => wv | _, v => v
      let whoRaw := (pDropSuffixCI? libPart " library").getD libPart
      if let some (who, c1) := parsePossessivePlayerWithCtx ctx whoRaw then
        src? := some (.topCards who cnt rev)
        inlinePiles? := sepPart?
        ctx1 := c1
    else if let some libPart := pDropPrefixCI? rNoWhere "card of " then
      let whoRaw := (pDropSuffixCI? libPart " library").getD libPart
      if let some (who, c1) := parsePossessivePlayerWithCtx ctx whoRaw then
        src? := some (.topCards who (.const 1) rev)
        inlinePiles? := sepPart?
        ctx1 := c1

  -- 3b. `"Reveal/Exile cards from the top of <player>'s library until ..."`
  if src?.isNone then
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
    if let some (exileWhile, subjWho?, r) := ruInfo? then
      let ctxSubj :=
        match subjWho? with
        | some wStr =>
          match parsePlayerWithCtx ctx wStr with
          | some (p, c) => { c with lastPlayer? := some p }
          | none => ctx
        | none => ctx
      if let some (libPart, untilPart0) := (pSplitFirstCI? r " library until you reveal ").orElse
          (fun _ => (pSplitFirstCI? r " library until you exile ").orElse
            (fun _ => (pSplitFirstCI? r " library until they exile ").orElse
              (fun _ => pSplitFirstCI? r " library until they reveal "))) then
        if let some (who, c1) := parsePossessivePlayerWithCtx ctxSubj libPart then
          -- Peel optional inline `", put ..."` (`Synthetic Destiny`) and `", where X is <V>"` (`Dack Fayden`)
          let (untilPart1, ruInlineAct?) :=
            match pSplitFirstCI? untilPart0 ", put " with
            | some (a, b) => (a, some ("put " ++ b))
            | none => (untilPart0, none)
          if ruInlineAct?.isSome then inlineAction? := ruInlineAct?
          let (untilPart, whereXVal?) : String × Option ValueExpr :=
            match pSplitFirstCI? untilPart1 ", where x is " with
            | some (a, b) => (a, parseValueExpr b)
            | none => (untilPart1, none)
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
              if ws.size >= 2 then
                match parseCountVal? ws[0]! with
                | some v => (v, String.intercalate " " (ws.extract 1 ws.size).toList)
                | none => (.const 1, uCore)
              else (.const 1, uCore)
          let mCnt :=
            match whereXVal?, mCnt0 with
            | some wv, .chosenX => wv
            | _, v => v
          let rawPred :=
            if predStr.isEmpty then .anyObject
            else (parseNounPhrase predStr).map (·.filter.pred)
              |>.orElse (fun _ => (parseNounPhrase (predStr ++ " card")).map (·.filter.pred))
              |>.getD .anyObject
          let pred : ObjectPred :=
            match rawPred with
            | .isKind .card => .anyObject
            | .all ps =>
              let kept := ps.filter (· != .isKind .card)
              match kept.toList with
              | [] => .anyObject
              | [p] => p
              | _ => .all kept
            | other => other
          src? := some (.revealUntil who pred mCnt exileWhile)
          ctx1 := { c1 with lastPlayer? := some who }

  -- 3c. `"Mill N cards"` followed by `"from among them/the milled cards/those cards"`
  if src?.isNone && (l0.startsWith "mill " || l0.contains " mills ") then
    let hasFromAmong (t : String) : Bool :=
      t.contains "from among them" || t.contains "from among the milled cards" ||
      t.contains "from among those cards"
    let hasNextFromAmong :=
      idx + 1 < sents.size && hasFromAmong (pLower sents[idx + 1]!)
    let hasInlineFromAmong := hasFromAmong l0
    if hasNextFromAmong || hasInlineFromAmong then
      let (millHead, millInlineRest?) :=
        match pSplitFirstCI? s0 ", then " with
        | some (a, b) => (a, some b)
        | none => (s0, none)
      let some (who, cntStr, c1) :=
        (match pDropPrefixCI? millHead "mill " with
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
      if let some cnt := parseCountVal? nStr then
        src? := some (.millCards who cnt)
        inlineAction? := millInlineRest?
        ctx1 := c1

  let some src := src? | return none
  let mut consumed : Nat := 1
  let mut action : InspectAction :=
    match inlineMoveAll? with
    | some (d, m) => .moveAll d m
    | none => .none
  let mut restPlace : RestPlacement := inlineRest?.getD .leaveInPlace

  -- Check next-sentence pile split (`Fact or Fiction`: `"An opponent separates those cards into two piles."`)
  if inlinePiles?.isNone && idx + consumed < sents.size then
    let nxtLow := pLower (pClean sents[idx + consumed]!)
    if nxtLow.contains "separates those cards into two piles" || nxtLow.contains "separates them into two piles" then
      inlinePiles? := some (pClean sents[idx + consumed]!)
      consumed := consumed + 1

  -- Handle pile split (`Fact or Fiction` / `Riddles in the Dark`)
  if let some pileDesc := inlinePiles? then
    let isFaceDownUp := (pLower pileDesc).contains "face-down"
    let mut splitter : PlayerExpr := if isFaceDownUp then .you else .opponents
    let mut chooser : PlayerExpr := if isFaceDownUp then .opponents else .you
    let mut d1 : DestZoneSpec := .hand .controller
    let mut d2 : DestZoneSpec := .graveyard
    if idx + consumed < sents.size then
      let s1 := pClean sents[idx + consumed]!
      if (pLower s1).contains "chooses one of the piles" then
        if (pLower s1).startsWith "an opponent" then
          chooser := .opponents; splitter := .you
        else if (pLower s1).startsWith "you" then
          chooser := .you; splitter := .opponents
        consumed := consumed + 1
    if idx + consumed < sents.size then
      let s2 := pClean sents[idx + consumed]!
      if let some pRest := (pDropPrefixCI? s2 "put that pile ").orElse (fun _ => pDropPrefixCI? s2 "put one pile ") then
        if let some (dest1Str, dest2Str) := pSplitFirstCI? pRest " and the other " then
          if let some (dd1, _, c2) := parseDestZoneWithMods? ctx1 dest1Str then
            d1 := dd1; ctx1 := c2
          if let some (dd2, _, c3) := parseDestZoneWithMods? ctx1 dest2Str then
            d2 := dd2; ctx1 := c3
          consumed := consumed + 1
    if idx + consumed < sents.size then
      if let some rp := parseRestPlacement? sents[idx + consumed]! then
        restPlace := rp
        consumed := consumed + 1
    action := .splitIntoPiles splitter chooser 2 d1 d2
    return some (.player (.inspectLibrary { source := src, action, rest := restPlace }), consumed, ctx1)

  -- Helper to parse a take/moveAll/distribute sentence (optionally also carrying inline `"and the rest ..."` / `", then shuffle..."` / `"and lose life equal to ... mana value"`)
  let parseActionSent (rawSent : String) (c : DiscourseCtx) : Option (InspectAction × Option RestPlacement × Bool × DiscourseCtx) := Id.run do
    let s0 := pClean rawSent
    -- Strip optional player subject (`"The player puts ..."`, `"That player puts ..."`, `"You put ..."`)
    let (s1, byRevealer) : String × Bool :=
      match (pDropPrefixCI? s0 "the player puts ").orElse (fun _ => pDropPrefixCI? s0 "that player puts ") with
      | some r => ("put " ++ r, true)
      | none =>
        match pDropPrefixCI? s0 "you put " with
        | some r => ("put " ++ r, false)
        | none => (s0, false)
    let adjustDest (destRaw : String) (d : DestZoneSpec) : DestZoneSpec :=
      if byRevealer && d == .battlefield .controller && !(pLower destRaw).contains "under your" then
        .battlefield .owner
      else d
    -- Split optional inline `" and lose life equal to that permanent's/its mana value"` (`Jhoira`)
    let (s1b, loseMvLife) : String × Bool :=
      match (pSplitFirstCI? s1 " and lose life equal to ").orElse (fun _ => pSplitFirstCI? s1 " and you lose life equal to ") with
      | some (a, b) =>
        if (pLower b).contains "mana value" then (a, true) else (s1, false)
      | none => (s1, false)
    -- Split optional inline rest placement (`" and the rest ..."`, `" and the other ..."`, `", then shuffle the rest ..."`, `", then shuffle"`)
    let (s, extraRest?) : String × Option RestPlacement :=
      match (pSplitFirstCI? s1b " and the rest ").orElse (fun _ => pSplitFirstCI? s1b " and the other ") with
      | some (a, b) => (a, parseRestPlacement? ("put the rest " ++ b))
      | none =>
        match pSplitFirstCI? s1b ", then shuffle the rest" with
        | some (a, _) => (a, some .shuffleIntoLibrary)
        | none =>
          match pDropSuffixCI? s1b ", then shuffle" with
          | some a => (a, some .shuffleIntoLibrary)
          | none => (s1b, none)
    let l := pLower s
    -- `"Assimilate that card"` / `"Assimilate it"` (`The Borg Queen`)
    if l == "assimilate that card" || l == "assimilate it" then
      return some (.moveAll (.battlefield .controller) { assimilateOnEnter := true }, extraRest?, loseMvLife, c)
    -- `"Assimilate one of the <pred> revealed this way"` (`Gift of Perfection`)
    if let some aRest := pDropPrefixCI? s "assimilate one of the " then
      if let some predPart0 := pDropSuffixCI? aRest " revealed this way" then
        let predPart :=
          ((pDropSuffixCI? predPart0 " cards").orElse fun _ => pDropSuffixCI? predPart0 " card") |>.getD predPart0
        let rawPred := (parseNounPhrase predPart).map (·.filter.pred)
          |>.orElse (fun _ => (parseNounPhrase (predPart ++ " card")).map (·.filter.pred))
          |>.getD .anyObject
        let pred : ObjectPred :=
          match rawPred with
          | .isKind .card => .anyObject
          | .all ps =>
            let kept := ps.filter (· != .isKind .card)
            match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
          | other => other
        return some (.takeMatching pred (.exact (.const 1)) (.battlefield .controller) { assimilateOnEnter := true } false false, extraRest?, loseMvLife, c)
    -- `"If it's <pred>, you may reveal it and put it <dest>"` (`Herald's Horn`)
    if let some ifRest := (pDropPrefixCI? s "if it's ").orElse (fun _ => pDropPrefixCI? s "if it is ") then
      if let some (predStr, putRest) := pSplitFirstCI? ifRest ", you may reveal it and put it " then
        let rawPred := (parseNounPhrase predStr).map (·.filter.pred) |>.getD .anyObject
        let pred : ObjectPred :=
          match rawPred with
          | .isKind .card => .anyObject
          | .all ps =>
            let kept := ps.filter (· != .isKind .card)
            match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
          | other => other
        if let some (d, m, c2) := parseDestZoneWithMods? c putRest then
          return some (.takeMatching pred (.upTo (.const 1)) (adjustDest putRest d) m true false, extraRest?, loseMvLife, c2)
    -- `"Put one of those cards <dest> for each opponent[ goaded]"`
    if let some r := pDropPrefixCI? s "put one of those cards " then
      if let some (dStr, tail) := pSplitFirstCI? r " for each opponent" then
        if let some (d, m0, c2) := parseDestZoneWithMods? c dStr then
          let m := if (pLower tail).contains "goaded" then { m0 with goaded := true } else m0
          return some (.distributeEachOpponent (adjustDest dStr d) m, extraRest?, loseMvLife, c2)
    -- Filtered `"Put all <pred> revealed this way <dest>"` (e.g. `Branching Timeline`: `"Put all permanent cards revealed this way onto the battlefield tapped"`)
    if let some rAllRev := pDropPrefixCI? s "put all " then
      if let some (predPart, destPart) := pSplitFirstCI? rAllRev " revealed this way " then
        let pLow := pLower predPart
        if pLow != "cards" && pLow != "card" && !pLow.contains "creature" then
          if let some np := parseNounPhrase predPart then
            if let some (d, m, c2) := parseDestZoneWithMods? c destPart then
              return some (.moveAll (adjustDest destPart d) m np.filter.pred, extraRest?, loseMvLife, c2)
    -- `"Put all of them <dest>"` / `"Put all [creature] cards revealed this way <dest>"` / `"Put that card <dest>"` / `"Put those creature/land cards <dest>"`
    let moveAllRest? : Option String :=
      (pDropPrefixCI? s "put all of them ").orElse fun _ =>
      (pDropPrefixCI? s "put all revealed cards ").orElse fun _ =>
      (pDropPrefixCI? s "put that card ").orElse fun _ =>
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
        return some (.moveAll (adjustDest r d) m, extraRest?, loseMvLife, c2)
    -- `"You may reveal <pred> card from among them and put it <dest>"` / `"[Reveal it and ]put <count> <pred> card(s) from among them/of them/the milled cards/those cards [at random] <dest>"`
    let mut revTaken := false
    let mut atRand := false
    let mut isMay := false
    let mut work := s
    if let some r := pDropPrefixCI? work "you may " then isMay := true; work := r
    if let some r := (pDropPrefixCI? work "reveal it and ").orElse (fun _ => pDropPrefixCI? work "reveal them and ") then
      revTaken := true; work := r
    if let some r := pDropPrefixCI? work "reveal " then
      if let some (whatPart, putPart) := pSplitFirstCI? r " from among them and put " then
        revTaken := true
        let destPart :=
          (pDropPrefixCI? putPart "it ").orElse (fun _ => pDropPrefixCI? putPart "them ") |>.getD putPart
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
        let pred : ObjectPred :=
          match rawPred with
          | .isKind .card => .anyObject
          | .all ps =>
            let kept := ps.filter (· != .isKind .card)
            match kept.toList with
            | [] => .anyObject
            | [p] => p
            | _ => .all kept
          | other => other
        if let some (d, m, c2) := parseDestZoneWithMods? c destPart then
          return some (.takeMatching pred cnt d m revTaken false, extraRest?, loseMvLife, c2)
    if let some r := pDropPrefixCI? work "put " then
      let fromSplit? :=
        (pSplitFirstCI? r " from among them").orElse fun _ =>
        (pSplitFirstCI? r " from among the milled cards").orElse fun _ =>
        (pSplitFirstCI? r " from among those cards").orElse fun _ =>
        pSplitFirstCI? r " of them"
      if let some (whatPart0, destPart0) := fromSplit? then
        let mut whatPart := whatPart0
        let mut destPart := destPart0.trimAscii.copy
        if let some d := pDropPrefixCI? destPart "at random " then
          atRand := true; destPart := d
        if let some w := pDropPrefixCI? whatPart "a random " then
          atRand := true; whatPart := "a " ++ w
        let (cnt0, fRaw0) : ExprCountRange × String :=
          if let some rAll := pDropPrefixCI? whatPart "all " then (.anyNumber, rAll)
          else if let some nv := parseCountVal? whatPart then (.exact nv, "")
          else (parseExprCountRange? whatPart).getD (.upTo (.const 1), whatPart)
        let cnt := if isMay then match cnt0 with | .exact v => .upTo v | other => other else cnt0
        let mut fRaw := fRaw0
        for sfx in #[" card card(s)", " card(s)", " cards", " card"] do
          if pLower fRaw == "permanent card" then break
          if let some b := pDropSuffixCI? fRaw sfx then
            fRaw := if (sfx == " card card(s)" || sfx == " card(s)") && pLower b == "permanent" then "permanent card" else b
            break
        let rawPred :=
          if fRaw.isEmpty then .anyObject
          else (parseNounPhrase fRaw).map (·.filter.pred)
            |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
            |>.getD .anyObject
        let pred : ObjectPred :=
          match rawPred with
          | .isKind .card => .anyObject
          | .all ps =>
            let kept := ps.filter (· != .isKind .card)
            match kept.toList with
            | [] => .anyObject
            | [p] => p
            | _ => .all kept
          | other => other
        if let some (d, m, c2) := parseDestZoneWithMods? c destPart then
          return some (.takeMatching pred cnt d m revTaken atRand, extraRest?, loseMvLife, c2)
    let _ := l
    return none

  let mut loseLifeMv := false
  -- Check inline action first (`Through the Forest Gate`, `Synthetic Destiny`, mill inline)
  if let some inlineTake := inlineAction? then
    if let some (act, er?, lmv, c2) := parseActionSent inlineTake ctx1 then
      action := act; ctx1 := c2; loseLifeMv := loseLifeMv || lmv
      if let some er := er? then restPlace := er
  else if inlineMoveAll?.isNone && idx + consumed < sents.size then
    if let some (act, er?, lmv, c2) := parseActionSent sents[idx + consumed]! ctx1 then
      action := act; ctx1 := c2; consumed := consumed + 1; loseLifeMv := loseLifeMv || lmv
      if let some er := er? then restPlace := er

  -- Check optional `"If it's a double-faced card, you may transform it."` (`Nick Fury`)
  if idx + consumed < sents.size then
    let nxtLow := pLower (pClean sents[idx + consumed]!)
    if nxtLow == "if it's a double-faced card, you may transform it" ||
        nxtLow == "if it is a double-faced card, you may transform it" then
      match action with
      | .takeMatching pred cnt d m rev rand =>
        action := .takeMatching pred cnt d { m with mayTransformOnEnter := true } rev rand
        consumed := consumed + 1
      | .moveAll d m flt =>
        action := .moveAll d { m with mayTransformOnEnter := true } flt
        consumed := consumed + 1
      | _ => pure ()

  -- Check optional `"They're goaded for the rest of the game. For each of those permanents, choose a different opponent. Each opponent gains control ..."` (`Dack Fayden`)
  if idx + consumed < sents.size then
    let nxtLow := pLower (pClean sents[idx + consumed]!)
    if nxtLow.contains "goaded for the rest of the game" then
      let mut goaded := true
      let mut adv := 1
      if idx + consumed + adv < sents.size && (pLower sents[idx + consumed + adv]!).contains "choose a different opponent" then
        adv := adv + 1
      if idx + consumed + adv < sents.size && (pLower sents[idx + consumed + adv]!).contains "gains control of the permanent for which they were chosen" then
        adv := adv + 1
        match action with
        | .moveAll d m _ =>
          action := .distributeEachOpponent d { m with goaded }
          consumed := consumed + adv
        | _ => pure ()

  -- Check optional `"If <cond>, <altTake> instead."` (`Earth's Mightiest Heroes`)
  let mut altCondAction? : Option (Condition × InspectAction) := none
  if idx + consumed < sents.size then
    let nxt := pClean sents[idx + consumed]!
    if let some ifRest := pDropPrefixCI? nxt "if " then
      if let some (cStr, body0) := pSplitFirstCI? ifRest ", " then
        if let some body := pDropSuffixCI? body0 " instead" then
          match parseCondition cStr, parseActionSent body ctx1 with
          | some cond, some (altAct, _, _, c2) =>
            altCondAction? := some (cond, altAct)
            ctx1 := c2
            consumed := consumed + 1
          | _, _ => pure ()

  -- Check optional `"Put the rest ..."` / `"Shuffle the rest ..."` sentence
  if idx + consumed < sents.size then
    if let some rp := parseRestPlacement? sents[idx + consumed]! then
      restPlace := rp
      consumed := consumed + 1

  let wrapLoseMv (baseI : Instruction) (cIn : DiscourseCtx) : Instruction × DiscourseCtx :=
    if !loseLifeMv then (baseI, cIn)
    else
      let (v, cOut) := cIn.allocVar
      (.bind v baseI (.life (.lose .you (.aggregate .sum (.stat .manaValue) (.stepObjects v)))), cOut)

  match altCondAction? with
  | some (cond, altAct) =>
    let baseI := Instruction.ifCond cond
      (.player (.inspectLibrary { source := src, action := altAct, rest := restPlace }))
      (.player (.inspectLibrary { source := src, action, rest := restPlace }))
    let (resI, ctxOut) := wrapLoseMv baseI ctx1
    return some (resI, consumed, ctxOut)
  | none =>
    let baseI := Instruction.player (.inspectLibrary { source := src, action, rest := restPlace })
    let (resI, ctxOut) := wrapLoseMv baseI ctx1
    return some (resI, consumed, ctxOut)

end Mtg.Engine.Parser
