import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprCondition
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.RefObjCore
import Mtg.Engine.Card.Parser.RefObjDest

/-!
# Stage-4b-ii-a Library Search & Rest-Placement Grammar (`SearchLibraryGrammar`, CR 701.23)

Compositional sub-grammars for:
- `SearchLibrarySpec` (`"search your library [and/or graveyard] for ..."`, CR 701.23).
- `RestPlacement` (`"put the rest ..."`, `"shuffle the rest ..."`, `"exile the rest"`).
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### `SearchLibrarySpec` Parser (CR 701.23) -/

@[noinline] private def splitSearchActionPart (restFor : String) : String × String × Bool :=
  -- Try explicit action separators first so comma-separated lists like `"an Aura, Equipment, or Spacecraft card, reveal it..."` stay intact (`Federation Resupply`).
  match pSplitFirstCI? restFor " and exile the rest" with
  | some (a, b) => (a, b, true)
  | none =>
    match pSplitFirstCI? restFor ", then reveal " with
    | some (a, b) => (a, "reveal " ++ b, false)
    | none =>
      match pSplitFirstCI? restFor ", reveal " with
    | some (a, b) => (a, "reveal " ++ b, false)
    | none =>
      match pSplitFirstCI? restFor ", reveals " with
      | some (a, b) => (a, "reveal " ++ b, false)
      | none =>
      match pSplitFirstCI? restFor ", put " with
      | some (a, b) => (a, "put " ++ b, false)
      | none =>
        match pSplitFirstCI? restFor ", puts " with
        | some (a, b) => (a, "put " ++ b, false)
        | none =>
        match pSplitFirstCI? restFor ", exile " with
        | some (a, b) => (a, "exile " ++ b, false)
        | none =>
          match pSplitFirstCI? restFor ", shuffle" with
          | some (a, b) => (a, "shuffle" ++ b, false)
          | none =>
            let earliestSplit? : Option (String × String) :=
              #[
                (", then ", "then "),
                (" and put ", "put "),
                (" and reveal ", "reveal "),
                (" and exile ", "unlinked_exile ")
              ].foldl (fun best (sep, pfx) =>
                match pSplitFirstCI? restFor sep with
                | none => best
                | some (a, b) =>
                  match best with
                  | none => some (a, pfx ++ b)
                  | some (ba, _) => if a.length < ba.length then some (a, pfx ++ b) else best) none
            match earliestSplit? with
            | some (a, b) => (a, b, false)
            | none =>
              match pSplitFirstCI? restFor ", " with
              | some (a, b) =>
                let bLow := pLower b
                if bLow.startsWith "a " || bLow.startsWith "an " || bLow.startsWith "and a " || bLow.startsWith "and an " || (pLower a).contains " named " then
                  (restFor, "", false)
                else (a, b, false)
              | none => (restFor, "", false)

@[noinline] private def parseSearchCountAndFilter (ctx2 : DiscourseCtx) (specPart : String) :
    ExprCountRange × ObjectPred × Option ObjectPred × Array ObjectPred × Option GroupTargetConstraint := Id.run do
  let mut specCore := pClean specPart
  let mut gc? : Option GroupTargetConstraint := none
  if let some b := pDropSuffixCI? specCore " with different names" then
    gc? := some .distinctNames; specCore := b
  else if let some b := pDropSuffixCI? specCore " that have different names" then
    gc? := some .distinctNames; specCore := b
  else if let some b := pDropSuffixCI? specCore " of different card types" then
    gc? := some .distinctCardTypes; specCore := b
  else if let some b := pDropSuffixCI? specCore " that share a land type" then
    gc? := some (.shareCharacteristic .landType); specCore := b
  else if let some (b, mvTail) := pSplitFirstCI? specCore " with total mana value " then
    if let some mvStr := pDropSuffixCI? mvTail " or less" then
      if let some v := parseValueExpr mvStr then
        gc? := some (.totalManaValueAtMost v); specCore := b

  -- Multi-filter single search of 3+ distinct cards (`"a black card, a green card, and a blue card"`, `Lotuslight Dancers`)
  let mut extraFilters : Array ObjectPred := #[]
  if let some (initPart, lastRaw) := pSplitFirstCI? specCore ", and " then
    if initPart.contains ", " then
      let rawItems := (initPart.splitOn ", ").map pClean ++ [pClean lastRaw]
      if rawItems.length >= 3 && rawItems.all (fun it => (pLower it).endsWith " card") then
        let parseOneCard (it : String) : Option ObjectPred :=
          let body := ((pDropPrefixCI? it "a ").orElse fun _ => pDropPrefixCI? it "an ") |>.getD it
          let bodyNoCard := (pDropSuffixCI? body " card").getD body
          let rawP? : Option ObjectPred :=
            (parseNounPhrase bodyNoCard).map (·.filter.pred)
            |>.orElse fun _ => (parseNounPhrase (bodyNoCard ++ " card")).map (·.filter.pred)
          rawP?.map fun p =>
            match p with
            | .isKind .card => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
            | other => other
        let parsed := rawItems.filterMap parseOneCard
        if parsed.length == rawItems.length then
          match parsed with
          | first :: rest =>
            return (.upTo (.const 1), first, none, rest.toArray, gc?)
          | [] => pure ()

  -- Dual-filter single search (`"a basic land card and a Shrine card"`, `Aang's Journey`;
  -- `"a card named Magnifying Glass and/or a card named Thinking Cap"`, `Agency Outfitter`)
  let mut secondFilter? : Option ObjectPred := none
  if let some (lhsCard, rhsCard) := (pSplitFirstCI? specCore " and/or a ").orElse
      (fun _ => (pSplitFirstCI? specCore " and/or an ").orElse
        (fun _ => (pSplitFirstCI? specCore " and a card named ").map (fun (l, r) => (l, "card named " ++ r)))) then
    let rhsProbe := "a " ++ rhsCard
    let rawSf : ObjectPred :=
      match parseNounPhrase rhsProbe with
      | some np => np.filter.pred
      | none =>
        match parseNounPhrase (rhsCard ++ " card") with
        | some np => np.filter.pred
        | none => .anyObject
    let sf : ObjectPred :=
      match rawSf with
      | .isKind .card => .anyObject
      | .all ps =>
        let kept := ps.filter (· != .isKind .card)
        match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
      | other => other
    if sf != .anyObject then
      secondFilter? := some sf
      specCore := lhsCard
  else if let some (lhsCard, rhsCard) := (pSplitFirstCI? specCore " card and a ").orElse
      (fun _ => pSplitFirstCI? specCore " card and an ") then
    let rhsClean := (pDropSuffixCI? rhsCard " card").getD rhsCard
    let rawSf : ObjectPred :=
      match parseNounPhrase rhsClean with
      | some np => np.filter.pred
      | none =>
        match parseNounPhrase (rhsClean ++ " card") with
        | some np => np.filter.pred
        | none => .anyObject
    let sf : ObjectPred :=
      match rawSf with
      | .isKind .card => .anyObject
      | .all ps =>
        let kept := ps.filter (· != .isKind .card)
        match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
      | other => other
    if sf != .anyObject then
      secondFilter? := some sf
      specCore := lhsCard ++ " card"

  -- Parse count (`up to N`, `up to X`, `up to that many/much`, `a/an`, `N`)
  -- Track whether an explicit bare numeric word (without `"up to"`) was used so
  -- unfiltered searches (`"for three cards"`, `"for five cards"`) enforce CR 701.23b `.exact`.
  let (count0, filterRaw0, bareNumeric, exactForced) : ExprCountRange × String × Bool × Bool :=
    if let some r := pDropPrefixCI? specCore "exactly " then
      let ws := pWords r
      if hws : ws.size >= 2 then
        match parseCountVal? ws[0] with
        | some v => (.exact v, String.intercalate " " (ws.extract 1 ws.size).toList, true, true)
        | none => (.upTo (.const 1), r, false, false)
      else (.upTo (.const 1), r, false, false)
    else if let some r := pDropPrefixCI? specCore "up to " then
      if let some r2 := (pDropPrefixCI? r "that many ").orElse
          (fun _ => (pDropPrefixCI? r "that much ").orElse
            (fun _ => pDropPrefixCI? r "the number of cards moved this way ")) then
        (.upTo (ctx2.resolveStepMetric? "that many" |>.getD .eventAmount), r2, false, false)
      else if let some (vStr, rest) := pSplitFirstCI? r " basic land" then
        let v := (ctx2.resolveStepMetric? vStr).orElse (fun _ => (parseCountVal? vStr).orElse (fun _ => parseValueExpr vStr)) |>.getD (.const 1)
        (.upTo v, ("basic land " ++ rest).trimAscii.copy, false, false)
      else
        let ws := pWords r
        if hws : ws.size >= 2 then
          match parseCountVal? ws[0] with
          | some v => (.upTo v, String.intercalate " " (ws.extract 1 ws.size).toList, false, false)
          | none => (.upTo (.const 1), r, false, false)
        else (.upTo (.const 1), r, false, false)
    else if let some r := pDropPrefixCI? specCore "any number of " then
      (.anyNumber, r, false, false)
    else if let some r := (pDropPrefixCI? specCore "that many ").orElse (fun _ => pDropPrefixCI? specCore "that much ") then
      (.upTo (ctx2.resolveStepMetric? "that many" |>.getD .eventAmount), r, false, false)
    else if let some r := (pDropPrefixCI? specCore "a ").orElse (fun _ => pDropPrefixCI? specCore "an ") then
      (.upTo (.const 1), r, true, false)
    else
      let ws := pWords specCore
      if hws : ws.size >= 2 then
        match parseCountVal? ws[0] with
        | some v => (.upTo v, String.intercalate " " (ws.extract 1 ws.size).toList, true, false)
        | none => (.upTo (.const 1), specCore, false, false)
      else (.upTo (.const 1), specCore, false, false)

  -- Clean trailing `" card"` / `" cards"` (keeping `"permanent card(s)"` intact)
  let mut filterRaw := filterRaw0.trimAscii.copy
  let flLow := pLower filterRaw
  if !flLow.endsWith "permanent card" && !flLow.endsWith "permanent cards" then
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
  let count : ExprCountRange :=
    if exactForced || (bareNumeric && filterPred == .anyObject) then
      match count0 with
      | .upTo v => .exact v
      | other => other
    else count0
  return (count, filterPred, secondFilter?, extraFilters, gc?)

private structure SearchAfterParsed where
  reveal : Bool := false
  shuffle : Bool := false
  dest : DestZoneSpec := .hand .controller
  mods : MoveMods := {}
  firstDestCount : Nat := 1
  secondDest? : Option (DestZoneSpec × MoveMods) := none
  altDest? : Option (DestZoneSpec × MoveMods) := none
  altDestIf? : Option Condition := none
  conditionalDest? : Option (Condition × ObjectPred × DestZoneSpec × MoveMods) := none
  discardAtRandomBeforeShuffle : Bool := false
  discardAtRandomAfterShuffle : Bool := false
  trailingGainLife? : Option Nat := none
  oppChooseToHand? : Option (PlayerExpr × Nat) := none
  oppChooseDest? : Option (DestZoneSpec × MoveMods) := none
  attachToMatching? : Option ObjectPred := none
  consumed : Nat := 1
  ctx : DiscourseCtx

@[noinline] private def parseSearchAfterClauses (ctx2 : DiscourseCtx) (sents : Array String)
    (idx : Nat) (afterSpec : String) (exileRest : Bool) :
    SearchAfterParsed := Id.run do
  let mut after := afterSpec
  let mut reveal := false
  let mut shuffle := false
  let mut dest : DestZoneSpec := .hand .controller
  let mut mods : MoveMods := {}
  let mut firstDestCount : Nat := 1
  let mut secondDest? : Option (DestZoneSpec × MoveMods) := none
  let mut altDest? : Option (DestZoneSpec × MoveMods) := none
  let mut altDestIf? : Option Condition := none
  let mut discardAtRandomBeforeShuffle := false
  let mut discardAtRandomAfterShuffle := false
  let mut trailingGainLife? : Option Nat := none
  let mut oppChooseToHand? : Option (PlayerExpr × Nat) := none
  let mut oppChooseDest? : Option (DestZoneSpec × MoveMods) := none
  let mut attachToMatching? : Option ObjectPred := none
  let mut consumed : Nat := 1
  let mut ctx3 := ctx2

  if exileRest then
    -- Doomsday: next sentence `"Put the chosen cards on top of your library in any order."`
    if h : idx + consumed < sents.size then
      let nxt := pClean sents[idx + consumed]
      let nxtPut :=
        ((pDropPrefixCI? nxt "put the chosen cards ").orElse fun _ =>
         pDropPrefixCI? nxt "put those cards ").getD ""
      if !nxtPut.isEmpty then
        let nxtNoOrder := (pDropSuffixCI? nxtPut " in any order").getD nxtPut
        if let some (d1, m1, c3) := parseDestZoneWithMods? ctx3 nxtNoOrder then
          dest := d1; mods := m1; ctx3 := c3
          consumed := consumed + 1
    return { reveal, shuffle, dest, mods, secondDest?, discardAtRandomBeforeShuffle, consumed, ctx := ctx3 }

  -- `Scholar of New Horizons`: `"Search your library for a Plains card and reveal it. If <cond>, you may put that card <altDest>. If you don't put the card <altDest>, put it <dest>. Then shuffle."`
  if pLower after == "reveal it" || pLower after == "reveal that card" then
    if h2 : idx + 2 < sents.size then
      let s1 := pClean (sents[idx + 1]'(by omega))
      let s2 := pClean sents[idx + 2]
      if let some ifRest := pDropPrefixCI? s1 "if " then
        if let some (cStr, putAltRest) := pSplitFirstCI? ifRest ", you may put that card " then
          if let some (_, putDefRest) := (pSplitFirstCI? s2 ", put it ").orElse
              (fun _ => pSplitFirstCI? s2 ", put that card ") then
            if (pLower s2).startsWith "if you don't put " then
              match parseCondition cStr, parseDestZoneWithMods? ctx3 putAltRest, parseDestZoneWithMods? ctx3 putDefRest with
              | some cond, some (da, ma, _), some (dd, md, c4) =>
                reveal := true
                dest := dd; mods := md
                altDest? := some (da, ma); altDestIf? := some cond
                consumed := 3; ctx3 := c4
                return { reveal, shuffle, dest, mods, secondDest?, altDest?, altDestIf?, consumed, ctx := ctx3 }
              | _, _, _ => pure ()
      -- `Guidelight Pathmaker`: `"Search your library for <filter> and reveal it. Put it <d2> if its mana value is <N> or less. Otherwise, put it <d1>. [If you search your library this way, shuffle.]"`
      -- `Archdruid's Charm`: `"Search your library for <filter> and reveal it. Put it <d2> if it's <pred>. Otherwise, put it <d1>. Then shuffle."`
      if let some putD2Rest := pDropPrefixCI? s1 "put it " then
        if let some (d2Raw, mvCond) := pSplitFirstCI? putD2Rest " if its mana value is " then
          if let some mvStr := pDropSuffixCI? mvCond " or less" then
            if let some d1Raw := pDropPrefixCI? s2 "otherwise, put it " then
              match parseCountVal? mvStr, parseDestZoneWithMods? ctx3 d2Raw, parseDestZoneWithMods? ctx3 d1Raw with
              | some mvVal, some (d2, m2, _), some (d1, m1, c4) =>
                reveal := true
                dest := d1; mods := m1
                let condDest := some (Condition.all #[], ObjectPred.stat .manaValue .le mvVal false, d2, m2)
                consumed := 3; ctx3 := c4
                return { reveal, shuffle, dest, mods, secondDest?, conditionalDest? := condDest, consumed, ctx := ctx3 }
              | _, _, _ => pure ()
        else if let some (d2Raw, predCond) := (pSplitFirstCI? putD2Rest " if it's ").orElse (fun _ => pSplitFirstCI? putD2Rest " if it is ") then
          if let some d1Raw := pDropPrefixCI? s2 "otherwise, put it " then
            match parseNounPhrase predCond, parseDestZoneWithMods? ctx3 d2Raw, parseDestZoneWithMods? ctx3 d1Raw with
            | some np, some (d2, m2, _), some (d1, m1, c4) =>
              reveal := true
              dest := d1; mods := m1
              let cleanPred := match np.filter.pred with
                | .isKind .card => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
                | other => other
              let condDest := some (Condition.all #[], cleanPred, d2, m2)
              consumed := 3; ctx3 := c4
              return { reveal, shuffle, dest, mods, secondDest?, conditionalDest? := condDest, consumed, ctx := ctx3 }
            | _, _, _ => pure ()

  -- `Loyal Inventor`: `"Search your library for <filter>, reveal it, then shuffle. Put that card <d2> if <cond>. Otherwise, put that card <d1>."`
  if pLower after == "reveal it, then shuffle" || pLower after == "reveal that card, then shuffle" then
    if h2 : idx + 2 < sents.size then
      let s1 := pClean (sents[idx + 1]'(by omega))
      let s2 := pClean sents[idx + 2]
      if let some putD2Rest := (pDropPrefixCI? s1 "put that card ").orElse (fun _ => pDropPrefixCI? s1 "put it ") then
        if let some (d2Raw, condStr) := pSplitFirstCI? putD2Rest " if " then
          if let some d1Raw := (pDropPrefixCI? s2 "otherwise, put that card ").orElse (fun _ => pDropPrefixCI? s2 "otherwise, put it ") then
            match parseCondition condStr, parseDestZoneWithMods? ctx3 d2Raw, parseDestZoneWithMods? ctx3 d1Raw with
            | some cond, some (d2, m2, _), some (d1, m1, c4) =>
              reveal := true
              shuffle := true
              dest := d1; mods := m1
              let condDest := some (cond, ObjectPred.anyObject, d2, m2)
              consumed := 3; ctx3 := c4
              return { reveal, shuffle, dest, mods, firstDestCount, secondDest?, conditionalDest? := condDest, consumed, ctx := ctx3 }
            | _, _, _ => pure ()

  if pLower after == "reveal those cards" || pLower after == "reveal them" then
    reveal := true
    -- `Viewpoint Synchronization`: `"Put <N> of them <d1> and the other <d2>[, then shuffle]."`
    if h1 : idx + 1 < sents.size then
      let s1 := pClean sents[idx + 1]
      if let some putRest0 := pDropPrefixCI? s1 "put " then
        if let some (nStr, afterOfThem) := pSplitFirstCI? putRest0 " of them " then
          if let some n := parseNatWord? nStr then
            let (afterNoShuf, shuf1) :=
              match pDropSuffixCI? afterOfThem ", then shuffle" with
              | some a => (a, true)
              | none => (afterOfThem, false)
            if let some (d1Raw, d2Raw) := (pSplitFirstCI? afterNoShuf " and the other ").orElse
                (fun _ => pSplitFirstCI? afterNoShuf " and the rest ") then
              match parseDestZoneWithMods? ctx3 d1Raw, parseDestZoneWithMods? ctx3 d2Raw with
              | some (d1, m1, c3), some (d2, m2, c4) =>
                let _ := c3
                dest := d1; mods := m1; firstDestCount := n
                secondDest? := some (d2, m2)
                shuffle := shuf1; consumed := 2; ctx3 := c4
                return { reveal, shuffle, dest, mods, firstDestCount, secondDest?, consumed, ctx := ctx3 }
              | _, _ => pure ()
    if h2 : idx + 2 < sents.size then
      let s1 := pClean (sents[idx + 1]'(by omega))
      let s2Clean := pClean sents[idx + 2]
      let s2 := pLower s2Clean
      if let some (whoStr, pickRest) := pSplitFirstCI? s1 " chooses " then
        let nStr? := (pDropSuffixCI? pickRest " of them").orElse fun _ => pDropSuffixCI? pickRest " of those cards"
        if let some nStr := nStr? then
          if let some pickN := parseNatWord? nStr then
            let oppExpr : PlayerExpr :=
              if pLower whoStr == "an opponent" then .chosenBy .you (.exact 1) .opponent
              else (parsePlayerWithCtx ctx3 whoStr).map Prod.fst |>.getD (.chosenBy .you (.exact 1) .opponent)
            if s2 == "put the chosen cards into your hand and shuffle the rest into your library" then
              oppChooseToHand? := some (oppExpr, pickN)
              dest := .hand .controller
              shuffle := true
              consumed := 3
              return { reveal, shuffle, dest, mods, secondDest?, oppChooseToHand?, oppChooseDest?, consumed, ctx := ctx3 }
            if let some putRest0 := pDropPrefixCI? s2Clean "put the chosen cards " then
              let (putRest, shuf2) :=
                match pDropSuffixCI? putRest0 ", then shuffle" with
                | some a => (a, true)
                | none => (putRest0, false)
              if let some (d1Raw, d2Raw) := pSplitFirstCI? putRest " and the rest " then
                match parseDestZoneWithMods? ctx3 d1Raw, parseDestZoneWithMods? ctx3 d2Raw with
                | some (d1, m1, _), some (d2, m2, c4) =>
                  oppChooseToHand? := some (oppExpr, pickN)
                  oppChooseDest? := some (d1, m1)
                  dest := d2
                  mods := m2
                  shuffle := shuf2
                  consumed := 3
                  return { reveal, shuffle, dest, mods, secondDest?, oppChooseToHand?, oppChooseDest?, consumed, ctx := c4 }
                | _, _ => pure ()

  if after.isEmpty then
    if h : idx + consumed < sents.size then
      let nxt := pClean sents[idx + consumed]
      let nxtLow := pLower nxt
      if nxtLow.startsWith "reveal " || nxtLow.startsWith "put " then
        after := nxt
        consumed := consumed + 1

  if let some r := (pDropPrefixCI? after "reveal it, and ").orElse
      (fun _ => (pDropPrefixCI? after "reveal them, and ").orElse
        (fun _ => (pDropPrefixCI? after "reveal it, ").orElse
          (fun _ => (pDropPrefixCI? after "reveal them, ").orElse
            (fun _ => (pDropPrefixCI? after "reveal that card, ").orElse
              (fun _ => pDropPrefixCI? after "reveal those cards, "))))) then
    reveal := true; after := r

  -- Special pattern: `"then shuffle and put that card on top"` / `"then shuffles and puts that card on top"`
  if ((pLower after).startsWith "then shuffle and put " || (pLower after).startsWith "then shuffles and puts ") &&
      (pLower after).contains "on top" then
    shuffle := true
    dest := .library .owner .top false
  else
    -- Peel trailing `", shuffle, then discard a card at random"` (`Cool but Rude`)
    if let some bShufDisc := pDropSuffixCI? after ", shuffle, then discard a card at random" then
      shuffle := true
      discardAtRandomAfterShuffle := true
      after := bShufDisc
    -- Peel trailing `", then shuffle and you gain N life"` (`Riveteers Overlook`)
    if let some (preShuf, lifeTail) := pSplitFirstCI? after ", then shuffle and you gain " then
      if let some nStr := pDropSuffixCI? lifeTail " life" then
        if let some n := parseNatWord? nStr then
          shuffle := true
          trailingGainLife? := some n
          after := preShuf
    -- Peel trailing `", then shuffle(s)"` / `"then shuffle(s)"`
    if let some b := (pDropSuffixCI? after ", then shuffle").orElse
        (fun _ => (pDropSuffixCI? after ", then shuffles").orElse
          (fun _ => (pDropSuffixCI? after ", then shuffle your library").orElse
            (fun _ => (pDropSuffixCI? after " then shuffle").orElse
              (fun _ => pDropSuffixCI? after " then shuffles")))) then
      shuffle := true; after := b
    if let some bDisc := pDropSuffixCI? after ", discard a card at random" then
      discardAtRandomBeforeShuffle := true
      after := bDisc
    if let some (preAtt, attTargetStr) := (pSplitFirstCI? after ", attach it to ").orElse
        (fun _ => (pSplitFirstCI? after ", and attach it to ").orElse
          (fun _ => pSplitFirstCI? after " and attach it to ")) then
      if let some np := parseNounPhrase attTargetStr then
        attachToMatching? := some np.filter.pred
        after := preAtt
    if pLower after == "unlinked_exile them" || pLower after == "unlinked_exile it" ||
        pLower after == "exile that card" || pLower after == "exile those cards" then
      dest := .exile
    else if pLower after == "exile them" || pLower after == "exile it" then
      dest := .exile
      mods := { mods with linkToSource := true }
    else if pLower after == "exile it face down" || pLower after == "exile them face down" then
      dest := .exile
      mods := { mods with enterFaceDown := true, linkToSource := true }
    else
      -- Parse `"put(s) <N> of them / it / them / that card / one <dest> [and one/the other <dest2>]"`
      let (putBody, parsedFirstCnt) : String × Nat :=
        match pDropPrefixCI? after "put " with
        | some pRest =>
          match pSplitFirstCI? pRest " of them " with
          | some (nStr, afterOf) =>
            match parseNatWord? nStr with
            | some n => (afterOf, n)
            | none => (after, 1)
          | none =>
            (((pDropPrefixCI? after "put it ").orElse fun _ =>
              (pDropPrefixCI? after "puts it ").orElse fun _ =>
              (pDropPrefixCI? after "put them ").orElse fun _ =>
              (pDropPrefixCI? after "puts them ").orElse fun _ =>
              (pDropPrefixCI? after "put that card ").orElse fun _ =>
              (pDropPrefixCI? after "puts that card ").orElse fun _ =>
              (pDropPrefixCI? after "put those cards ").orElse fun _ =>
              (pDropPrefixCI? after "puts those cards ").orElse fun _ =>
              pDropPrefixCI? after "put one ").getD after, 1)
        | none =>
          (((pDropPrefixCI? after "puts it ").orElse fun _ =>
            (pDropPrefixCI? after "puts them ").orElse fun _ =>
            (pDropPrefixCI? after "puts that card ").orElse fun _ =>
            pDropPrefixCI? after "puts those cards ").getD after, 1)
      firstDestCount := parsedFirstCnt
      let (d1Raw, d2Raw?, altRaw?) : String × Option String × Option String :=
        match (pSplitFirstCI? putBody " and one ").orElse (fun _ => pSplitFirstCI? putBody " and the other ") with
        | some (a, b) => (a, some b, none)
        | none =>
          match pSplitFirstCI? putBody " or " with
          | some (a, b) =>
            let bLow := pLower b
            if (pLower a).contains "library" || bLow.contains "bottom" || bLow.contains "top" then
              (putBody, none, none)
            else
              let bFull := if bLow == "graveyard" then "into your graveyard" else b
              (a, none, some bFull)
          | none => (putBody, none, none)
      if let some (d1, m1, c3) := parseDestZoneWithMods? ctx3 d1Raw then
        dest := d1; mods := m1; ctx3 := c3
      if let some d2Str := d2Raw? then
        if let some (d2, m2, c4) := parseDestZoneWithMods? ctx3 d2Str then
          secondDest? := some (d2, m2); ctx3 := c4
      if let some altStr := altRaw? then
        if let some (da, ma, c4) := parseDestZoneWithMods? ctx3 altStr then
          altDest? := some (da, ma); ctx3 := c4
  return { reveal, shuffle, dest, mods, firstDestCount, secondDest?, altDest?, altDestIf?, discardAtRandomBeforeShuffle, discardAtRandomAfterShuffle, trailingGainLife?, oppChooseToHand?, attachToMatching?, consumed, ctx := ctx3 }

@[noinline] private def parseSearchFollowupSents (ctx : DiscourseCtx) (sents : Array String) (idx : Nat)
    (consumed0 : Nat) (shuffle0 : Bool) : Bool × Option Condition × Option (Condition × ObjectPred × DestZoneSpec × MoveMods) × Option (Condition × DestZoneSpec × MoveMods) × Nat := Id.run do
  let mut shuffle := shuffle0
  let mut consumed : Nat := consumed0
  -- Optional next sentence: `"If you search your library this way, shuffle."` or `"Then shuffle."`
  if h : idx + consumed < sents.size then
    let nxtLow := pLower (pClean sents[idx + consumed])
    if nxtLow == "then shuffle" || nxtLow == "shuffle" ||
        nxtLow == "then that player shuffles" || nxtLow == "that player shuffles" ||
        nxtLow == "if you search your library this way, shuffle" ||
        nxtLow == "if you searched your library this way, shuffle" ||
        nxtLow == "if they search their library this way, they shuffle" ||
        nxtLow == "if that player searches their library this way, they shuffle" then
      shuffle := true
      consumed := consumed + 1

  -- Optional next sentence: `"If <cond>, untap it."`
  let mut untapIf? : Option Condition := none
  if h : idx + consumed < sents.size then
    let nxt := pClean sents[idx + consumed]
    if let some restIf := pDropPrefixCI? nxt "if " then
      if let some (cStr, thenStr) := pSplitFirstCI? restIf ", " then
        let tl := pLower thenStr
        if tl == "untap it" || tl == "untap that land" then
          if let some cond := parseCondition cStr then
            untapIf? := some cond
            consumed := consumed + 1

  -- Optional next sentence: `"If <cond> and the revealed card is <pred>, put that card <dest2> instead of putting it <dest1>"` (`Celestial Reunion`)
  let mut conditionalDest? : Option (Condition × ObjectPred × DestZoneSpec × MoveMods) := none
  if h : idx + consumed < sents.size then
    let nxt := pClean sents[idx + consumed]
    if let some restIf := pDropPrefixCI? nxt "if " then
      if let some (condPair, putTail) := (pSplitFirstCI? restIf ", put that card ").orElse
          (fun _ => pSplitFirstCI? restIf ", put those cards ") then
        if let some (cStr, predPart) := pSplitFirstCI? condPair " and the revealed card is " then
          if let some (d2Raw, _) := (pSplitFirstCI? putTail " instead of putting it ").orElse
              (fun _ => pSplitFirstCI? putTail " instead of putting them ") then
            let pred? : Option ObjectPred :=
              let pl := pLower predPart
              if pl == "the chosen type" || pl == "permanent of the chosen type" then some (.hasSubtype .chosenOnSource)
              else (parseNounPhrase predPart).map (·.filter.pred)
            match parseCondition cStr, pred?, parseDestZoneWithMods? ctx d2Raw with
            | some cond, some pred, some (d2, m2, _) =>
              conditionalDest? := some (cond, pred, d2, m2)
              consumed := consumed + 1
            | _, _, _ => pure ()
        else if let some predPart := pDropPrefixCI? condPair "the revealed card is " then
          if let some (d2Raw, _) := (pSplitFirstCI? putTail " instead of putting it ").orElse
              (fun _ => pSplitFirstCI? putTail " instead of putting them ") then
            let pred? : Option ObjectPred :=
              let pl := pLower predPart
              if pl == "the chosen type" || pl == "permanent of the chosen type" then some (.hasSubtype .chosenOnSource)
              else (parseNounPhrase predPart).map fun np =>
                match np.filter.pred with
                | .isKind .card => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
                | other => other
            match pred?, parseDestZoneWithMods? ctx d2Raw with
            | some pred, some (d2, m2, _) =>
              conditionalDest? := some (.all #[], pred, d2, m2)
              consumed := consumed + 1
            | _, _ => pure ()
        else if let some d2Raw := pDropSuffixCI? putTail " instead" then
          match parseCondition condPair, parseDestZoneWithMods? ctx d2Raw with
          | some cond, some (d2, m2, _) =>
            conditionalDest? := some (cond, .anyObject, d2, m2)
            consumed := consumed + 1
          | _, _ => pure ()
        else if let some mvTail := pDropPrefixCI? condPair "its mana value is " then
          if let some mvStr := pDropSuffixCI? mvTail " or less" then
            if let some (d2Raw, _) := (pSplitFirstCI? putTail " instead of putting it ").orElse
                (fun _ => pSplitFirstCI? putTail " instead of putting them ") then
              match parseCountVal? mvStr, parseDestZoneWithMods? ctx d2Raw with
              | some mvVal, some (d2, m2, _) =>
                conditionalDest? := some (.all #[], .stat .manaValue .le mvVal false, d2, m2)
                consumed := consumed + 1
              | _, _ => pure ()
        else if let some (d2Raw, _) := (pSplitFirstCI? putTail " instead of putting it ").orElse
            (fun _ => pSplitFirstCI? putTail " instead of putting them ") then
          match parseCondition condPair, parseDestZoneWithMods? ctx d2Raw with
          | some cond, some (d2, m2, _) =>
            conditionalDest? := some (cond, .anyObject, d2, m2)
            consumed := consumed + 1
          | _, _ => pure ()

  -- Optional next sentence: `"If <cond>, you may put that card <altDest> instead."` (`Scholar of New Horizons` canonical RT)
  let mut altDestIfOut? : Option (Condition × DestZoneSpec × MoveMods) := none
  if h : idx + consumed < sents.size then
    let nxt := pClean sents[idx + consumed]
    if let some restIf := pDropPrefixCI? nxt "if " then
      if let some (cStr, putTail) := pSplitFirstCI? restIf ", you may put that card " then
        if let some altDestStr := pDropSuffixCI? putTail " instead" then
          match parseCondition cStr, parseDestZoneWithMods? ctx altDestStr with
          | some cond, some (da, ma, _) =>
            altDestIfOut? := some (cond, da, ma)
            consumed := consumed + 1
          | _, _ => pure ()

  return (shuffle, untapIf?, conditionalDest?, altDestIfOut?, consumed)

/-- Parse a `"search <zones> for <count> <filter> card(s) ..."` clause (plus optional
following `"If <cond>, untap it."` or `"If you search your library this way, shuffle."`
sentences), returning `(Instruction × consumedSentences × DiscourseCtx)`. -/
def parseSearchLibrarySeq? (ctx : DiscourseCtx) (sents : Array String) (idx : Nat) :
    Option (Instruction × Nat × DiscourseCtx) := Id.run do
  let some sentRaw := sents[idx]? | return none
  let sent := pClean sentRaw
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
  let ctxSearch := if searcher == .you then ctx1 else { ctx1 with lastPlayer? := some searcher }
  let some (zones, ctx2) := parseZoneSetWithCtx ctxSearch zonesRaw | return none
  let (specPart0, afterSpec, exileRest) := splitSearchActionPart restFor
  let (specPart, whereXVal?) : String × Option ValueExpr :=
    match pSplitFirstCI? specPart0 ", where x is " with
    | some (a, b) => (a, parseValueExpr b)
    | none =>
      match pDropPrefixCI? afterSpec "where x is " with
      | some b => (specPart0, parseValueExpr b)
      | none => (specPart0, none)
  let afterSpec := if (pLower afterSpec).startsWith "where x is " then "" else afterSpec
  let (count0, filterPred0, secondFilter?, extraFilters, gc?) := parseSearchCountAndFilter ctx2 specPart
  let count : ExprCountRange :=
    match whereXVal? with
    | some wv =>
      match count0 with
      | .upTo .chosenX => .upTo wv
      | .exact .chosenX => .exact wv
      | other => other
    | none => count0
  let filterPred : ObjectPred :=
    match ctx2.lastActionVar? with
    | some v =>
      ({ onObjectExpr := fun | .stepObjects ⟨0⟩ => .stepObjects v | o => o } : ExprTransform).mapObjectPred filterPred0
    | none => filterPred0
  let parsed0 := parseSearchAfterClauses ctx2 sents idx afterSpec exileRest
  let parsed :=
    if searcher != .you && !(pLower afterSpec).contains "under your control" then
      let dest' := match parsed0.dest with | .battlefield .controller => .battlefield (.player searcher) | d => d
      { parsed0 with dest := dest' }
    else parsed0
  if exileRest then
    return some (.player (.searchLibrary {
      searcher, zones, filter := filterPred, secondFilter?, extraFilters, count, groupConstraint? := gc?
      dest := parsed.dest, mods := parsed.mods, secondDest? := parsed.secondDest?
      reveal := parsed.reveal, shuffle := parsed.shuffle, exileRest
    }), parsed.consumed, parsed.ctx)
  if parsed.oppChooseToHand?.isSome then
    return some (.player (.searchLibrary {
      searcher, zones, filter := filterPred, secondFilter?, extraFilters, count, groupConstraint? := gc?
      dest := parsed.dest, mods := parsed.mods, secondDest? := parsed.secondDest?
      reveal := parsed.reveal, shuffle := parsed.shuffle, exileRest
      oppChooseToHand? := parsed.oppChooseToHand?, oppChooseDest? := parsed.oppChooseDest?
    }), parsed.consumed, parsed.ctx)
  let (shuffle, untapIf?, conditionalDestFollow?, altDestIfFollow?, consumed) :=
    parseSearchFollowupSents parsed.ctx sents idx parsed.consumed parsed.shuffle
  let conditionalDest? := parsed.conditionalDest?.orElse fun _ => conditionalDestFollow?
  let (altDest?, altDestIf?) :=
    match parsed.altDest?, parsed.altDestIf?, altDestIfFollow? with
    | some ad, some c, _ => (some ad, some c)
    | _, _, some (c, da, ma) => (some (da, ma), some c)
    | ad, c, none => (ad, c)

  if parsed.discardAtRandomAfterShuffle then
    let searchStep : Instruction := .player (.searchLibrary {
      searcher, zones, filter := filterPred, extraFilters, count, groupConstraint? := gc?
      dest := parsed.dest, mods := parsed.mods, secondDest? := parsed.secondDest?
      reveal := parsed.reveal, shuffle, exileRest, untapIf?
    })
    let discStep : Instruction := .moveZone (.inZones (.handOf searcher) .anyObject) .graveyard .discard {
      choice? := some { chooser := .player searcher, count := .exact (.const 1), atRandom := true }
    }
    return some (.seq #[searchStep, discStep], consumed, parsed.ctx)

  if parsed.discardAtRandomBeforeShuffle then
    let searchStep : Instruction := .player (.searchLibrary {
      searcher, zones, filter := filterPred, extraFilters, count, groupConstraint? := gc?
      dest := parsed.dest, mods := parsed.mods, secondDest? := parsed.secondDest?
      reveal := parsed.reveal, shuffle := false, exileRest, untapIf?
    })
    let discStep : Instruction := .moveZone (.inZones (.handOf searcher) .anyObject) .graveyard .discard {
      choice? := some { chooser := .player searcher, count := .exact (.const 1), atRandom := true }
    }
    let steps : Array Instruction :=
      if shuffle then #[searchStep, discStep, .player (.shuffle searcher)]
      else #[searchStep, discStep]
    return some (.seq steps, consumed, parsed.ctx)

  let searchInstr : Instruction := .player (.searchLibrary {
    searcher, zones, filter := filterPred, secondFilter?, extraFilters, count, groupConstraint? := gc?
    dest := parsed.dest, mods := parsed.mods, firstDestCount := parsed.firstDestCount
    secondDest? := parsed.secondDest?, altDest?, altDestIf?
    reveal := parsed.reveal, shuffle, exileRest, untapIf?, conditionalDest?
    attachToMatching? := parsed.attachToMatching?
  })
  if let some n := parsed.trailingGainLife? then
    return some (.seq #[searchInstr, .life (.gain .you (.const (Int.ofNat n)))], consumed, parsed.ctx)
  return some (searchInstr, consumed, parsed.ctx)

/-! ### `RestPlacement` Parser -/

/-- Parse a `"put the rest ..."` / `"shuffle the rest ..."` / `"exile the rest"` sentence into `RestPlacement`. -/
def parseRestPlacement? (raw : String) : Option RestPlacement :=
  let l := pLower (pClean raw)
  let looksLikeRest :=
    l.startsWith "put the rest" || l.startsWith "puts the rest" ||
    l.startsWith "then put the rest" || l.startsWith "put them " ||
    l.startsWith "put the other" || l.startsWith "put each other" ||
    l.startsWith "put all revealed cards" ||
    l.startsWith "then put all cards revealed this way" ||
    l.startsWith "put all cards revealed this way" ||
    l.startsWith "put those cards" || l.startsWith "put that card" ||
    l.startsWith "shuffle the rest" || l.startsWith "shuffles the rest" ||
    l.startsWith "then shuffle" || l.startsWith "exile the rest" ||
    l.startsWith "if you don't put" || l.startsWith "if you didn't put" ||
    l.contains "the rest " || l.contains "the other cards" || l.contains "each other card" ||
    l.contains "back in any order"
  if !looksLikeRest then none
  else if l.contains "back in any order" || (l.contains "top" && l.contains "any order") then some .topAnyOrder
  else if l.contains "bottom" && l.contains "random order" then some .bottomRandom
  else if l.contains "bottom" && l.contains "any order" then some .bottomAnyOrder
  else if l.contains "you may put it on the bottom" || l.contains "you may put the rest on the bottom" then some .optionalBottom
  else if l.contains "bottom" then some .bottomRandom
  else if l.contains "you may put it into your graveyard" || l.contains "you may put the rest into your graveyard" then some .optionalGraveyard
  else if l.contains "into your hand" || l.contains "to your hand" then some .hand
  else if l.contains "graveyard" then some .graveyard
  else if l.startsWith "exile the rest" || l.contains "into exile" then some .exile
  else if l.contains "shuffle" && l.contains "library" then some .shuffleIntoLibrary
  else none

end Mtg.Engine.Parser
