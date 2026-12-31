import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.Trigger
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.RefObjDest
import Mtg.Engine.Card.Parser.RefObjValue

/-!
# Stage-4b Atomic Instruction Grammar — Zone Movement (`AtomicInstr/ZoneMove`)

Lead-verb and subject-verb handlers for zone-movement instructions:
- Lead verbs: `manifest`, `destroy`, `exile`, `return`, `put` (zone placement),
  `move` (zone placement), `sacrifice`, `discard`, `mill`, `shuffle`.
- Subject-verb forms: `The owner(s) of <obj> draws/puts/shuffles ...`,
  `<obj>'s owner puts/shuffles/draws ...`, `<who> manifests/shuffles/puts/exiles ...`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

private def returnDestSeps : Array String := #[
  " to its owner's hand", " to their owners' hands", " to their owner's hand", " to your hand", " into your hand",
  " to their hand", " into their hand",
  " to its owner's graveyard", " to your graveyard",
  " to the battlefield", " onto the battlefield",
  " under your control", " under its owner's control", " under their control"
]

private def putChoiceDestSeps : Array String := #[
  " onto the battlefield", " into your hand", " into its owner's hand", " to its owner's hand",
  " into your graveyard", " into exile", " on top of ", " on the bottom of ",
  " into its owner's library", " into your library"
]

private def putZoneDestSeps : Array String := #[
  " onto the battlefield", " into your hand", " into its owner's hand", " to its owner's hand",
  " into their owners' hands", " to their owners' hands", " into their owner's hand",
  " into your graveyard", " into its owner's graveyard", " into their graveyard", " into exile",
  " on top of ", " on the bottom of ", " on the bottom", " on your choice of ", " on their choice of ", " on its owner's choice of ",
  " into its owner's library", " into their library", " into your library"
]

private def moveZoneDestSeps : Array String := #[
  " into its owner's hand", " into your hand", " into its owner's graveyard", " into your graveyard",
  " onto the battlefield", " into exile"
]

private def exileUntilLeavesSuffixes : Array String := #[
  " until this permanent leaves the battlefield",
  " until this creature leaves the battlefield",
  " until this vehicle leaves the battlefield",
  " until this equipment leaves the battlefield",
  " until this aura leaves the battlefield",
  " until this artifact leaves the battlefield",
  " until this enchantment leaves the battlefield",
  " until this saga leaves the battlefield",
  " until this leaves the battlefield"
]

/-- Zone-placement portion of `"put ..."` (invoked after counter placement fails). -/
def parsePutZoneMove? (ctx : DiscourseCtx) (_norm : String) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let some rest := sl.dropPrefixLow? "put " | return none
  let rSl := LowerSlice.of rest
  -- `Yidaro, Wandering Monster`: `"put it / this permanent onto the battlefield from your graveyard"` (and rendered `"put this permanent matching in a graveyard onto the battlefield"`)
  if rSl.low == "it onto the battlefield from your graveyard" ||
      rSl.low == "this card onto the battlefield from your graveyard" ||
      rSl.low == "this permanent onto the battlefield from your graveyard" ||
      rSl.low == "this creature onto the battlefield from your graveyard" then
    return some (.moveZone (.filter .this (.inZone .graveyard)) (.battlefield .controller) .put {}, true, ctx)
  -- Leading destination (`"put onto the battlefield under your control <objs>"`, `Supper for Spiders`)
  if let some objsRest := rSl.dropPrefixLow? "onto the battlefield under your control " then
    if let some (obj, ctx1) := parseObjWithCtx ctx objsRest then
      return some (.moveZone obj (.battlefield .controller) .put {}, true, ctx1)
  -- `Alberix, the Trade Planet`: `"put <N> of <pool> <dest>"`
  if let some (cntStr, ofTail) := rSl.splitFirstLow? " of " then
    if let some cnt := parseCountVal? cntStr then
      for sep in putChoiceDestSeps do
        if let some (poolPart, tailPart) := (LowerSlice.of ofTail).splitFirstLow? sep then
          let destFull := (sep.trimAscii.copy ++ " " ++ tailPart).trimAscii.copy
          if let some (poolObj, ctx1) := parseObjWithCtx ctx poolPart then
            if let some (dest, mods, ctx2) := parseDestZoneWithMods? ctx1 destFull then
              let ch : MoveChoiceSpec := { chooser := .controller, count := .exact cnt }
              return some (.moveZone poolObj dest .put { mods with choice? := some ch }, true, ctx2)
  -- `Processing Plant` / `Ulamog's Nullifier`: `"put <N> card(s) an opponent owns / your opponents own from/in exile into ... graveyard(s)"`
  for (exPfx, exSfx) in #[
      (" an opponent owns from exile into that player's graveyard", ""),
      (" an opponent owns from exile into its owner's graveyard", ""),
      (" an opponent owns in exile into its owner's graveyard", ""),
      (" your opponents own from exile into their owners' graveyards", ""),
      (" your opponents own in exile into their owners' graveyards", ""),
      (" your opponents own from exile into its owner's graveyard", "")
    ] do
    if let some cntCardPart := rSl.dropSuffixLow? (exPfx ++ exSfx) then
      let cntStr? : Option String :=
        if lower cntCardPart == "a card" then some "1"
        else (dropSuffixCI? cntCardPart " cards").orElse (fun _ => dropSuffixCI? cntCardPart " card")
      if let some cntStr := cntStr? then
        if let some cnt := parseCountVal? cntStr then
          let pool : ObjectExpr := .inZones .exile (.all #[.isKind .card, .ownedBy .opponent])
          let ch : MoveChoiceSpec := { chooser := .controller, count := .exact cnt }
          return some (.moveZone pool .graveyard .put { choice? := some ch }, true, ctx)
  -- `Call from the Grave`: `"put a random creature from a random graveyard into play under your control"`
  if rSl.low == "a random creature from a random graveyard into play under your control" ||
      rSl.low == "a creature card in a graveyard onto the battlefield under your control at random" ||
      rSl.low == "a from creature card in a graveyard onto the battlefield under your control at random" then
    let pool : ObjectExpr := .inZones .anyGraveyard (.all #[.hasType .creature, .isKind .card])
    let ch : MoveChoiceSpec := { chooser := .controller, count := .exact (.const 1), atRandom := true, randomOwnerZone := true }
    return some (.moveZone pool (.battlefield .controller) .put { choice? := some ch }, true, ctx)
  -- Direct `"put all [the] cards from <zone> <dest>"` (`Endurance`)
  if let some afterAll := (rSl.dropPrefixLow? "all the cards from ").orElse (fun _ => rSl.dropPrefixLow? "all cards from ") then
    let aaSl := LowerSlice.of afterAll
    for sep in putChoiceDestSeps do
      if let some (zonePart, tailPart) := aaSl.splitFirstLow? sep then
        let destFull := (sep.trimAscii.copy ++ " " ++ tailPart).trimAscii.copy
        if let some (zs, ctx1) := parseZoneSetWithCtx ctx zonePart then
          if let some (dest, mods, ctx2) := parseDestZoneWithMods? ctx1 destFull then
            return some (.moveZone (.inZones zs .anyObject) dest .put mods, true, ctx2)
  -- Choice zone placement: `"put <who> chooses <choice> from <pool> <dest>"` OR `"put <choice> [<pred>] from <pool/zone> <dest>"`
  let choiceFromPair? : Option (DestOwnerSpec × String × String × DiscourseCtx) :=
    match rSl.splitFirstLow? " chooses " with
    | some (wStr, afterCh) =>
      match parsePlayerWithCtx ctx wStr, splitFirstUnquotedCI? afterCh " from " with
      | some (p, c1), some (chS, afterF) => some (.player p, chS, afterF, c1)
      | _, _ => none
    | none =>
      match rSl.splitFirstLow? " from " with
      | some (chS, afterF) =>
        let chLow := lower chS
        if DiscourseCtx.isSelfPhrase chS || chLow == "it" || chLow == "them" ||
            chLow.startsWith "that " || chLow.contains "target " ||
            chLow.startsWith "all " then none
        else some (.controller, chS, afterF, ctx)
      | none => none
  if let some (chooser, choicePart00, afterFrom, ctx0) := choiceFromPair? then
    let (choicePart0, putAtRand) :=
      match dropSuffixCI? choicePart00 " at random" with
      | some a => (a, true)
      | none => (choicePart00, false)
    let (choicePart, groupConstraint?) : String × Option GroupTargetConstraint :=
      match dropSuffixCI? choicePart0 " with different names" with
      | some a => (a, some .distinctNames)
      | none => (choicePart0, none)
    let afSl := LowerSlice.of afterFrom
    for sep in putChoiceDestSeps do
      if let some (poolPart, tailPart) := afSl.splitFirstLow? sep then
        let destFull := (sep.trimAscii.copy ++ " " ++ tailPart).trimAscii.copy
        -- `"put a creature card and/or a land card from your hand onto the battlefield"` (`Michelangelo, Improviser`)
        if (lower choicePart).contains " and/or " then
          let pieces := choicePart.splitOn " and/or " |>.map cleanClause |>.filter (!·.isEmpty)
          let parsedTypes : List CardType := pieces.filterMap fun pc =>
            let p1 := ((dropPrefixCI? pc "an ").orElse fun _ => dropPrefixCI? pc "a ") |>.getD pc
            let p2 := (dropSuffixCI? p1 " card").getD p1
            CardType.ofOracle? p2
          if parsedTypes.length == pieces.length && parsedTypes.length >= 2 then
            if let some (zs, ctx1) := parseZoneSetWithCtx ctx0 poolPart then
              if let some (dest, mods, ctx2) := parseDestZoneWithMods? ctx1 destFull then
                let cts := parsedTypes.toArray
                let pred := ObjectPred.orAny (cts.map ObjectPred.hasType)
                let ch : MoveChoiceSpec := { chooser, count := .upTo (.const (Int.ofNat cts.size)), onePerType := cts, groupConstraint? }
                return some (.moveZone (.inZones zs pred) dest .put { mods with choice? := some ch }, true, ctx2)
        let poolAndCount? : Option (ObjectExpr × ExprCountRange × DiscourseCtx) :=
          let pLow := lower (cleanClause poolPart)
          if pLow == "among them" || pLow == "among those cards" || pLow == "among those objects" ||
              pLow == "among the cards milled this way" || pLow == "among the cards exiled this way" ||
              pLow == "among the cards revealed this way" || pLow == "among the cards discarded this way" ||
              pLow == "among the cards put into your graveyard this way" ||
              pLow == "among the cards put into a graveyard this way" then
            match ctx0.lastActionVar? with
            | some v =>
              let (cntR, fStr0) : ExprCountRange × String :=
                if let some r := dropPrefixCI? choicePart "any number of " then (.anyNumber, r)
                else match parseExprCountRange? choicePart with
                | some pair => pair
                | none =>
                  if let some r := (dropPrefixCI? choicePart "an ").orElse fun _ => dropPrefixCI? choicePart "a " then
                    (.exact (.const 1), r)
                  else (.exact (.const 1), choicePart)
              let fClean := ((dropSuffixCI? fStr0 " cards").orElse fun _ => dropSuffixCI? fStr0 " card") |>.getD fStr0
              let rawPred0 : ObjectPred :=
                if fClean.isEmpty || lower fClean == "card" || lower fClean == "cards" then .anyObject
                else (parseNounPhrase fStr0).map (·.filter.pred)
                  |>.orElse (fun _ => (parseNounPhrase (fClean ++ " card")).map (·.filter.pred))
                  |>.getD .anyObject
              let pred : ObjectPred :=
                match rawPred0 with
                | .isKind .card => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
                | other => other
              let poolObj : ObjectExpr := if pred == .anyObject then .stepObjects v else .filter (.stepObjects v) pred
              some (poolObj, cntR, ctx0)
            | none => none
          else
          let chLow := lower choicePart
          let isBareChoiceCount :=
            chLow == "any number of" || chLow == "any number" || chLow == "a" || chLow == "an" ||
            (parseCountVal? choicePart).isSome ||
            (match parseExprCountRange? (choicePart ++ " card") with
             | some (_, rem) => lower (cleanClause rem) == "card"
             | none => false)
          match (if isBareChoiceCount then parseObjWithCtx ctx0 poolPart else none) with
          | some (poolObj0, ctx1) =>
            let poolObj := match poolObj0 with
              | .inZones zs (.isKind .card) => .inZones zs .anyObject
              | other => other
            let cntR : ExprCountRange :=
              if lower choicePart == "any number of" || lower choicePart == "any number" then .anyNumber
              else match parseCountVal? choicePart with
              | some v => .exact v
              | none => (parseExprCountRange? (choicePart ++ " card")).map Prod.fst |>.getD (.exact (.const 1))
            some (poolObj, cntR, ctx1)
          | none =>
            let (poolZonePart, extraPred?) : String × Option ObjectPred :=
              match (splitFirstUnquotedCI? poolPart " that was put there from their library this turn").orElse
                  (fun _ => splitFirstUnquotedCI? poolPart " that was put there from its owner's library this turn") with
              | some (zPart, _) => (zPart, some (.history .putIntoGraveyardFromLibraryThisTurn))
              | none => (poolPart, none)
            match parseZoneSetWithCtx ctx0 poolZonePart with
            | some (zs, ctx1) =>
              let (cntR, fStr0) : ExprCountRange × String :=
                if let some r := dropPrefixCI? choicePart "any number of " then (.anyNumber, r)
                else (parseExprCountRange? choicePart).getD (.exact (.const 1), choicePart)
              let fSl := LowerSlice.ofClean fStr0
              let (fStr, hasChosenType) : String × Bool :=
                match (fSl.dropSuffixLow? " of that type").orElse (fun _ => fSl.dropSuffixLow? " of the chosen type") with
                | some pre => (pre, true)
                | none => (fStr0, false)
              let rawPred0 : ObjectPred := (parseNounPhrase fStr).map (fun np => np.filter.pred) |>.getD .anyObject
              let rawPred : ObjectPred :=
                if hasChosenType then
                  let sr : SubtypeRef := match ctx.lastActionVar? with | some v => .fromStep v | none => .chosenOnSource
                  match rawPred0 with
                  | .all ps => .all (ps.push (.hasSubtype sr))
                  | p => .all #[p, .hasSubtype sr]
                else rawPred0
              let basePred : ObjectPred := if rawPred == .isKind .card then .anyObject else rawPred
              let pred : ObjectPred :=
                match extraPred? with
                | some ep =>
                  if basePred == .anyObject then ep
                  else match basePred with
                    | .all ps => ObjectPred.andAll (rankObjectPreds (ps.push ep))
                    | p => ObjectPred.andAll (rankObjectPreds #[p, ep])
                | none => basePred
              some (.inZones zs pred, cntR, ctx1)
            | none => none
        if let some (poolObj, cntR, ctx1) := poolAndCount? then
          if let some (dest, mods, ctx2) := parseDestZoneWithMods? ctx1 destFull then
            let ch : MoveChoiceSpec := { chooser, count := cntR, atRandom := putAtRand, groupConstraint? }
            return some (.moveZone poolObj dest .put { mods with choice? := some ch }, true, ctx2)
  -- `"put one of them onto the battlefield"` (`Colossal Grave-Reaver`)
  for sep in putZoneDestSeps do
    if let some (objPart0, tailPart) := rSl.splitFirstLow? sep then
      let oLow := lower (cleanClause objPart0)
      if oLow == "one of them" || oLow == "one of those cards" || oLow == "one of those creatures" then
        let srcObj := ctx.lastSubject?.getD (if ctx.isTrigger then .triggerSubject else .this)
        let destFull := (sep.trimAscii.copy ++ " " ++ tailPart).trimAscii.copy
        if let some (dest, mods, ctx2) := parseDestZoneWithMods? ctx destFull then
          return some (.moveZone srcObj dest .put { mods with choice? := some { chooser := .controller, count := .exact (.const 1) } }, true, ctx2)
      if oLow == "a commander you own from the command zone" || oLow == "a commander from your command zone" then
        let destFull := (sep.trimAscii.copy ++ " " ++ tailPart).trimAscii.copy
        if let some (dest, mods, ctx2) := parseDestZoneWithMods? ctx destFull then
          let cmdPool : ObjectExpr := .inZones { zones := #[.command], owner := .ofPlayer .you } .isCommander
          return some (.moveZone cmdPool dest .put { mods with choice? := some { chooser := .controller, count := .exact (.const 1) } }, true, ctx2)
  -- Filtered choice from prior step (`"put up to one land card discarded this way onto the battlefield tapped under your control"`)
  if let some v := ctx.lastActionVar? then
    for sep in putZoneDestSeps do
      if let some (objPart0, tailPart) := rSl.splitFirstLow? sep then
        let oSl := LowerSlice.of objPart0
        let wayPre? : Option String :=
          (oSl.dropSuffixLow? " discarded this way").orElse fun _ =>
          (oSl.dropSuffixLow? " milled this way").orElse fun _ =>
          (oSl.dropSuffixLow? " exiled this way").orElse fun _ =>
          (oSl.dropSuffixLow? " put into a graveyard this way").orElse fun _ =>
          (oSl.dropSuffixLow? " put into your graveyard this way").orElse fun _ =>
          oSl.dropSuffixLow? " revealed this way"
        if let some preWay := wayPre? then
          if let some eachRest := (dropPrefixCI? preWay "each ").orElse (fun _ => dropPrefixCI? preWay "all ") then
            let fRaw := ((dropSuffixCI? eachRest " cards").orElse fun _ => dropSuffixCI? eachRest " card") |>.getD eachRest
            let pred : ObjectPred :=
              if fRaw.isEmpty then .anyObject
              else
                let rawP := (parseNounPhrase eachRest).map (·.filter.pred)
                  |>.orElse (fun _ => (parseNounPhrase fRaw).map (·.filter.pred))
                  |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
                  |>.getD .anyObject
                match rawP with
                | .isKind .card => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
                | other => other
            let poolObj : ObjectExpr :=
              if pred == .anyObject then .stepObjects v
              else .filter (.stepObjects v) pred
            let destFull :=
              if sep == " on the bottom" && tailPart.isEmpty then "on the bottom of its owner's library"
              else (sep.trimAscii.copy ++ " " ++ tailPart).trimAscii.copy
            if let some (dest, mods, ctx2) := parseDestZoneWithMods? ctx destFull then
              return some (.moveZone poolObj dest .put mods, true, ctx2)
          if let some (cntR, fRaw0) := parseExprCountRange? preWay then
            let fRaw := ((dropSuffixCI? fRaw0 " cards").orElse fun _ => dropSuffixCI? fRaw0 " card") |>.getD fRaw0
            let pred : ObjectPred :=
              if fRaw.isEmpty then .anyObject
              else
                let rawP := (parseNounPhrase fRaw).map (·.filter.pred)
                  |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
                  |>.getD .anyObject
                match rawP with
                | .isKind .card => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
                | other => other
            let poolObj : ObjectExpr :=
              if pred == .anyObject then .stepObjects v
              else .filter (.stepObjects v) pred
            let destFull :=
              if sep == " on the bottom" && tailPart.isEmpty then "on the bottom of its owner's library"
              else (sep.trimAscii.copy ++ " " ++ tailPart).trimAscii.copy
            if let some (dest, mods, ctx2) := parseDestZoneWithMods? ctx destFull then
              let ch : MoveChoiceSpec := { chooser := .controller, count := cntR }
              return some (.moveZone poolObj dest .put { mods with choice? := some ch }, true, ctx2)
  -- Direct zone placement: `"put <obj> [from your graveyard/hand] <dest>"`
  let restPut := (rSl.dropSuffixLow? " from the command zone").getD rest
  let rpSl := LowerSlice.of restPut
  for sep in putZoneDestSeps do
    if let some (objPart0, tailPart) := rpSl.splitFirstLow? sep then
      let op0Low := lower objPart0
      let objPart :=
        if op0Low.contains "target " || op0Low.endsWith " and from your graveyard" then objPart0
        else
          ((dropSuffixCI? objPart0 " from your graveyard").orElse fun _ =>
            (dropSuffixCI? objPart0 " from a graveyard").orElse fun _ =>
            (dropSuffixCI? objPart0 " from your hand").orElse fun _ =>
            some objPart0) |>.getD objPart0
      let destFull :=
        if sep == " on the bottom" && tailPart.isEmpty then "on the bottom of its owner's library"
        else (sep.trimAscii.copy ++ " " ++ tailPart).trimAscii.copy
      if let some (obj, ctx1) := parseObjWithCtx ctx objPart then
        if let some (dest, mods0, ctx2) := parseDestZoneWithMods? ctx1 destFull then
          let ol := lower objPart
          let isLinkedObj : Bool :=
            match obj with
            | .linkedExile .this | .filter (.linkedExile .this) _
            | .craftedWith .this | .filter (.craftedWith .this) _ => true
            | _ => false
          let mods :=
            if isLinkedObj && mods0.choice?.isNone &&
                (ol.startsWith "a " || ol.startsWith "an " || ol.startsWith "one ") then
              { mods0 with choice? := some { chooser := .controller, count := .exact (.const 1) } }
            else mods0
          return some (.moveZone obj dest .put mods, true, ctx2)
  return none

/-- Zone-placement portion of `"move ..."` (invoked after counter movement fails). -/
def parseMoveZone? (ctx : DiscourseCtx) (_norm : String) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let some rest := sl.dropPrefixLow? "move " | return none
  let rSl := LowerSlice.of rest
  for sep in moveZoneDestSeps do
    if let some (objPart, tailPart) := rSl.splitFirstLow? sep then
      let destFull := (sep.trimAscii.copy ++ " " ++ tailPart).trimAscii.copy
      if let some (obj, ctx1) := parseObjWithCtx ctx objPart then
        if let some (dest, mods, ctx2) := parseDestZoneWithMods? ctx1 destFull then
          return some (.moveZone obj dest .put mods, true, ctx2)
  return none

@[noinline] private def parseExileChoiceLead? (ctx : DiscourseCtx) (objRawClean0 : String)
    (untilLeaves faceDown linkedSrc : Bool) (exCounters : Array (CounterKind × ValueExpr)) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let (objRawClean0b, groupConstraint?) : String × Option GroupTargetConstraint :=
    match splitLastUnquotedCI? objRawClean0 " with " with
    | some (pre, tail) =>
      match dropSuffixCI? tail " or more card types among them" with
      | some nStr =>
        match parseNatWord? nStr with
        | some n => (pre, some (.minCardTypes n))
        | none => (objRawClean0, none)
      | none => (objRawClean0, none)
    | none => (objRawClean0, none)
  let (objRawClean, exAtRand) :=
    if (lower objRawClean0b).endsWith " chosen at random" then (objRawClean0b, false)
    else
      match dropSuffixCI? objRawClean0b " at random" with
      | some pre => (pre, true)
      | none => (objRawClean0b, false)
  let ocSl := LowerSlice.of objRawClean
  -- `"exile up to <N> <pred> put into graveyards this way"` (`Stitcher Geralf`)
  if let some (preWay, _) := (ocSl.splitLastLow? " put into graveyards this way").orElse
      (fun _ => (ocSl.splitLastLow? " put into a graveyard this way").orElse
        (fun _ => ocSl.splitLastLow? " milled this way")) then
    if let some v := ctx.lastActionVar? then
      if let some (cntR, predRaw) := parseExprCountRange? preWay then
        let pred : ObjectPred :=
          let pLow := lower (cleanClause predRaw)
          if pLow == "card" || pLow == "cards" then .anyObject
          else match parseNounPhrase predRaw with
            | some np => match np.filter.pred with
              | .isKind .card => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
              | other => other
            | none => .anyObject
        let pool := if pred == .anyObject then ObjectExpr.stepObjects v else .filter (.stepObjects v) pred
        let ch : MoveChoiceSpec := { chooser := .controller, count := cntR, atRandom := exAtRand, groupConstraint? }
        return some (.moveZone pool .exile .exile { choice? := some ch, exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx)
  -- `"exile <who> chooses <choice> from <pool>"`
  if let some (wStr, afterCh) := ocSl.splitFirstLow? " chooses " then
    if let some (chS0, poolPart) := splitFirstUnquotedCI? afterCh " from " then
      let (chS, ext?) : String × Option (Bool × ObjectMetric) :=
        match dropSuffixCI? chS0 " with the greatest mana value" with
        | some a => (a, some (true, .stat .manaValue))
        | none =>
          match dropSuffixCI? chS0 " with the least power" with
          | some a => (a, some (false, .stat .power))
          | none => (chS0, none)
      match parsePlayerWithCtx ctx wStr, parseObjWithCtx ctx poolPart with
      | some (p, ctxP), some (poolObj0, ctx1) =>
        let _ := ctxP
        let poolObj := match poolObj0 with
          | .inZones zs (.isKind .card) => .inZones zs .anyObject
          | other => other
        let cntR := (parseExprCountRange? (chS ++ " card")).map Prod.fst |>.getD (.exact (.const 1))
        let ch : MoveChoiceSpec := { chooser := .player p, count := cntR, extremeMetric? := ext? }
        return some (.moveZone poolObj .exile .exile { choice? := some ch, exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
      | _, _ => pure ()
  -- `"exile <choice> [(reveal first)] from <pool>"`
  if let some (chPart00, poolPart) := ocSl.splitFirstLow? " from " then
    let (chAtRand, chPart0) :=
      match dropSuffixCI? chPart00 " at random" with
      | some x => (true, x)
      | none => (false, chPart00)
    let exAtRand := exAtRand || chAtRand
    let (rev, chPart) :=
      match dropSuffixCI? chPart0 " (reveal first)" with
      | some x => (true, x)
      | none => (false, chPart0)
    if lower poolPart == "it" then
      if let some who := ctx.lastPlayer? then
        let whatClean := ((dropPrefixCI? chPart "a ").orElse fun _ => dropPrefixCI? chPart "an ") |>.getD chPart
        let pred : ObjectPred :=
          if lower whatClean == "card" then .anyObject
          else (parseNounPhrase whatClean).map (·.filter.pred) |>.getD .anyObject
        let ch : MoveChoiceSpec := { chooser := .controller, count := .exact (.const 1), revealFirst := rev }
        return some (.moveZone (.inZones (.handOf who) pred) .exile .exile { choice? := some ch, exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx)
    let chLow := lower chPart
    if !chLow.contains "target" then
      if let some handWhoRaw := dropSuffixCI? poolPart " hand" then
        if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx handWhoRaw then
          if let some (cntR, whatRest) := parseExprCountRange? chPart then
            let wLow := lower whatRest
            let pred : ObjectPred :=
              if wLow.isEmpty || wLow == "card" || wLow == "cards" then .anyObject
              else (parseNounPhrase whatRest).map (·.filter.pred) |>.getD .anyObject
            let handZones : ZoneSetSpec := if who == .you then .yourHand else .handOf who
            let ch : MoveChoiceSpec := { chooser := .controller, count := cntR, atRandom := exAtRand, revealFirst := rev }
            return some (.moveZone (.inZones handZones pred) .exile .exile { choice? := some ch, exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
      if let some gyWhoRaw := dropSuffixCI? poolPart " graveyard" then
        let gwl := lower (cleanClause gyWhoRaw)
        if gwl == "each" || gwl == "each player's" || gwl == "each opponent's" then
          let pf : PlayerFilter := if gwl == "each opponent's" then .opponent else .any
          let (cntR, whatRest) :=
            match parseExprCountRange? chPart with
            | some pair => pair
            | none =>
              match (dropPrefixCI? chPart "an ").orElse (fun _ => dropPrefixCI? chPart "a ") with
              | some r => (.exact (.const 1), r)
              | none => (.exact (.const 1), chPart)
          let wLow := lower whatRest
          let pred : ObjectPred :=
            if wLow.isEmpty || wLow == "card" || wLow == "cards" then .anyObject
            else (parseNounPhrase whatRest).map (·.filter.pred) |>.getD .anyObject
          let (vP, ctx1) := ctx.allocLoopVar
          let ch : MoveChoiceSpec := { chooser := .controller, count := cntR, atRandom := exAtRand, revealFirst := rev }
          return some (.forEach (.eachPlayer pf) vP
            (.moveZone (.inZones (.graveyardOf (.stepPlayers vP)) pred) .exile .exile
              { choice? := some ch, exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }), true, ctx1)
        if gwl == "a" || gwl == "an opponent's" then
          if let some (cntR, whatRest) := parseExprCountRange? chPart then
            let wLow := lower whatRest
            let pred : ObjectPred :=
              if wLow.isEmpty || wLow == "card" || wLow == "cards" then .anyObject
              else (parseNounPhrase whatRest).map (·.filter.pred) |>.getD .anyObject
            let gyZones : ZoneSetSpec :=
              if gwl == "a" then { zones := #[.graveyard], owner := .any }
              else .opponentGraveyard
            let ch : MoveChoiceSpec := { chooser := .controller, count := cntR, atRandom := exAtRand, revealFirst := rev, groupConstraint? }
            return some (.moveZone (.inZones gyZones pred) .exile .exile { choice? := some ch, exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx)
        if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx gyWhoRaw then
          if let some (cntR, whatRest) := parseExprCountRange? chPart then
            let wLow := lower whatRest
            let pred : ObjectPred :=
              if wLow.isEmpty || wLow == "card" || wLow == "cards" then .anyObject
              else (parseNounPhrase whatRest).map (·.filter.pred) |>.getD .anyObject
            let gyZones : ZoneSetSpec := if who == .you then .yourGraveyard else .graveyardOf who
            let ch : MoveChoiceSpec := { chooser := .controller, count := cntR, atRandom := exAtRand, revealFirst := rev, groupConstraint? }
            return some (.moveZone (.inZones gyZones pred) .exile .exile { choice? := some ch, exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
    if !chLow.startsWith "target " && (rev || exAtRand || groupConstraint?.isSome || chLow == "a" || chLow == "an" || chLow.startsWith "up to " || (parseCountVal? chPart).isSome) then
      if let some (poolObj0, ctx1) := parseObjWithCtx ctx poolPart then
        let poolObj := match poolObj0 with
          | .inZones zs (.isKind .card) => .inZones zs .anyObject
          | other => other
        let cntR := (parseExprCountRange? (chPart ++ " card")).map Prod.fst |>.getD (.exact (.const 1))
        let ch : MoveChoiceSpec := { chooser := .controller, count := cntR, atRandom := exAtRand, revealFirst := rev, groupConstraint? }
        return some (.moveZone poolObj .exile .exile { choice? := some ch, exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  if let some anyRest0 := dropPrefixCI? objRawClean "any number of " then
    let anyRest := (dropPrefixCI? anyRest0 "from ").getD anyRest0
    if !(lower anyRest).startsWith "target " then
      if let some (obj, ctx1) := parseObjWithCtx ctx anyRest then
        let ch : MoveChoiceSpec := { chooser := .controller, count := .anyNumber, groupConstraint? }
        return some (.moveZone obj .exile .exile { choice? := some ch, exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  if let some (obj, ctx1) := parseObjWithCtx ctx objRawClean then
    return some (.moveZone obj .exile .exile { exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  return none

@[noinline] private def peelExileLeadMods (rest : String) :
    String × Bool × Bool × Bool × Bool × Array (CounterKind × ValueExpr) := Id.run do
  let (rest0, linkedSrc) :=
    match dropSuffixCI? rest " linked to this permanent" with
    | some b => (b, true)
    | none => (rest, false)
  let rSl := LowerSlice.of rest0
  let mut objRaw0 := rest0
  let mut untilLeaves := false
  let mut untilOppMonarch := false
  for sfx in exileUntilLeavesSuffixes do
    if let some b := rSl.dropSuffixLow? sfx then
      objRaw0 := b; untilLeaves := true; break
  if let some b := dropSuffixCI? objRaw0 " until an opponent becomes the monarch" then
    objRaw0 := b; untilOppMonarch := true
  let (objRaw1, linkedSrc) :=
    if linkedSrc then (objRaw0, true)
    else
      match dropSuffixCI? objRaw0 " linked to this permanent" with
      | some b => (b, true)
      | none => (objRaw0, false)
  let (objRaw1b, linkedSrc, faceDownPre) :=
    if let some b := dropSuffixCI? objRaw1 " face down as shields" then (b, true, true)
    else if let some b := dropSuffixCI? objRaw1 " as a resource" then (b, true, false)
    else (objRaw1, linkedSrc, false)
  let (objRaw2, faceDown) :=
    if faceDownPre then (objRaw1b, true)
    else
      match dropSuffixCI? objRaw1b " face down" with
      | some b => (b, true)
      | none => (objRaw1b, false)
  let (objRaw, exCounters) : String × Array (CounterKind × ValueExpr) :=
    match splitLastUnquotedCI? objRaw2 " with " with
    | some (b, afterW) =>
      let ctrClean := (dropSuffixCI? afterW " on it").orElse (fun _ => dropSuffixCI? afterW " on them") |>.getD afterW
      match parseCounterSpec? ctrClean with
      | some (k, v) => (b, #[(k, v)])
      | none => (objRaw2, #[])
    | none => (objRaw2, #[])
  return (objRaw, untilLeaves, untilOppMonarch, linkedSrc, faceDown, exCounters)

@[noinline] private def parseExileGraveyardOrTopLib? (ctx : DiscourseCtx) (oSl : LowerSlice)
    (untilLeaves untilOppMonarch faceDown linkedSrc : Bool) (exCounters : Array (CounterKind × ValueExpr)) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if oSl.low == "all graveyards" || oSl.low == "all cards from all graveyards" then
    return some (.moveZone (.inZones { zones := #[.graveyard], owner := .any } (.isKind .card)) .exile .exile
      { exileUntilSourceLeaves := untilLeaves, exileUntilOpponentBecomesMonarch := untilOppMonarch,
        enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx)
  if oSl.low == "all opponents' graveyards" || oSl.low == "all opponents graveyards" ||
      oSl.low == "all your opponents' graveyards" || oSl.low == "all cards from all opponents' graveyards" then
    return some (.moveZone (.inZones .opponentGraveyard (.isKind .card)) .exile .exile
      { exileUntilSourceLeaves := untilLeaves, exileUntilOpponentBecomesMonarch := untilOppMonarch,
        enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx)
  if oSl.low == "all creatures and graveyards" || oSl.low == "all creatures and all graveyards" then
    return some (.seq #[
      .moveZone (.inZones .battlefield (.hasType .creature)) .exile .exile {},
      .moveZone (.inZones { zones := #[.graveyard], owner := .any } (.isKind .card)) .exile .exile {}
    ], true, ctx)
  if oSl.low == "this card from your graveyard" || oSl.low == "this permanent from your graveyard" then
    return some (.moveZone .this .exile .exile { exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx)
  let objGyLow := (oSl.dropPrefixLow? "all cards from ").map lower |>.getD oSl.low
  if objGyLow == "target opponent's graveyard" then
    let (idx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
    return some (.moveZone (.inZones (.graveyardOf (.target idx)) .anyObject) .exile .exile { exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  if objGyLow == "target player's graveyard" then
    let (idx, ctx1) := ctx.pushTargetSlot { domain := .player .any }
    return some (.moveZone (.inZones (.graveyardOf (.target idx)) .anyObject) .exile .exile { exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  if objGyLow == "target opponent's library" then
    let (idx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
    return some (.moveZone (.inZones (.libraryOf (.target idx)) (.isKind .card)) .exile .exile { exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  if objGyLow == "target player's library" then
    let (idx, ctx1) := ctx.pushTargetSlot { domain := .player .any }
    return some (.moveZone (.inZones (.libraryOf (.target idx)) (.isKind .card)) .exile .exile { exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  if objGyLow == "any number of target players' graveyards" then
    let (idx, ctx1) := ctx.pushTargetSlot { domain := .player .any, count := .anyNumber }
    return some (.moveZone (.inZones (.graveyardOf (.target idx)) .anyObject) .exile .exile { exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  -- `"exile the top card(s) of <player>'s library"` / `"libraries"` (and implicit `"exile the top card"` after `"shuffle your library"`)
  if oSl.low == "the top card" then
    return some (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile { enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx)
  if let some topRest := oSl.dropPrefixLow? "the bottom " then
    if let some libStr := dropPrefixCI? topRest "card of " then
      let whoRaw := ((dropSuffixCI? libStr " libraries").orElse fun _ => dropSuffixCI? libStr " library") |>.getD libStr
      if lower whoRaw == "each opponent's" then
        let (vP, ctx1) := ctx.allocLoopVar
        return some (.forEach (.eachPlayer .opponent false) vP
          (.moveZone (.bottomOfLibrary (.stepPlayers vP) (.const 1)) .exile .exile
            { enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }), true, ctx1)
      if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
        return some (.moveZone (.bottomOfLibrary who (.const 1)) .exile .exile
          { enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  if let some topRest := oSl.dropPrefixLow? "the top " then
    if let some libStr := dropPrefixCI? topRest "card of " then
      let whoRaw := ((dropSuffixCI? libStr " libraries").orElse fun _ => dropSuffixCI? libStr " library") |>.getD libStr
      if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
        return some (.moveZone (.topOfLibrary who (.const 1)) .exile .exile { enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
    if let some (cntStr, libStr) := (splitFirstUnquotedCI? topRest " cards of ").orElse
        (fun _ => splitFirstUnquotedCI? topRest " card of ") then
      let cnt := if cntStr.isEmpty then .const 1 else (parseValueWithCtx ctx cntStr).getD (.const 1)
      let whoRaw := ((dropSuffixCI? libStr " libraries").orElse fun _ => dropSuffixCI? libStr " library") |>.getD libStr
      if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
        return some (.moveZone (.topOfLibrary who cnt) .exile .exile { enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  -- Dragon's Smile: `"exile <N> card(s) from the top of <player>'s library"`
  -- Archaic's Agony / Neriv: `"exile [a number of ]cards from the top of <player>'s library equal to <val>"`
  -- Rakdos, the Muscle: `"exile cards equal to <val> from the top of <player>'s library"`
  if let some restEq := oSl.dropPrefixLow? "cards equal to " then
    if let some (valStr, libStr) := splitFirstUnquotedCI? restEq " from the top of " then
      let whoRaw := ((dropSuffixCI? libStr " libraries").orElse fun _ => dropSuffixCI? libStr " library") |>.getD libStr
      if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
        if let some cnt := parseValueWithCtx ctx1 valStr then
          return some (.moveZone (.topOfLibrary who cnt) .exile .exile { enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  if let some restTop := (oSl.dropPrefixLow? "a number of cards from the top of ").orElse
      (fun _ => oSl.dropPrefixLow? "cards from the top of ") then
    if let some (whoRaw, valStr) := splitFirstUnquotedCI? restTop " library equal to " then
      if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
        if let some cnt := parseValueWithCtx ctx1 valStr then
          return some (.moveZone (.topOfLibrary who cnt) .exile .exile { enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  if let some (cntStr, libStr) := (oSl.splitFirstLow? " cards from the top of ").orElse
      (fun _ => oSl.splitFirstLow? " card from the top of ") then
    if let some cnt := parseValueWithCtx ctx cntStr then
      let whoRaw := (dropSuffixCI? libStr " library").getD libStr
      if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
        return some (.moveZone (.topOfLibrary who cnt) .exile .exile { enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  if let some (cntStr, libStr) := (oSl.splitFirstLow? " cards from the bottom of ").orElse
      (fun _ => oSl.splitFirstLow? " card from the bottom of ") then
    let cLow := lower (cleanClause cntStr)
    let cnt? : Option ValueExpr :=
      if cLow == "that many" || cLow == "that much" || cLow == "that amount" then some .eventAmount
      else parseValueWithCtx ctx cntStr
    if let some cnt := cnt? then
      let whoRaw := (dropSuffixCI? libStr " library").getD libStr
      if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
        return some (.moveZone (.bottomOfLibrary who cnt) .exile .exile { enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  if let some restBot := oSl.dropPrefixLow? "the bottom " then
    if let some (cntStr, libStr) := (splitFirstUnquotedCI? restBot " cards of ").orElse
        (fun _ => splitFirstUnquotedCI? restBot " card of ") then
      let cLow := lower (cleanClause cntStr)
      let cnt? : Option ValueExpr :=
        if cLow == "that many" || cLow == "that much" || cLow == "that amount" then some .eventAmount
        else parseValueWithCtx ctx cntStr
      if let some cnt := cnt? then
        let whoRaw := (dropSuffixCI? libStr " library").getD libStr
        if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
          return some (.moveZone (.bottomOfLibrary who cnt) .exile .exile { enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  -- `"exile each opponent's graveyard"` / `"exile <who>'s graveyard"` (`Soul-Guide Lantern`)
  if let some whoRaw := oSl.dropSuffixLow? " graveyard" then
    if !whoRaw.contains " from " && !whoRaw.contains " in " then
      if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
        let zs : ZoneSetSpec :=
          match who with
          | .matching rel .any => { zones := #[.graveyard], owner := .matching { relation := rel, pred := .any } }
          | _ => { zones := #[.graveyard], owner := .ofPlayer who }
        return some (.moveZone (.inZones zs (.isKind .card)) .exile .exile
          { exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown,
            linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  return none

@[noinline] private def parseExileSpecialForms? (ctx : DiscourseCtx) (oSl : LowerSlice)
    (untilLeaves faceDown linkedSrc : Bool) (exCounters : Array (CounterKind × ValueExpr)) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  -- `Godsend`: `"exile one of those creatures"` (attached-host combat trigger)
  if oSl.low == "one of those creatures" && ctx.attachedHostCtx then
    let combatPool : ObjectExpr :=
      .inZones .battlefield (.all #[.hasType .creature, .any #[.combatRole (.blockingObject .attachedHost), .combatRole (.blockedByObject .attachedHost)]])
    return some (.moveZone combatPool .exile .exile
      { choice? := some { chooser := .controller, count := .exact (.const 1) },
        exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown,
        linkToSource := true, enterCounters := exCounters }, true, ctx)
  -- `"exile all the cards from your hand"` / `"exile your hand"` (`Hex Magic`, `Herigast, Erupting Nullkite`)
  if oSl.low == "your hand" || oSl.low == "all the cards from your hand" ||
      oSl.low == "all cards from your hand" || oSl.low == "all the cards in your hand" ||
      oSl.low == "all cards in your hand" || oSl.low == "card in your hand" then
    return some (.moveZone (.inZones .yourHand .anyObject) .exile .exile { exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx)
  -- `"exile this spell and four cards named <Name> from your graveyard"` (`Sphinx's Approach`)
  if let some (selfPart, restEx) := oSl.splitFirstLow? " and " then
    if DiscourseCtx.isSelfPhrase selfPart && (lower restEx).contains " named " then
      let rNoGy := (dropSuffixCI? restEx " from your graveyard").getD restEx
      if let some (cntPredStr, nameStr) := splitFirstUnquotedCI? rNoGy " named " then
        let ws := splitWordsRaw cntPredStr
        let cnt := (ws[0]?.bind parseNatWord?).getD 1
        let pool := ObjectExpr.inZones .yourGraveyard (.all #[.isKind .card, .named (.literal nameStr)])
        let ch : MoveChoiceSpec := { chooser := .controller, count := .exact (.const (Int.ofNat cnt)) }
        return some (.seq #[
          .moveZone .this .exile .exile {},
          .moveZone pool .exile .exile { choice? := some ch }
        ], true, ctx)
  -- `"exile <lhs> and the top card(s) of <who> library"` (`Suspend Aggression`)
  if let some (lhsEx, topRest) := oSl.splitFirstLow? " and the top " then
    if let some (lhsObj, ctx1) := parseObjWithCtx ctx lhsEx then
      let topObj? : Option (ObjectExpr × DiscourseCtx) :=
        if let some libStr := dropPrefixCI? topRest "card of " then
          let whoRaw := ((dropSuffixCI? libStr " libraries").orElse fun _ => dropSuffixCI? libStr " library") |>.getD libStr
          (parsePossessivePlayerWithCtx ctx1 whoRaw).map fun (who, c2) => (.topOfLibrary who (.const 1), c2)
        else if let some (cntStr, libStr) := ((splitFirstUnquotedCI? topRest " cards of ").orElse
            (fun _ => splitFirstUnquotedCI? topRest " card of ")) then
          let cnt := if cntStr.isEmpty then .const 1 else (parseValueWithCtx ctx1 cntStr).getD (.const 1)
          let whoRaw := ((dropSuffixCI? libStr " libraries").orElse fun _ => dropSuffixCI? libStr " library") |>.getD libStr
          (parsePossessivePlayerWithCtx ctx1 whoRaw).map fun (who, c2) => (.topOfLibrary who cnt, c2)
        else none
      if let some (rhsObj, ctx2) := topObj? then
        return some (.moveZone (.union #[lhsObj, rhsObj]) .exile .exile
          { exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown,
            linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx2)
  -- `"exile all <p1>, all <p2>, and all <p3>"` (`Everything Comes to Dust`)
  if oSl.startsWithLow "all " && oSl.low.contains ", all " && oSl.low.contains ", and all " then
    if let some (headParts, lastPart) := oSl.splitLastLow? ", and " then
      let segs := ((headParts.splitOn ", ").map cleanClause |>.filter (!·.isEmpty)).toArray.push (cleanClause lastPart)
      if segs.size ≥ 2 && segs.all (fun seg => (lower seg).startsWith "all ") then
        let mut objs : Array ObjectExpr := #[]
        let mut curCtx := ctx
        let mut ok := true
        for seg in segs do
          match parseObjWithCtx curCtx seg with
          | some (o, cNext) => objs := objs.push o; curCtx := cNext
          | none => ok := false; break
        if ok && objs.size == segs.size then
          return some (.moveZone (.union objs) .exile .exile
            { exileUntilSourceLeaves := untilLeaves, enterFaceDown := faceDown,
              linkToSource := linkedSrc, enterCounters := exCounters }, true, curCtx)
  -- `"exile <lhs> or the chosen <creature/permanent>"` (e.g., `"a nonland card from their hand or the chosen creature"`)
  if let some (lhsEx, _) := oSl.splitFirstLow? " or the chosen " then
    let lhsNorm := lhsEx.replace " from " " in "
    if let some (lhsObj, ctx1) := parseObjWithCtx ctx lhsNorm then
      let chosenSlot := if ctx1.slots.size >= 2 then ObjectExpr.target 1 else .target 0
      let ch : MoveChoiceSpec := { chooser := .controller, count := .exact (.const 1) }
      return some (.moveZone (.union #[lhsObj, chosenSlot]) .exile .exile
        { choice? := some ch, exileUntilSourceLeaves := untilLeaves,
          enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
  return none

@[noinline] private def parseExileLead? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) :=
  match sl.dropPrefixLow? "exile " with
  | none => none
  | some rest =>
    let (objRaw, untilLeaves, untilOppMonarch, linkedSrc, faceDown, exCounters) := peelExileLeadMods rest
    let oSl := LowerSlice.of objRaw
    (if !untilLeaves then
       match oSl.splitLastLow? " until " with
       | some (lhsPart, untilTail) =>
         match dropSuffixCI? untilTail " leaves the battlefield" with
         | some untilObjStr =>
           match parseObjWithCtx ctx lhsPart with
           | some (lhsObj, ctx1) =>
             match parseObjWithCtx ctx1 untilObjStr with
             | some (untilObj, ctx2) =>
               some (Instruction.moveZone lhsObj .exile .exile
                 { exileUntilLeaves? := some untilObj, exileUntilOpponentBecomesMonarch := untilOppMonarch,
                   enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx2)
             | none => none
           | none => none
         | none => none
       | none => none
     else none).orElse fun _ =>
    (match oSl.splitLastLow? " haunting " with
     | some (lhsPart, hauntPart) =>
       match parseObjWithCtx ctx lhsPart with
       | some (lhsObj, ctx1) =>
         match parseObjWithCtx ctx1 hauntPart with
         | some (htObj, ctx2) =>
           some (Instruction.moveZone lhsObj .exile .exile
             { exileUntilSourceLeaves := untilLeaves, exileUntilOpponentBecomesMonarch := untilOppMonarch,
               enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters,
               hauntTarget? := some htObj }, true, ctx2)
         | none => none
       | none => none
     | none => none).orElse fun _ =>
    (parseExileGraveyardOrTopLib? ctx oSl untilLeaves untilOppMonarch faceDown linkedSrc exCounters).orElse fun _ =>
    (parseExileSpecialForms? ctx oSl untilLeaves faceDown linkedSrc exCounters).orElse fun _ =>
      -- `"exile that card / it from your/a/their graveyard"` (CR 400.7 / Necropotence ruling 13811)
      let fromGyStrip? : Option String :=
        if oSl.startsWithLow "that card from " || oSl.startsWithLow "it from " ||
            oSl.startsWithLow "those cards from " || oSl.startsWithLow "that permanent from " then
          (oSl.dropSuffixLow? " from your graveyard").orElse fun _ =>
          (oSl.dropSuffixLow? " from their graveyard").orElse fun _ =>
          (oSl.dropSuffixLow? " from a graveyard").orElse fun _ =>
          oSl.dropSuffixLow? " from its owner's graveyard"
        else none
      let (objRawClean, requireInGraveyard) :=
        match fromGyStrip? with
        | some s => (s, true)
        | none => (objRaw, false)
      let wrapGy : Option (Instruction × Bool × DiscourseCtx) → Option (Instruction × Bool × DiscourseCtx)
        | some (.moveZone obj dest verb mods, b, c) =>
          if requireInGraveyard then some (.moveZone (.filter obj (.inZone .graveyard)) dest verb mods, b, c)
          else some (.moveZone obj dest verb mods, b, c)
        | other => other
      wrapGy <|
        if untilOppMonarch then
          match parseObjWithCtx ctx objRawClean with
          | some (obj, ctx1) =>
            some (.moveZone obj .exile .exile { exileUntilSourceLeaves := untilLeaves, exileUntilOpponentBecomesMonarch := true, enterFaceDown := faceDown, linkToSource := linkedSrc, enterCounters := exCounters }, true, ctx1)
          | none => parseExileChoiceLead? ctx objRawClean untilLeaves faceDown linkedSrc exCounters
        else
          parseExileChoiceLead? ctx objRawClean untilLeaves faceDown linkedSrc exCounters

@[noinline] private partial def parseReturnLead? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some preEoc := sl.dropSuffixLow? " at end of combat" then
    if let some (inner, _, ctx1) := parseReturnLead? ctx (LowerSlice.of preEoc) then
      return some (.installEffect (.createDelayedTrigger {
        pattern := .stepBegins .endOfCombat (.player .any)
        duration := .untilEndOfTurn
        oneShot := true
        effect := { targets := .none, body := inner }
      }), false, ctx1)
  let some rest := sl.dropPrefixLow? "return " | return none
  let rSl := LowerSlice.of rest
  -- Leading destination (`"return to the battlefield <objs>"`, `Gerrard, Weatherlight Hero`)
  if let some objsRest := (rSl.dropPrefixLow? "to the battlefield ").orElse (fun _ => rSl.dropPrefixLow? "onto the battlefield ") then
    if let some (obj, ctx1) := parseObjWithCtx ctx objsRest then
      return some (.moveZone obj (.battlefield .owner) .put {}, true, ctx1)
  if let some objsRest := rSl.dropPrefixLow? "to your hand " then
    if let some (obj, ctx1) := parseObjWithCtx ctx objsRest then
      return some (.moveZone obj (.hand .controller) .returnToHand {}, true, ctx1)
  -- Compound `"return <obj1> to <dest1> and <obj2> to <dest2>"` (`Avatar Destiny`)
  if let some (lhsPart, rhsPart) := rSl.splitFirstLow? " and " then
    let lhsLow := lower lhsPart
    let rhsLow := lower rhsPart
    if (lhsLow.contains " to " || lhsLow.contains " onto ") &&
        (rhsLow.contains " to " || rhsLow.contains " onto ") then
      if let some (i1, b1, c1) := parseReturnLead? ctx (LowerSlice.of ("return " ++ lhsPart)) then
        if let some (i2, b2, c2) := parseReturnLead? c1 (LowerSlice.of ("return " ++ rhsPart)) then
          return some (flattenInstrSeq #[i1, i2], b1 || b2, c2)
  for sep in returnDestSeps do
    if let some (objPart0, tailPart0) := rSl.splitFirstLow? sep then
      let (tailPart, delayedEndStep) :=
        if lower tailPart0 == "at the beginning of the next end step" then ("", true)
        else match dropSuffixCI? tailPart0 " at the beginning of the next end step" with
          | some a => (a, true)
          | none => (tailPart0, false)
      let op0Low := lower objPart0
      let (objPart1, retAtRandom) :=
        match dropSuffixCI? objPart0 " at random" with
        | some a => (a, true)
        | none => (objPart0, false)
      let objPart :=
        if !op0Low.contains " and " &&
            (op0Low.startsWith "that card from " || op0Low.startsWith "it from " ||
             op0Low.startsWith "this card from " || op0Low.startsWith "this permanent from ") then
          ((dropSuffixCI? objPart1 " from your graveyard or from exile").orElse fun _ =>
           (dropSuffixCI? objPart1 " from your graveyard").orElse fun _ =>
           dropSuffixCI? objPart1 " from a graveyard") |>.getD objPart1
        else objPart1
      let destFull0 := (sep.trimAscii.copy ++ " " ++ tailPart).trimAscii.copy
      let destFull :=
        if sep.startsWith " under " then "to the battlefield " ++ destFull0
        else destFull0
      -- Multi-target return (`Rise from the Wreck`: `"return up to one target creature card, up to one target Mount card, ... from your graveyard to your hand"`)
      if (lower objPart).contains "target " && ((lower objPart).contains ", " || (lower objPart).contains " and ") then
        let (listStr, sharedFrom?) : String × Option String :=
          match splitLastUnquotedCI? objPart " from " with
          | some (lhs, rhs) =>
            if (lower lhs).contains "target " && !(lower lhs).contains " from " && !(lower rhs).contains "target " then
              (lhs, some rhs)
            else (objPart, none)
          | none => (objPart, none)
        let rawItems : Array String :=
          if listStr.contains ',' then splitTopLevelList listStr
          else (listStr.splitOn " and ").map (·.trimAscii.copy) |>.filter (!·.isEmpty) |>.toArray
        if rawItems.size >= 2 && rawItems.all (fun s => (lower s).contains "target ") then
          let mut curCtx := ctx
          let mut tgtObjs : Array ObjectExpr := #[]
          let mut allOk := true
          for item in rawItems do
            let itemFull :=
              match sharedFrom? with
              | some fz => if (lower item).contains " from " then item else s!"{item} from {fz}"
              | none => item
            match parseTargetSlot itemFull with
            | some slot =>
              let (idx, c1) := curCtx.pushTargetSlot slot
              curCtx := c1
              tgtObjs := tgtObjs.push (.target idx)
            | none => allOk := false; break
          if allOk && tgtObjs.size >= 2 then
            if let some (dest0, mods0, ctx2) := parseDestZoneWithMods? curCtx destFull then
              let (dest, verb) : DestZoneSpec × ZoneVerb :=
                match dest0 with
                | .hand _ => (dest0, .returnToHand)
                | _ => (dest0, .put)
              return some (.moveZone (.union tgtObjs) dest verb mods0, true, ctx2)
      let explicitChoice? : Option (ObjectExpr × MoveChoiceSpec × DiscourseCtx) :=
        match splitFirstUnquotedCI? objPart " chooses " with
        | some (whoStr, afterCh) =>
          match parsePlayerWithCtx ctx whoStr, splitFirstUnquotedCI? afterCh " from " with
          | some (chooserP, c1), some (chS0, poolS) =>
            match parseObjWithCtx c1 poolS with
            | some (poolObj, c2) =>
              let cntR : ExprCountRange :=
                if lower chS0 == "any number of" || lower chS0 == "any number" then .anyNumber
                else match parseCountVal? chS0 with
                | some v => .exact v
                | none => (parseExprCountRange? (chS0 ++ " card")).map Prod.fst |>.getD (.exact (.const 1))
              some (poolObj, { chooser := .player chooserP, count := cntR, atRandom := retAtRandom }, c2)
            | none => none
          | _, _ => none
        | none =>
        match splitFirstUnquotedCI? objPart " from " with
        | some (chS00, poolS) =>
          let (chS01, chChooser) : String × DestOwnerSpec :=
            match dropSuffixCI? chS00 " of an opponent's choice" with
            | some a => (a, .player .opponents)
            | none =>
              match dropSuffixCI? chS00 " of a player's choice" with
              | some a => (a, .player .eachPlayer)
              | none => (chS00, .controller)
          let (chS0, chAtRand) :=
            match dropSuffixCI? chS01 " at random" with
            | some a => (a, true)
            | none => (chS01, false)
          let (chS1, chGc?) : String × Option GroupTargetConstraint :=
            match dropSuffixCI? chS0 " with different names" with
            | some a => (a, some .distinctNames)
            | none =>
              match dropSuffixCI? chS0 " with different mana values" with
              | some a => (a, some .distinctManaValues)
              | none => (chS0, none)
          let chL0 := lower chS1
          let pureCountRange? : Option ExprCountRange :=
            if chL0 == "any number of" || chL0 == "any number" then some .anyNumber
            else match parseExprCountRange? (chS1 ++ " card") with
            | some (cntR, rem) => if lower (cleanClause rem) == "card" then some cntR else none
            | none => none
          if chL0 == "a" || chL0 == "an" || (parseCountVal? chS1).isSome || pureCountRange?.isSome then
            (parseObjWithCtx ctx poolS).map fun (poolObj, c1) =>
              let cntR := pureCountRange?.getD ((parseCountVal? chS1).map ExprCountRange.exact |>.getD (.exact (.const 1)))
              (poolObj, { chooser := chChooser, count := cntR, atRandom := retAtRandom || chAtRand, groupConstraint? := chGc? }, c1)
          else if !chL0.contains "target " && chL0.contains " and/or " then
            let pieces := chS1.splitOn " and/or " |>.map cleanClause |>.filter (!·.isEmpty)
            let parsedTypes : List CardType := pieces.filterMap fun pc =>
              let p1 := ((dropPrefixCI? pc "an ").orElse fun _ => dropPrefixCI? pc "a ") |>.getD pc
              let p2 := (dropSuffixCI? p1 " card").getD p1
              CardType.ofOracle? p2
            if parsedTypes.length == pieces.length && parsedTypes.length >= 2 then
              (parseZoneSetWithCtx ctx poolS).map fun (zs, c1) =>
                let cts := parsedTypes.toArray
                let pred := ObjectPred.orAny (cts.map ObjectPred.hasType)
                (.inZones zs pred, { chooser := chChooser, count := .upTo (.const (Int.ofNat cts.size)), onePerType := cts, groupConstraint? := chGc? }, c1)
            else none
          else if !chL0.contains "target " then
            let countAndPred? : Option (ExprCountRange × String) :=
              (parseExprCountRange? chS1).orElse fun _ =>
                ((dropPrefixCI? chS1 "an ").orElse fun _ => dropPrefixCI? chS1 "a ").map fun r => (.exact (.const 1), r)
            match countAndPred?, parseZoneSetWithCtx ctx poolS with
            | some (cntR, predPart), some (zs, c1) =>
              let pSl := LowerSlice.ofClean predPart
              let (basePredPart, hasChosenType) : String × Bool :=
                match (pSl.dropSuffixLow? " of that type").orElse (fun _ => pSl.dropSuffixLow? " of the chosen type") with
                | some pre => (pre, true)
                | none => (predPart, false)
              let basePred := (parseNounPhrase basePredPart).map (·.filter.pred) |>.getD .anyObject
              let pred :=
                if hasChosenType then
                  let sr : SubtypeRef := match ctx.lastActionVar? with | some v => .fromStep v | none => .chosenOnSource
                  ObjectPred.andAll #[basePred, .hasSubtype sr]
                else basePred
              some (.inZones zs pred, { chooser := chChooser, count := cntR, atRandom := retAtRandom || chAtRand, groupConstraint? := chGc? }, c1)
            | _, _ => none
          else none
        | none => none
      let parsedObj? : Option (ObjectExpr × Option MoveChoiceSpec × DiscourseCtx) :=
        match explicitChoice? with
        | some (o, ch, c1) => some (o, some ch, c1)
        | none =>
          let putGyThisWay? : Option (ObjectExpr × Option MoveChoiceSpec × DiscourseCtx) :=
            let gyWay? : Option (String × Bool) :=
              (dropSuffixCI? objPart " put into your graveyard this way").map (·, true)
              |>.orElse fun _ => (dropSuffixCI? objPart " put into a graveyard this way").map (·, false)
            match ctx.lastActionVar?, gyWay? with
            | some v, some (preWay, onlyOwnedByYou) =>
              match parseExprCountRange? preWay with
              | some (cntR, fRaw0) =>
                let fRaw := ((dropSuffixCI? fRaw0 " cards").orElse fun _ => dropSuffixCI? fRaw0 " card") |>.getD fRaw0
                let pred0 : ObjectPred :=
                  if fRaw.isEmpty then .anyObject
                  else
                    let rawP := (parseNounPhrase fRaw).map (·.filter.pred)
                      |>.orElse (fun _ => (parseNounPhrase (fRaw ++ " card")).map (·.filter.pred))
                      |>.getD .anyObject
                    match rawP with
                    | .isKind .card => .anyObject
                    | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
                    | other => other
                let pred : ObjectPred :=
                  if !onlyOwnedByYou then pred0
                  else if pred0 == .anyObject then .ownedBy .you
                  else ObjectPred.andAll (rankObjectPreds #[pred0, .ownedBy .you])
                let poolObj := if pred == .anyObject then .stepObjects v else .filter (.stepObjects v) pred
                some (poolObj, some { chooser := .controller, count := cntR, atRandom := retAtRandom }, ctx)
              | none => none
            | _, _ => none
          putGyThisWay?.orElse fun _ =>
          let upToNonTarget? : Option (ObjectExpr × Option MoveChoiceSpec × DiscourseCtx) :=
            let opL := lower objPart
            if opL == "one of them" || opL == "one of those creatures" || opL == "one of those cards" then
              let srcObj := ctx.lastSubject?.getD (if ctx.isTrigger then .triggerSubject else .this)
              some (srcObj, some { chooser := .controller, count := .exact (.const 1), atRandom := retAtRandom }, ctx)
            else if ctx.isTrigger && opL.startsWith "one of those " && !opL.contains "target " then
              some (.triggerSubject, some { chooser := .controller, count := .exact (.const 1), atRandom := retAtRandom }, ctx)
            else if !opL.contains "target " && opL.startsWith "up to " then
              match parseExprCountRange? objPart with
              | some (cntR, restObj) =>
                (parseObjWithCtx ctx restObj).map fun (o, c1) =>
                  (o, some { chooser := .controller, count := cntR, atRandom := retAtRandom }, c1)
              | none => none
            else none
          upToNonTarget?.orElse fun _ =>
          (parseObjWithCtx ctx objPart).map fun (o, c1) =>
            let opLow := lower objPart
            let isIndefPool := !opLow.contains "target " && (opLow.startsWith "a " || opLow.startsWith "an " || (opLow.startsWith "another " && opLow.contains "shares a ")) &&
              (match o with
               | .inZones _ _ => true
               | .filter (.linkedExile _) _ => !opLow.startsWith "a card exiled with "
               | .filter (.stepObjects _) _ => true
               | _ => false)
            let ch? : Option MoveChoiceSpec :=
              if isIndefPool || retAtRandom then
                some { chooser := .controller, count := .exact (.const 1), atRandom := retAtRandom }
              else none
            (o, ch?, c1)
      if let some (obj0, ch?, ctx1) := parsedObj? then
        let opLowAll := lower objPart
        let rebindTr : ExprTransform := {
          onObjectPred := fun
            | .otherThan .this => .otherThan .triggerSubject
            | .shares ch .this wa => .shares ch .triggerSubject wa
            | other => other
        }
        let obj :=
          if ctx.isTrigger && !ctx.isSelfTrigger && opLowAll.contains "shares a " &&
              (opLowAll.contains " with it" || opLowAll.contains " with that ") then
            rebindTr.mapObjectExpr obj0
          else obj0
        let destCtx :=
          if ctx1.slots.size > ctx.slots.size && ctx.lastSubject?.isSome && (lower destFull).contains "attached to " then
            { ctx1 with lastSubject? := ctx.lastSubject? }
          else ctx1
        if let some (dest0, mods0, ctx2) := parseDestZoneWithMods? destCtx destFull then
          let mods := match ch? with | some ch => { mods0 with choice? := some ch } | none => mods0
          let (dest, verb) : DestZoneSpec × ZoneVerb :=
            match dest0 with
            | .hand .controller =>
              if obj == .this then (.hand .owner, .returnToHand)
              else (.hand .controller, .returnToHand)
            | .hand _ => (dest0, .returnToHand)
            | _ => (dest0, .put)
          let moveI := Instruction.moveZone obj dest verb mods
          let ctxOut :=
            match dest with
            | .hand .owner =>
              if (lower destFull).contains "owner" then { ctx2 with lastPlayer? := some (.ownerOf obj) }
              else ctx2
            | _ => ctx2
          if delayedEndStep then
            let dt : DelayedTriggerSpec := {
              pattern := .stepEachEndStep
              duration := .untilEndOfTurn
              oneShot := true
              effect := { targets := .none, body := moveI }
            }
            return some (.installEffect (.createDelayedTrigger dt), false, ctxOut)
          return some (moveI, true, ctxOut)
  return none

@[noinline] private def parseSacrificeLead? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let some rest0 := sl.dropPrefixLow? "sacrifice " | return none
  let (rest, delEndStep?) : String × Option TriggerPattern :=
    match dropSuffixCI? rest0 " at the beginning of your next end step" with
    | some a => (a, some (.stepBegins .end (.player .you)))
    | none =>
      match dropSuffixCI? rest0 " at the beginning of the next end step" with
      | some a => (a, some (.stepBegins .end (.player .any)))
      | none => (rest0, none)
  let wrapSac (sacI : Instruction) (cOut : DiscourseCtx) : Instruction × Bool × DiscourseCtx :=
    match delEndStep? with
    | some pat =>
      let dt : DelayedTriggerSpec := {
        pattern := pat
        duration := if pat == .stepYourEndStep then .indefinite else .untilEndOfTurn
        oneShot := true
        effect := { targets := .none, body := sacI }
      }
      (.installEffect (.createDelayedTrigger dt), false, cOut)
    | none => (sacI, true, cOut)
  if let some anyRest := dropPrefixCI? rest "any number of " then
    if let some np := parseNounPhrase anyRest then
      let pool := ObjectExpr.inZones np.filter.zones np.filter.pred
      let ch : MoveChoiceSpec := { chooser := .player .you, count := .anyNumber, filter? := some np.filter.pred }
      return some (wrapSac (.moveZone pool .graveyard .sacrifice { choice? := some ch }) ctx)
  -- `"sacrifice a <noun> with the least/greatest toughness/power among ..."` (`The Dining Car`)
  for (sfx, isMax, metric) in #[
      (" with the least toughness", false, ObjectMetric.stat .toughness),
      (" with the greatest toughness", true, ObjectMetric.stat .toughness),
      (" with the least power", false, ObjectMetric.stat .power),
      (" with the greatest power", true, ObjectMetric.stat .power),
      (" with the greatest mana value", true, ObjectMetric.stat .manaValue),
      (" with the least mana value", false, ObjectMetric.stat .manaValue)
    ] do
    let basePart? : Option String :=
      (splitFirstUnquotedCI? rest (sfx ++ " among ")).map Prod.fst
      |>.orElse fun _ => dropSuffixCI? rest sfx
    if let some basePart := basePart? then
      let bClean := ((dropPrefixCI? basePart "a ").orElse fun _ => dropPrefixCI? basePart "an ") |>.getD basePart
      if let some np := parseNounPhrase bClean then
        let pool := ObjectExpr.inZones .battlefield (.all #[np.filter.pred, .controlledBy .you])
        let ch : MoveChoiceSpec := { chooser := .player .you, count := .exact (.const 1), filter? := some np.filter.pred, extremeMetric? := some (isMax, metric) }
        return some (wrapSac (.moveZone pool .graveyard .sacrifice { choice? := some ch }) ctx)
  let restLow := lower rest
  let isDefiniteOrTargeted :=
    restLow.contains "target " || restLow.startsWith "all " || restLow.startsWith "each " ||
    restLow.startsWith "this " || restLow.startsWith "that " || restLow.startsWith "those " ||
    restLow == "it" || restLow == "them" || restLow.startsWith "the "
  if !isDefiniteOrTargeted then
    let (restHead, otherThanPreds) : String × Array ObjectPred := Id.run do
      if let some (head0, exclTail) := splitFirstUnquotedCI? rest " other than " then
        let exclParts := (exclTail.splitOn " or ").map cleanClause |>.filter (!·.isEmpty)
        let mut refs : Array ObjectPred := #[]
        let mut okExcl := !exclParts.isEmpty
        for ep in exclParts do
          let eLow := lower ep
          if isSelfObjectPhrase ep || eLow == "this equipment" || eLow == "this fortification" || eLow == "this aura" || eLow == "this artifact" || eLow == "this permanent" then
            refs := refs.push (.otherThan .this)
          else if eLow == "enchanted creature" || eLow == "equipped creature" || eLow == "fortified land" ||
              ((eLow == "that creature" || eLow == "that permanent") && ctx.attachedHostCtx) then
            refs := refs.push (.otherThan .attachedHost)
          else if let some (o, _) := parseObjWithCtx ctx ep then
            match o with
            | .this => refs := refs.push (.otherThan .this)
            | .attachedHost => refs := refs.push (.otherThan .attachedHost)
            | .target i => refs := refs.push (.otherThan (.target i))
            | _ => okExcl := false
          else okExcl := false
        if okExcl then return (head0, refs)
      return (rest, #[])
    if let some (cntR, predRaw) := parseExprCountRange? restHead then
      if let some np := parseNounPhrase predRaw then
        let stripCtrl : ObjectPred → ObjectPred
          | .controlledBy _ => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter fun | .controlledBy _ => false | _ => true)
          | other => other
        let basePred0 := stripCtrl np.filter.pred
        let basePred :=
          if otherThanPreds.isEmpty then basePred0
          else
            let flat0 := match basePred0 with | .all ps => ps | p => #[p]
            ObjectPred.andAll (rankObjectPreds (flat0 ++ otherThanPreds))
        let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy .you])
        let ch : MoveChoiceSpec := { chooser := .player .you, count := cntR, filter? := some basePred }
        return some (wrapSac (.moveZone pool .graveyard .sacrifice { choice? := some ch }) ctx)
  if let some (obj, ctx1) := parseObjWithCtx ctx rest then
    let ctx2 :=
      match obj with
      | .this | .target _ => { ctx1 with lastSubject? := some obj }
      | _ => ctx1
    return some (wrapSac (.moveZone obj .graveyard .sacrifice {}) ctx2)
  let restClean := (dropPrefixCI? rest "a ").orElse (fun _ => dropPrefixCI? rest "an ") |>.getD rest
  if let some np := parseNounPhrase restClean then
    let pool := ObjectExpr.inZones .battlefield (.all #[np.filter.pred, .controlledBy .you])
    let ch : MoveChoiceSpec := { chooser := .player .you, count := .exact (.const 1), filter? := some np.filter.pred }
    return some (wrapSac (.moveZone pool .graveyard .sacrifice { choice? := some ch }) ctx)
  return none

@[noinline] private def parseDiscardLead? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let some rest := sl.dropPrefixLow? "discard " | return none
  let rl := lower rest
  if rl == "your hand" || rl == "their hand" || rl == "all the cards in your hand" ||
      rl == "all cards in your hand" || rl == "all the cards in their hand" ||
      rl == "all cards in their hand" then
    let who := if rl.contains "their" then ctx.lastPlayer?.getD .you else .you
    return some (.moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard {}, true, ctx)
  let (rest1, unlessPred?) :=
    match splitFirstUnquotedCI? rest " unless you discard " with
    | some (a, b) =>
      let bClean := ((dropPrefixCI? b "a ").orElse fun _ => dropPrefixCI? b "an ") |>.getD b
      let bClean := (dropSuffixCI? bClean " card").getD bClean
      (a, (parseNounPhrase (bClean ++ " card")).map (·.filter.pred))
    | none => (rest, none)
  let (rest2, atRand) :=
    match dropSuffixCI? rest1 " at random" with
    | some a => (a, true)
    | none => (rest1, false)
  if lower rest2 == "any number of cards" || lower rest2 == "any number of card" then
    let ch : MoveChoiceSpec := {
      chooser := .player .you
      count := .anyNumber
      atRandom := atRand
      unlessMatching? := unlessPred?
    }
    return some (.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard { choice? := some ch }, true, ctx)
  if let some anyPredRest := dropPrefixCI? rest2 "any number of " then
    if let some np := parseNounPhrase anyPredRest then
      let ch : MoveChoiceSpec := {
        chooser := .player .you
        count := .anyNumber
        filter? := some np.filter.pred
        atRandom := atRand
        unlessMatching? := unlessPred?
      }
      return some (.moveZone (.inZones (.handOf .you) np.filter.pred) .graveyard .discard { choice? := some ch }, true, ctx)
  if let some eqStr := dropPrefixCI? rest2 "cards equal to " then
    let v? : Option ValueExpr :=
      if lower eqStr == "its power" && ctx.lastSubject?.isNone && !ctx.isTrigger then
        some (.objectStat .power .costPaidObjects)
      else if lower eqStr == "its toughness" && ctx.lastSubject?.isNone && !ctx.isTrigger then
        some (.objectStat .toughness .costPaidObjects)
      else parseValueWithCtx ctx eqStr
    if let some v := v? then
      let ch : MoveChoiceSpec := {
        chooser := .player .you
        count := .exact v
        atRandom := atRand
        unlessMatching? := unlessPred?
      }
      return some (.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard { choice? := some ch }, true, ctx)
  if let some nStr := (dropSuffixCI? rest2 " cards").orElse (fun _ => dropSuffixCI? rest2 " card") then
    let (isUpTo, valStr) :=
      match dropPrefixCI? nStr "up to " with
      | some u => (true, u)
      | none => (false, nStr)
    if let some v := parseValueWithCtx ctx valStr then
      let ch : MoveChoiceSpec := {
        chooser := .player .you
        count := if isUpTo then .upTo v else .exact v
        atRandom := atRand
        unlessMatching? := unlessPred?
      }
      return some (.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard { choice? := some ch }, true, ctx)
  if let some (obj, ctx1) := parseObjWithCtx ctx rest then
    return some (.moveZone obj .graveyard .discard {}, true, ctx1)
  return none

@[noinline] private def parseSimpleZoneMoveLead? (ctx : DiscourseCtx) (sl : LowerSlice)
    (lead : String) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  match lead with
  | "manifest" =>
    if sl.low == "manifest the top card of your library" then
      return some (.moveZone (.topOfLibrary .you (.const 1)) (.battlefield .controller) .put { enterAsManifest := true }, true, ctx)
    if let some rest := sl.dropPrefixLow? "manifest " then
      if lower rest == "a card from your hand" then
        return some (.moveZone (.inZones (.handOf .you) .anyObject) (.battlefield .controller) .put
          { enterAsManifest := true, choice? := some { chooser := .controller, count := .exact (.const 1) } }, true, ctx)
      if let some restEq := (dropPrefixCI? rest "a number of cards from the top of your library equal to ").orElse
          (fun _ => dropPrefixCI? rest "cards from the top of your library equal to ") then
        if let some cnt := parseValueWithCtx ctx restEq then
          return some (.moveZone (.topOfLibrary .you cnt) (.battlefield .controller) .put { enterAsManifest := true }, true, ctx)
      if let some (cntStr, libStr) := (splitFirstUnquotedCI? rest " cards from the top of ").orElse
          (fun _ => splitFirstUnquotedCI? rest " card from the top of ") then
        if let some cnt := parseValueWithCtx ctx cntStr then
          let whoRaw := (dropSuffixCI? libStr " library").getD libStr
          if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
            return some (.moveZone (.topOfLibrary who cnt) (.battlefield .controller) .put { enterAsManifest := true }, true, ctx1)
      if let some topRest := dropPrefixCI? rest "the top " then
        if let some (cntStr, libStr) := (splitFirstUnquotedCI? topRest " cards of ").orElse
            (fun _ => splitFirstUnquotedCI? topRest " card of ") then
          if let some cnt := parseValueWithCtx ctx cntStr then
            let whoRaw := (dropSuffixCI? libStr " library").getD libStr
            if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
              return some (.moveZone (.topOfLibrary who cnt) (.battlefield .controller) .put { enterAsManifest := true }, true, ctx1)
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.moveZone obj (.battlefield .controller) .put { enterAsManifest := true }, true, ctx1)
    return none
  | "cloak" =>
    if sl.low == "cloak the top card of your library" then
      return some (.moveZone (.topOfLibrary .you (.const 1)) (.battlefield .controller) .put { enterAsCloak := true }, true, ctx)
    if let some rest := sl.dropPrefixLow? "cloak " then
      if lower rest == "a card from your hand" then
        return some (.moveZone (.inZones (.handOf .you) .anyObject) (.battlefield .controller) .put
          { enterAsCloak := true, choice? := some { chooser := .controller, count := .exact (.const 1) } }, true, ctx)
      if let some topRest := dropPrefixCI? rest "the top card of " then
        if let some whoRaw := dropSuffixCI? topRest " library" then
          if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
            return some (.moveZone (.topOfLibrary who (.const 1)) (.battlefield .controller) .put { enterAsCloak := true }, true, { ctx1 with lastPlayer? := some who })
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (.moveZone obj (.battlefield .controller) .put { enterAsCloak := true }, true, ctx1)
    return none
  | "destroy" =>
    if let some rest := sl.dropPrefixLow? "destroy " then
      -- Multi-target destroy (`Convert to Slime`: `"Destroy up to one target artifact, up to one target creature, and up to one target enchantment"`)
      if (lower rest).contains "target " && (rest.contains ',' || (lower rest).contains " and ") then
        let rawItems : Array String :=
          if rest.contains ',' then splitTopLevelList rest
          else (rest.splitOn " and ").map (·.trimAscii.copy) |>.filter (!·.isEmpty) |>.toArray
        if rawItems.size >= 2 && rawItems.all (fun s => (lower s).contains "target ") then
          let mut curCtx := ctx
          let mut tgtObjs : Array ObjectExpr := #[]
          let mut allOk := true
          for item in rawItems do
            match parseTargetSlot item with
            | some slot =>
              let (slotIdx, c1) := curCtx.pushTargetSlot slot
              curCtx := c1
              tgtObjs := tgtObjs.push (.target slotIdx)
            | none => allOk := false; break
          if allOk && tgtObjs.size >= 2 then
            return some (Instruction.destroy (.union tgtObjs), true, curCtx)
      if let some (chPart0, poolPart) := splitFirstUnquotedCI? rest " among " then
        let chLow := lower chPart0
        if !chLow.contains "target " && !chLow.contains "number of " && !chLow.contains " with " then
          let (inv, chPart) :=
            match dropSuffixCI? chPart0 " (move the rest)" with
            | some x => (true, x)
            | none => (false, chPart0)
          if let some (poolObj, ctx1) := parseObjWithCtx ctx poolPart then
            let cntR := (parseExprCountRange? (chPart ++ " card")).map Prod.fst |>.getD (.upTo (.const 2))
            let ch : MoveChoiceSpec := { chooser := .controller, count := cntR, invertSelection := inv }
            return some (.moveZone poolObj .graveyard .destroy { choice? := some ch }, true, ctx1)
      if let some preMv := dropSuffixCI? rest " with different mana values" then
        if let some anyRest := dropPrefixCI? preMv "any number of " then
          if let some (poolObj, ctx1) := parseObjWithCtx ctx anyRest then
            let ch : MoveChoiceSpec := { chooser := .controller, count := .anyNumber, groupConstraint? := some .distinctManaValues }
            return some (.moveZone poolObj .graveyard .destroy { choice? := some ch }, true, ctx1)
      if !(lower rest).contains "target " && (lower rest).startsWith "up to " then
        if let some (cntR, restObj0) := parseExprCountRange? rest then
          let restObj := (dropPrefixCI? restObj0 "from ").getD restObj0
          if let some (poolObj, ctx1) := parseObjWithCtx ctx restObj then
            let ch : MoveChoiceSpec := { chooser := .controller, count := cntR }
            return some (.moveZone poolObj .graveyard .destroy { choice? := some ch }, true, ctx1)
      if let some (obj, ctx1) := parseObjWithCtx ctx rest then
        return some (Instruction.destroy obj, true, ctx1)
    return none
  | "mill" =>
    if let some rest := sl.dropPrefixLow? "mill " then
      if let some eqStr := dropPrefixCI? rest "cards equal to " then
        if let some v := parseValueWithCtx ctx eqStr then
          return some (Instruction.mill v .you, true, ctx)
      if let some nStr := (dropSuffixCI? rest " cards").orElse (fun _ => dropSuffixCI? rest " card") then
        if let some v := parseValueWithCtx ctx nStr then
          return some (Instruction.mill v .you, true, ctx)
    return none
  | "shuffle" =>
    if let some rest := sl.dropPrefixLow? "shuffle " then
      if let some (objStr, intoTail) := splitFirstUnquotedCI? rest " into " then
        let itLow := lower (cleanClause intoTail)
        if itLow == "your library from your graveyard" ||
            itLow == "its owner's library from its owner's graveyard" then
          if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
            return some (.moveZone (.filter obj (.inZone .graveyard)) (.library .owner .shuffledIn false) .shuffleIntoLibrary {}, true, ctx1)
        if itLow == "your library" || itLow == "their library" || itLow == "their libraries" ||
            itLow == "its owner's library" || itLow == "their owners' libraries" then
          if let some (zs, ctxZ) := parseZoneSetWithCtx ctx objStr then
            if zs.zones == #[.graveyard] || zs.zones == #[.hand] || zs.zones == #[.hand, .graveyard] || zs.zones == #[.graveyard, .hand] then
              let zsNorm := if zs.zones == #[.graveyard, .hand] then { zs with zones := #[.hand, .graveyard] } else zs
              return some (.moveZone (.inZones zsNorm .anyObject) (.library .owner .shuffledIn false) .shuffleIntoLibrary {}, true, ctxZ)
          if let some (obj0, ctx1) := parseObjWithCtx ctx objStr then
            let obj := match obj0 with
              | .inZones zs (.isKind .card) => .inZones zs .anyObject
              | other => other
            return some (.moveZone obj (.library .owner .shuffledIn false) .shuffleIntoLibrary {}, true, ctx1)
    return none
  | _ => return none

/-- Lead-verb dispatcher for zone-movement verbs (`manifest`, `destroy`, `exile`,
`return`, `sacrifice`, `discard`, `mill`, `shuffle`). -/
def parseZoneMoveLead? (ctx : DiscourseCtx) (_norm : String) (sl : LowerSlice) (lead : String) :
    Option (Instruction × Bool × DiscourseCtx) :=
  match lead with
  | "exile" => parseExileLead? ctx sl
  | "return" => parseReturnLead? ctx sl
  | "sacrifice" => parseSacrificeLead? ctx sl
  | "discard" => parseDiscardLead? ctx sl
  | "manifest" | "cloak" | "destroy" | "mill" | "shuffle" => parseSimpleZoneMoveLead? ctx sl lead
  | _ => none

private def extractLibDest (restOwn : String) : Option String :=
  (splitFirstUnquotedCI? restOwn " into ").map (fun (_, r) => "into " ++ r)
    |>.orElse fun _ => (splitFirstUnquotedCI? restOwn " second from the top").map (fun (_, r) => ("second from the top " ++ r).trimAscii.copy)
    |>.orElse fun _ => (splitFirstUnquotedCI? restOwn " third from the top").map (fun (_, r) => ("third from the top " ++ r).trimAscii.copy)
    |>.orElse fun _ => (splitFirstUnquotedCI? restOwn " fourth from the top").map (fun (_, r) => ("fourth from the top " ++ r).trimAscii.copy)
    |>.orElse fun _ => (splitFirstUnquotedCI? restOwn " fifth from the top").map (fun (_, r) => ("fifth from the top " ++ r).trimAscii.copy)
    |>.orElse fun _ => (splitFirstUnquotedCI? restOwn " on ").map (fun (_, r) => "on " ++ r)

@[noinline] private def parseOwnerZoneMove? (ctx : DiscourseCtx) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some afterTheOwns := sl.dropPrefixLow? "the owners of " then
    if let some (objRaw, shufTail) := splitFirstUnquotedCI? afterTheOwns " shuffle " then
      if (lower shufTail).contains " into their librar" then
        if let some (obj, ctx1) := parseObjWithCtx ctx objRaw then
          return some (.moveZone obj (.library .owner .shuffledIn false) .shuffleIntoLibrary {}, true, ctx1)
  if let some afterTheOwn := sl.dropPrefixLow? "the owner of " then
    if let some (objRaw, shufTail) := splitFirstUnquotedCI? afterTheOwn " shuffles " then
      if (lower shufTail).contains " into their librar" then
        if let some (obj, ctx1) := parseObjWithCtx ctx objRaw then
          return some (.moveZone obj (.library .owner .shuffledIn false) .shuffleIntoLibrary {}, true,
            { ctx1 with lastSubject? := some obj, lastPlayer? := some (.ownerOf obj) })
    if let some (objRaw, drawTail) := splitFirstUnquotedCI? afterTheOwn " draws " then
      if let some nStr := (dropSuffixCI? drawTail " cards").orElse (fun _ => dropSuffixCI? drawTail " card") then
        if let some (obj, ctx1) := parseObjWithCtx ctx objRaw then
          if let some v := parseValueWithCtx ctx1 nStr then
            return some (.player (.drawCards (.ownerOf obj) v), true, { ctx1 with lastSubject? := some obj, lastPlayer? := some (.ownerOf obj) })
    if let some (objRaw, restOwn) := splitFirstUnquotedCI? afterTheOwn " puts " then
      if let some libDest := extractLibDest restOwn then
        if let some (obj, ctx1) := parseObjWithCtx ctx objRaw then
          if let some (dest, mods, ctx2) := parseDestZoneWithMods? ctx1 libDest then
            return some (.moveZone obj dest .put mods, true, ctx2)
  if let some (objRaw, drawTail) := sl.splitFirstLow? "'s owner draws " then
    if let some nStr := (dropSuffixCI? drawTail " cards").orElse (fun _ => dropSuffixCI? drawTail " card") then
      if let some (obj, ctx1) := parseObjWithCtx ctx objRaw then
        if let some v := parseValueWithCtx ctx1 nStr then
          return some (.player (.drawCards (.ownerOf obj) v), true, { ctx1 with lastSubject? := some obj, lastPlayer? := some (.ownerOf obj) })
  if let some (objRaw, restOwn) := sl.splitFirstLow? "'s owner puts " then
    if let some libDest := extractLibDest restOwn then
      if let some (obj, ctx1) := parseObjWithCtx ctx objRaw then
        if let some (dest, mods, ctx2) := parseDestZoneWithMods? ctx1 libDest then
          return some (.moveZone obj dest .put mods, true, ctx2)
  if let some (objRaw, shufTail) := sl.splitFirstLow? "'s owner shuffles " then
    if (lower shufTail).contains " into their library" then
      if let some (obj, ctx1) := parseObjWithCtx ctx objRaw then
        return some (.moveZone obj (.library .owner .top false) .put { shuffleAfter := true }, true, ctx1)
  if let some shufTail := sl.dropPrefixLow? "its owner shuffles " then
    if (lower shufTail).contains " into their library" then
      let obj :=
        match ctx.lastSubject?, ctx.lastTargetSlot? with
        | some s, _ => s
        | none, some i => .target i
        | none, none => .this
      return some (.moveZone obj (.library .owner .shuffledIn false) .shuffleIntoLibrary {}, true, ctx)
  return none

@[noinline] private def parsePlayerZoneMove? (hooks : AtomicInstrHooks) (ctx : DiscourseCtx)
    (sl : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  -- `"you manifest the top card of <who>'s library"` (`Orochi Soul-Reaver`, `Thieving Amalgam`)
  if let some manTail := sl.dropPrefixLow? "you manifest the top card of " then
    if let some libWho := (dropSuffixCI? manTail "'s library").orElse (fun _ => dropSuffixCI? manTail "’s library") then
      if let some (who, ctx1) := parsePlayerWithCtx ctx libWho then
        return some (.moveZone (.topOfLibrary who (.const 1)) (.battlefield .controller) .put { enterAsManifest := true }, true, { ctx1 with lastPlayer? := some who })
  -- `"<who> manifests the top card of their library"` (`Reality Shift`)
  if let some (whoStr, manTail) := sl.splitFirstLow? " manifests " then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      let ml := lower manTail
      if ml == "the top card of their library" || ml == "the top card of his or her library" then
        return some (.moveZone (.topOfLibrary who (.const 1)) (.battlefield (.player who)) .put { enterAsManifest := true }, true, { ctx1 with lastPlayer? := some who })
  -- `"<who> shuffles their hand and graveyard into their library"` / `"<who> shuffles <obj> into their library"`
  if let some (whoStr, shufTail) := sl.splitFirstLow? " shuffles " then
    if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
      let stl := lower shufTail
      if stl == "their hand into their library" || stl == "his or her hand into his or her library" then
        match who with
        | .matching rel pred =>
          let (v, ctx2) := ctx1.allocLoopVar
          let pool := ObjectExpr.inZones (.handOf (.stepPlayers v)) .anyObject
          return some (.forEach (.eachPlayer { relation := rel, pred }) v (.moveZone pool (.library .owner .shuffledIn false) .shuffleIntoLibrary {}), true, { ctx2 with lastPlayer? := some who })
        | _ =>
          let pool := ObjectExpr.inZones (.handOf who) .anyObject
          return some (.moveZone pool (.library .owner .shuffledIn false) .shuffleIntoLibrary {}, true, { ctx1 with lastPlayer? := some who })
      if stl == "their graveyard into their library" || stl == "his or her graveyard into his or her library" then
        match who with
        | .matching rel pred =>
          let (v, ctx2) := ctx1.allocLoopVar
          let pool := ObjectExpr.inZones (.graveyardOf (.stepPlayers v)) .anyObject
          return some (.forEach (.eachPlayer { relation := rel, pred }) v (.moveZone pool (.library .owner .shuffledIn false) .shuffleIntoLibrary {}), true, { ctx2 with lastPlayer? := some who })
        | _ =>
          let pool := ObjectExpr.inZones (.graveyardOf who) .anyObject
          return some (.moveZone pool (.library .owner .shuffledIn false) .shuffleIntoLibrary {}, true, { ctx1 with lastPlayer? := some who })
      if stl == "their hand and graveyard into their library" || stl == "their graveyard and hand into their library" then
        match who with
        | .matching rel pred =>
          let (v, ctx2) := ctx1.allocLoopVar
          let pool := ObjectExpr.inZones { zones := #[.hand, .graveyard], owner := .ofPlayer (.stepPlayers v) } .anyObject
          return some (.forEach (.eachPlayer { relation := rel, pred }) v (.moveZone pool (.library .owner .shuffledIn false) .shuffleIntoLibrary {}), true, { ctx2 with lastPlayer? := some who })
        | _ =>
          let pool := ObjectExpr.inZones { zones := #[.hand, .graveyard], owner := .ofPlayer who } .anyObject
          return some (.moveZone pool (.library .owner .shuffledIn false) .shuffleIntoLibrary {}, true, { ctx1 with lastPlayer? := some who })
      if let some (objStr, _) := splitFirstUnquotedCI? shufTail " into " then
        let oLow := lower (cleanClause objStr)
        if oLow == "another creature they own" || oLow == "a creature they own" then
          let pool : ObjectExpr := .inZones .battlefield (.all #[.hasType .creature, .ownedBy (.ofExpr who)])
          let ch : MoveChoiceSpec := { chooser := .player who, count := .exact (.const 1) }
          return some (.moveZone pool (.library .owner .shuffledIn false) .shuffleIntoLibrary { choice? := some ch }, true, ctx1)
        if let some (obj, ctx2) := parseObjWithCtx { ctx1 with lastPlayer? := some who } objStr then
          return some (.moveZone obj (.library .owner .shuffledIn false) .shuffleIntoLibrary {}, true, ctx2)
  if let some (whoStr, putTail) := (sl.splitFirstLow? " puts ").orElse (fun _ => sl.splitFirstLow? " put ") then
    if lower whoStr != "you" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        match who with
        | .matching rel pred =>
          let (v, ctx2) := ctx1.allocLoopVar
          if let some (instr0, b, ctx3) := hooks.parseAtomic { ctx2 with lastPlayer? := some (.stepPlayers v) } ("put " ++ putTail) then
            let putLow := lower putTail
            let instr :=
              match instr0 with
              | .moveZone pool dest verb mods =>
                let dest' :=
                  if dest == .battlefield .controller && !putLow.contains "under your control" then
                    .battlefield (.player (.stepPlayers v))
                  else dest
                let mods' :=
                  match mods.choice? with
                  | some ch =>
                    if ch.chooser == .controller then { mods with choice? := some { ch with chooser := .player (.stepPlayers v) } }
                    else mods
                  | none => mods
                .moveZone pool dest' verb mods'
              | other => other
            return some (.forEach (.eachPlayer { relation := rel, pred }) v instr, b, ctx3)
        | _ =>
        if let some (instr0, b, ctx2) := hooks.parseAtomic { ctx1 with lastPlayer? := some who } ("put " ++ putTail) then
          let instr :=
            match who with
            | .target idx =>
              let tr : AstTransform := {
                expr := {
                  onObjectPred := fun
                    | .controlledBy { relation := .anyPlayer, pred := .thatPlayer } => .controlledBy (.ofExpr (.target idx))
                    | .ownedBy { relation := .anyPlayer, pred := .thatPlayer } => .ownedBy (.ofExpr (.target idx))
                    | p => p
                }
              }
              tr.mapInstruction instr0
            | _ => instr0
          return some (instr, b, ctx2)
  if let some (whoStr, retTail) := (sl.splitFirstLow? " returns ").orElse (fun _ => sl.splitFirstLow? " return ") then
    if lower whoStr != "you" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some (instr0, b, ctx2) := hooks.parseAtomic { ctx1 with lastPlayer? := some who } ("return " ++ retTail) then
          let instr :=
            match instr0 with
            | .moveZone pool dest verb mods =>
              let mods' :=
                match mods.choice? with
                | some ch =>
                  if ch.chooser == .controller then { mods with choice? := some { ch with chooser := .player who } }
                  else mods
                | none => mods
              .moveZone pool dest verb mods'
            | other => other
          return some (instr, b, ctx2)
  -- Normalize `"<who> chooses <obj> and exiles it"` (`Sothera, the Supervoid`) to `"<who> exiles <obj>"`
  let exSl : LowerSlice :=
    match (sl.splitFirstLow? " chooses ").orElse (fun _ => sl.splitFirstLow? " choose ") with
    | some (whoStr, chRest) =>
      match (dropSuffixCI? chRest " and exiles it").orElse (fun _ => dropSuffixCI? chRest " and exile it") with
      | some whatStr => LowerSlice.of s!"{whoStr} exiles {whatStr}"
      | none => sl
    | none => sl
  if let some (whoStr, exTail0) := (exSl.splitFirstLow? " exiles ").orElse (fun _ => exSl.splitFirstLow? " exile ") then
    if lower whoStr != "you" && !(lower exTail0).contains ", then " then
      let (exTail0b, inlinePlayPart?) : String × Option String :=
        match splitFirstUnquotedCI? exTail0 " and may play " with
        | some (a, b) => (a, some ("they may play " ++ b))
        | none => (exTail0, none)
      let (exTail1, linkSrc) :=
        match dropSuffixCI? exTail0b " linked to this permanent" with
        | some b => (b, true)
        | none => (exTail0b, false)
      let exTail := (dropSuffixCI? exTail1 " of their choice").getD exTail1
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        if let some basePart := (splitFirstUnquotedCI? exTail " with the greatest mana value among ").map Prod.fst
            |>.orElse (fun _ => dropSuffixCI? exTail " with the greatest mana value") then
          let bClean := ((dropPrefixCI? basePart "a ").orElse fun _ => dropPrefixCI? basePart "an ") |>.getD basePart
          if let some np := parseNounPhrase bClean then
            let stripCtrl : ObjectPred → ObjectPred
              | .controlledBy _ => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter fun | .controlledBy _ => false | _ => true)
              | other => other
            let basePred := stripCtrl np.filter.pred
            let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }])
            let ch : MoveChoiceSpec := { chooser := .player who, count := .exact (.const 1), extremeMetric? := some (true, .stat .manaValue) }
            return some (.moveZone pool .exile .exile { choice? := some ch }, true, ctx1)
        if let some basePart := (splitFirstUnquotedCI? exTail " with the least power among ").map Prod.fst
            |>.orElse (fun _ => dropSuffixCI? exTail " with the least power") then
          let bClean := ((dropPrefixCI? basePart "a ").orElse fun _ => dropPrefixCI? basePart "an ") |>.getD basePart
          if let some np := parseNounPhrase bClean then
            let stripCtrl : ObjectPred → ObjectPred
              | .controlledBy _ => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter fun | .controlledBy _ => false | _ => true)
              | other => other
            let basePred := stripCtrl np.filter.pred
            let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }])
            let ch : MoveChoiceSpec := { chooser := .player who, count := .exact (.const 1), extremeMetric? := some (false, .stat .power) }
            return some (.moveZone pool .exile .exile { choice? := some ch }, true, ctx1)
        let exLow := lower exTail
        if let some part1 := (dropSuffixCI? exTail " and their graveyard").orElse
            (fun _ => (dropSuffixCI? exTail " and his or her graveyard").orElse
              fun _ => dropSuffixCI? exTail " and that player's graveyard") then
          let p1Low := lower part1
          if !p1Low.contains "target " && !p1Low.contains "all " && !p1Low.contains "each " &&
              (p1Low.endsWith " they control" || p1Low.endsWith " that player controls") then
            let (cntR, predRaw) := (parseExprCountRange? part1).getD (.exact (.const 1), part1)
            let predClean := ((dropPrefixCI? predRaw "a ").orElse fun _ => dropPrefixCI? predRaw "an ") |>.getD predRaw
            if let some np := parseNounPhrase predClean then
              let stripCtrl : ObjectPred → ObjectPred
                | .controlledBy _ => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter fun | .controlledBy _ => false | _ => true)
                | other => other
              let basePred := stripCtrl np.filter.pred
              match who with
              | .matching rel pred =>
                let (v, ctx2) := ctx1.allocLoopVar
                let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v) }])
                let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := cntR }
                let exGy := Instruction.moveZone (.inZones (.graveyardOf (.stepPlayers v)) (.isKind .card)) .exile .exile {}
                return some (.forEach (.eachPlayer { relation := rel, pred }) v (.seq #[.moveZone pool .exile .exile { choice? := some ch, linkToSource := linkSrc }, exGy]), true, ctx2)
              | _ =>
                let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }])
                let ch : MoveChoiceSpec := { chooser := .player who, count := cntR }
                let exGy := Instruction.moveZone (.inZones (.graveyardOf who) (.isKind .card)) .exile .exile {}
                return some (.seq #[.moveZone pool .exile .exile { choice? := some ch, linkToSource := linkSrc }, exGy], true, ctx1)
        let isChoiceFromControl :=
          !exLow.contains "target " && !exLow.contains "all " && !exLow.contains "each " &&
          (exLow.endsWith " they control" || exLow.endsWith " that player controls")
        if isChoiceFromControl then
          let (cntR, predRaw) := (parseExprCountRange? exTail).getD (.exact (.const 1), exTail)
          let predClean := ((dropPrefixCI? predRaw "a ").orElse fun _ => dropPrefixCI? predRaw "an ") |>.getD predRaw
          if let some np := parseNounPhrase predClean then
            let stripCtrl : ObjectPred → ObjectPred
              | .controlledBy _ => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter fun | .controlledBy _ => false | _ => true)
              | other => other
            let basePred := stripCtrl np.filter.pred
            match who with
            | .matching rel pred =>
              let (v, ctx2) := ctx1.allocLoopVar
              let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v) }])
              let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := cntR }
              return some (.forEach (.eachPlayer { relation := rel, pred }) v (.moveZone pool .exile .exile { choice? := some ch, linkToSource := linkSrc }), true, ctx2)
            | _ =>
              let pool := ObjectExpr.inZones .battlefield (ObjectPred.andAll #[basePred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr who }])
              let ch : MoveChoiceSpec := { chooser := .player who, count := cntR }
              return some (.moveZone pool .exile .exile { choice? := some ch, linkToSource := linkSrc }, true, ctx1)
        let handSfx? :=
          (dropSuffixCI? exTail " from their hand").orElse fun _ =>
          (dropSuffixCI? exTail " from his or her hand").orElse fun _ =>
          dropSuffixCI? exTail " from that player's hand"
        if let some handCore := handSfx? then
          let hLow := lower handCore
          if !hLow.contains "target " && !hLow.contains "all " && !hLow.contains "each " then
            let (cntR, predRaw) := (parseExprCountRange? handCore).getD (.exact (.const 1), handCore)
            let predClean := ((dropPrefixCI? predRaw "a ").orElse fun _ => dropPrefixCI? predRaw "an ") |>.getD predRaw
            let predCore := ((dropSuffixCI? predClean " cards").orElse fun _ => dropSuffixCI? predClean " card") |>.getD predClean
            let pred : ObjectPred :=
              if predCore.isEmpty || lower predCore == "card" || lower predCore == "cards" then .anyObject
              else match parseNounPhrase (predCore ++ " card") with
                | some np =>
                  match np.filter.pred with
                  | .isKind .card => .anyObject
                  | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
                  | other => other
                | none => .anyObject
            match who with
            | .matching rel pPred =>
              let (v, ctx2) := ctx1.allocLoopVar
              let pool := ObjectExpr.inZones (.handOf (.stepPlayers v)) pred
              let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := cntR }
              let gpp? : Option GrantPlayPermSpec :=
                inlinePlayPart?.bind fun pStr =>
                  (parseGrantPlayPermClause? { ctx2 with lastPlayer? := some (.stepPlayers v) } pStr).map fun (_, g0, _) =>
                    { g0 with beneficiary? := some (.stepPlayers v) }
              return some (.forEach (.eachPlayer { relation := rel, pred := pPred }) v (.moveZone pool .exile .exile { choice? := some ch, linkToSource := linkSrc, grantPlayPerm? := gpp? }), true, ctx2)
            | _ =>
              let pool := ObjectExpr.inZones (.handOf who) pred
              let ch : MoveChoiceSpec := { chooser := .player who, count := cntR }
              let gpp? : Option GrantPlayPermSpec :=
                inlinePlayPart?.bind fun pStr =>
                  (parseGrantPlayPermClause? { ctx1 with lastPlayer? := some who } pStr).map fun (_, g0, _) =>
                    { g0 with beneficiary? := some who }
              return some (.moveZone pool .exile .exile { choice? := some ch, linkToSource := linkSrc, grantPlayPerm? := gpp? }, true, ctx1)
        let gySfx? :=
          (dropSuffixCI? exTail " from their graveyard").orElse fun _ =>
          (dropSuffixCI? exTail " from his or her graveyard").orElse fun _ =>
          dropSuffixCI? exTail " from that player's graveyard"
        if let some gyCore := gySfx? then
          let gLow := lower gyCore
          if !gLow.contains "target " && !gLow.contains "all " && !gLow.contains "each " then
            let (cntR, predRaw) := (parseExprCountRange? gyCore).getD (.exact (.const 1), gyCore)
            let predClean := ((dropPrefixCI? predRaw "a ").orElse fun _ => dropPrefixCI? predRaw "an ") |>.getD predRaw
            let predCore := ((dropSuffixCI? predClean " cards").orElse fun _ => dropSuffixCI? predClean " card") |>.getD predClean
            let pred : ObjectPred :=
              if predCore.isEmpty || lower predCore == "card" || lower predCore == "cards" then .anyObject
              else match parseNounPhrase (predCore ++ " card") with
                | some np =>
                  match np.filter.pred with
                  | .isKind .card => .anyObject
                  | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
                  | other => other
                | none => .anyObject
            match who with
            | .matching rel pPred =>
              let (v, ctx2) := ctx1.allocLoopVar
              let pool := ObjectExpr.inZones (.graveyardOf (.stepPlayers v)) pred
              let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := cntR }
              return some (.forEach (.eachPlayer { relation := rel, pred := pPred }) v (.moveZone pool .exile .exile { choice? := some ch, linkToSource := linkSrc }), true, ctx2)
            | _ =>
              let pool := ObjectExpr.inZones (.graveyardOf who) pred
              let ch : MoveChoiceSpec := { chooser := .player who, count := cntR }
              return some (.moveZone pool .exile .exile { choice? := some ch, linkToSource := linkSrc }, true, ctx1)
        match who with
        | .matching rel pred =>
          let (v, ctx2) := ctx1.allocLoopVar
          if let some (instr, b, ctx3) := hooks.parseAtomic { ctx2 with lastPlayer? := some (.stepPlayers v) } ("exile " ++ exTail) then
            return some (.forEach (.eachPlayer { relation := rel, pred }) v instr, b, ctx3)
        | _ =>
          if let some (instr, b, ctx2) := hooks.parseAtomic { ctx1 with lastPlayer? := some who } ("exile " ++ exTail) then
            return some (instr, b, ctx2)
  return none

/-- Subject-verb zone-movement & owner-library clauses (Section 15c):
`"The owner(s) of <obj> draws/puts/shuffles ..."`, `"<obj>'s owner puts/shuffles/draws ..."`,
`"<who> manifests/shuffles/puts/exiles ..."`. -/
def parseSubjectZoneMove? (hooks : AtomicInstrHooks) (ctx : DiscourseCtx) (_norm : String) (sl : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) :=
  (parseOwnerZoneMove? ctx sl).orElse fun _ =>
    parsePlayerZoneMove? hooks ctx sl

end Mtg.Engine.Parser
