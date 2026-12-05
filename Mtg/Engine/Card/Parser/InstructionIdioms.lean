import Mtg.Engine.Card.Parser.InstructionClause

/-!
# Stage-4b-iii Multi-Sentence Idiom Combinator (`InstructionIdioms`)

Multi-sentence idioms, library inspect/search sequences, multi-sentence
reflexive/delayed triggers, and `instead choose` target alt-domains
(`tryParseMultiSentenceIdiom?`), compiling in parallel with `InstructionModal`
and `InstructionCombinators`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-- Sections 2a0–2a6: standalone spell self-exile, multi-sentence mana spend,
Parley, surveil-reveal, shared keywords, Promise of Loyalty, Troi, and T'Pring. -/
@[noinline] private def tryParseLeadMultiSentenceIdiom? (qp : QuotedAbilityParsers)
    (opts : EffectParseOpts) (sents : Array String) (sent : String) (sl : LowerSlice)
    (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low
  let cardName := opts.cardName

  -- 2a0. Standalone `"Exile <this spell>."` on instants/sorceries
  if opts.isSpell then
    let selfExileNorm := lower (replaceCardNameOutsideQuotes sent cardName "this spell")
    if selfExileNorm == "exile this spell" || selfExileNorm == "exile this card" ||
        selfExileNorm == "until end of turn, if this spell would leave the stack, exile it instead" then
      return some { st with steps := steps.push (none, .installEffect (.applyReplacement .untilEndOfTurn .exileOnLeaveStack)), idx := idx + 1 }

  -- 2a. Multi-sentence `Add <mana>. Spend this mana only ... / Until end of turn, you don't lose this mana...`
  if sl.startsWithLow "add " && idx + 1 < sents.size then
    let n1Low := lower sents[idx + 1]!
    if n1Low.startsWith "spend this mana only" || n1Low.contains "don't lose this mana as steps and phases end" then
      if let some mp := parseManaProductionSpec #[sents[idx]!, sents[idx + 1]!] cardName then
        return some { st with steps := steps.push (none, .player (.addMana .you mp)), idx := idx + 2 }

  -- 2a1. Multi-sentence Parley
  if sLow == "each player reveals the top card of their library, then draws a card" then
    let (vRev, ctx1) := ctx.allocVar
    return some {
      ctx := { ctx1 with lastPlayer? := some .eachPlayer }
      steps := steps.push (some vRev, .player (.reveal .eachPlayer (.topOfLibrary .eachPlayer (.const 1))))
                    |>.push (none, .player (.drawCards .eachPlayer (.const 1)))
      idx := idx + 1
    }
  if sLow == "each player reveals the top card of each player's library" && idx + 1 < sents.size &&
      lower (cleanClause sents[idx + 1]!) == "each player draws a card" then
    let (vRev, ctx1) := ctx.allocVar
    return some {
      ctx := { ctx1 with lastPlayer? := some .eachPlayer }
      steps := steps.push (some vRev, .player (.reveal .eachPlayer (.topOfLibrary .eachPlayer (.const 1))))
                    |>.push (none, .player (.drawCards .eachPlayer (.const 1)))
      idx := idx + 2
    }

  -- 2a2. `"Surveil <N>, then you may reveal the top card of your library."`
  if sl.startsWithLow "surveil " && sLow.contains ", then you may reveal the top card of your library" then
    if let some (survPart, revPart) := sl.splitFirstLow? ", then " then
      if let some (survI, _, ctx1) := parseSingleClause qp ctx survPart then
        if let some (revI, _, ctx2) := parseSingleClause qp ctx1 revPart then
          let (vRev, ctx3) := ctx2.allocVar
          return some { ctx := ctx3, steps := steps.push (none, survI) |>.push (some vRev, revI), idx := idx + 1 }

  -- 2a3. 2-sentence shared keywords (`Concerted Effort`)
  if idx + 1 < sents.size && (lower (cleanClause sents[idx + 1]!)).startsWith "the same is true for " then
    if let some (toStr, gainRest) := sl.splitFirstLow? " gain " then
      if let some (kwDurPart, ifPart) := splitFirstUnquotedCI? gainRest " if " then
        if let some (fromStr, _) := splitFirstUnquotedCI? ifPart " has " then
          let (kw0Str, dur?) := peelTrailingDuration kwDurPart (some ctx)
          if let some kw0 := KeywordTag.ofOracle? kw0Str then
            let listRest0 := (dropPrefixCI? (cleanClause sents[idx + 1]!) "the same is true for ").getD ""
            let listNorm := listRest0.replace ", and " ", " |>.replace " and " ", "
            let kwParts := listNorm.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
            let extraKws := kwParts.filterMap KeywordTag.ofOracle? |>.toArray
            if extraKws.size == kwParts.length && !extraKws.isEmpty then
              match parseObjWithCtx ctx toStr, parseNounPhrase fromStr with
              | some (toObjs, ctx1), some fromNp =>
                return some { ctx := ctx1, steps := steps.push (none, .permanent (.shareKeywords fromNp.filter toObjs (#[kw0] ++ extraKws) (dur?.getD .untilEndOfTurn))), idx := idx + 2 }
              | _, _ => pure ()

  -- 2a4. `Promise of Loyalty` (original 2-sentence & canonical 3-sentence forms)
  if sl.startsWithLow "each player puts " && sl.endsWithLow " on a creature they control and sacrifices the rest" && idx + 1 < sents.size then
    let s1Low := lower (cleanClause sents[idx + 1]!)
    if s1Low.startsWith "each of those creatures can't attack you or planeswalkers you control for as long as it has " then
      let ctrStr := (sl.dropPrefixLow? "each player puts ").bind (fun r => (splitFirstUnquotedCI? r " on a creature they control").map Prod.fst) |>.getD ""
      if let some (k, amt) := parseCounterSpec? ctrStr then
        let (vPl, ctx1) := ctx.allocLoopVar
        let (vCh, ctx2) := ctx1.allocLoopVar
        let plPool := ObjectExpr.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers vPl))])
        let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers vPl), count := .exact (.const 1) }
        let putI := Instruction.permanent (.modifyCounters (.put k amt) plPool (some ch))
        let sacI := Instruction.moveZone (.diff plPool (.stepObjects vCh)) .graveyard .sacrifice {}
        let ruleI := Instruction.installEffect (.applyContinuous (.whileHasCounter (.stepObjects vCh) k) (.stepObjects vCh)
          (.applyRule (.combat (.cantAttackPlayer .anyObject .you (some (.all #[.hasType .planeswalker, .controlledBy .you]))))))
        return some { ctx := ctx2, steps := steps.push (none, .forEach (.eachPlayer .any) vPl (.bind vCh putI (.seq #[sacI, ruleI]))), idx := idx + 2 }
  if (sl.startsWithLow "for each player, put " || sl.startsWithLow "for each a player, put ") &&
      (sl.endsWithLow " on that player chooses one among creature that player controls" ||
       sl.endsWithLow " on that player chooses a among creature that player controls") && idx + 2 < sents.size then
    let s1Low := lower (cleanClause sents[idx + 1]!)
    let s2Low := lower (cleanClause sents[idx + 2]!)
    if s1Low.startsWith "sacrifice creature that player controls other than " &&
        (s2Low.contains " can't attack you or planeswalkers you control for as long as " ||
         s2Low.contains " can't attack you or planeswalker you control for as long as ") then
      let ctrStr := ((sl.dropPrefixLow? "for each player, put ").orElse fun _ =>
          sl.dropPrefixLow? "for each a player, put ").bind
        (fun r => (splitFirstUnquotedCI? r " on that player chooses").map Prod.fst) |>.getD ""
      if let some (k, amt) := parseCounterSpec? ctrStr then
        let (vPl, ctx1) := ctx.allocLoopVar
        let (vCh, ctx2) := ctx1.allocLoopVar
        let plPool := ObjectExpr.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers vPl))])
        let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers vPl), count := .exact (.const 1) }
        let putI := Instruction.permanent (.modifyCounters (.put k amt) plPool (some ch))
        let sacI := Instruction.moveZone (.diff plPool (.stepObjects vCh)) .graveyard .sacrifice {}
        let ruleI := Instruction.installEffect (.applyContinuous (.whileHasCounter (.stepObjects vCh) k) (.stepObjects vCh)
          (.applyRule (.combat (.cantAttackPlayer .anyObject .you (some (.all #[.hasType .planeswalker, .controlledBy .you]))))))
        return some { ctx := ctx2, steps := steps.push (none, .forEach (.eachPlayer .any) vPl (.bind vCh putI (.seq #[sacI, ruleI]))), idx := idx + 3 }

  -- 2a5. 4-sentence `Cmdr. Troi, Outgoing Empath`
  if (sLow.contains " may cast a spell from their hand without paying its mana cost" ||
      (sLow.contains " may cast up to 1 of card in " && sLow.contains " hand now without paying their mana costs")) &&
      idx + 3 < sents.size then
    let s1 := lower (cleanClause sents[idx + 1]!)
    let s2 := lower (cleanClause sents[idx + 2]!)
    let s3 := cleanClause sents[idx + 3]!
    if (s1 == "if they do, you copy that spell" || s1 == "if they do, copy that spell" || s1 == "if you do, copy those cards") &&
        s2 == "you may choose new targets for the copy" then
      let onNoStr? := (dropPrefixCI? s3 "if they don't, ").orElse (fun _ => dropPrefixCI? s3 "otherwise, ")
      if let some onNoStr := onNoStr? then
        if let some (playObj, gpp, ctx1) := parseGrantPlayPermClause? ctx sent then
          let (vCast, ctx2) := ctx1.allocVar
          if let some (onNoI, _, ctx3) := parseSingleClause qp ctx2 onNoStr then
            return some {
              ctx := ctx3
              steps := steps.push (some vCast, .stack (.mayCastOrPlay playObj gpp))
                            |>.push (none, .ifCond (.stepSucceeded vCast) (.stack (.copyStackObject (.stepObjects vCast) (.const 1) true)) onNoI)
              idx := idx + 4
            }

  -- 2a6. 2-sentence `T'Pring, Never Parted`
  if sLow == "you may have the chosen creatures fight each other" && ctx.slots.size >= 2 && idx + 1 < sents.size then
    let s1 := cleanClause sents[idx + 1]!
    if let some afterDie := dropPrefixCI? s1 "whenever a creature that fought this way dies this turn, " then
      if let some (dieBody, _, _) := parseSingleClause qp ctx afterDie then
        let (vFight, ctx1) := ctx.allocVar
        let dt : DelayedTriggerSpec := {
          pattern := .permanentDies (.all #[.hasType .creature, .sameAs (.stepVar vFight)])
          duration := .untilEndOfTurn
          oneShot := false
          effect := { targets := .none, body := dieBody }
        }
        return some {
          ctx := ctx1
          steps := steps.push (none, .optional .you none (.bind vFight (.damage (.fight (.target 0) (.target 1) false)) (.installEffect (.createDelayedTrigger dt))) .noop)
          idx := idx + 2
        }
  return none

/-- Sections 2b–2c1: multi-sentence `InspectLibrarySpec`, `SearchLibrarySpec`,
and `", then reveal/exile/look"` library sequences. -/
@[noinline] private def tryParseLibrarySeqIdiom? (qp : QuotedAbilityParsers)
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 2b. Multi-sentence `InspectLibrarySpec` (also allowing leading `"Then "`)
  let inspRes? :=
    (parseInspectLibrarySeq? ctx sents idx).orElse fun _ =>
      match sl.dropPrefixLow? "then " with
      | some rest => Id.run do
        let mut fakeSents : Array String := #[rest]
        for k in [idx + 1 : sents.size] do
          fakeSents := fakeSents.push sents[k]!
        return parseInspectLibrarySeq? ctx fakeSents 0
      | none => none
  if let some (instr, consumed, ctx1) := inspRes? then
    let (v, ctx2) := ctx1.allocVar
    let revPred? : Option ObjectPred :=
      match instr with
      | .player (.inspectLibrary { source := .revealUntil _ pred _ _, action := .none, .. }) => some pred
      | _ => none
    return some { ctx := { ctx2 with lastRevealUntilPred? := revPred? }, steps := steps.push (some v, instr), idx := idx + consumed }

  -- 2c. Multi-sentence `SearchLibrarySpec`
  if let some (searchHead, followTail) := sl.splitFirstLow? ", shuffle, then " then
    if let some (sInstr, _, ctx1) := parseSearchLibrarySeq? ctx #[searchHead ++ ", then shuffle"] 0 then
      let (v, ctx2) := ctx1.allocVar
      if let some (fInstr, fb, ctx3) := parseSingleClause qp ctx2 followTail then
        let (vf?, ctx4) := if fb then let (vf, c) := ctx3.allocVar; (some vf, c) else (none, ctx3)
        return some { ctx := ctx4, steps := steps.push (some v, sInstr) |>.push (vf?, fInstr), idx := idx + 1 }
  if let some (instr, consumed, ctx1) := parseSearchLibrarySeq? ctx sents idx then
    let (v, ctx2) := ctx1.allocVar
    return some { ctx := ctx2, steps := steps.push (some v, instr), idx := idx + consumed }
  if let some maySearch := sl.dropPrefixLow? "you may search " then
    let mut fakeSents : Array String := #["search " ++ maySearch]
    for k in [idx + 1 : sents.size] do
      fakeSents := fakeSents.push sents[k]!
    if let some (instr, consumed, ctx1) := parseSearchLibrarySeq? ctx fakeSents 0 then
      let (v, ctx2) := ctx1.allocVar
      return some { ctx := ctx2, steps := steps.push (some v, .optional .you none instr .noop), idx := idx + consumed }
  if let some (whoStr, maySearch) := sl.splitFirstLow? " may search " then
    if lower whoStr != "you" then
      if let some (who, ctx0) := parsePlayerWithCtx ctx whoStr then
        let mut fakeSents : Array String := #["search " ++ maySearch]
        for k in [idx + 1 : sents.size] do
          fakeSents := fakeSents.push sents[k]!
        if let some (instr0, consumed, ctx1) := parseSearchLibrarySeq? { ctx0 with lastPlayer? := some who } fakeSents 0 then
          let instr :=
            match instr0 with
            | .player (.searchLibrary spec) =>
              let zones' := if spec.zones.owner == .ofPlayer who then spec.zones else .libraryOf who
              let dest' := match spec.dest with | .battlefield .controller => .battlefield (.player who) | d => d
              .player (.searchLibrary { spec with searcher := who, zones := zones', dest := dest' })
            | other => other
          let (v, ctx2) := ctx1.allocVar
          return some { ctx := ctx2, steps := steps.push (some v, .optional who none instr .noop), idx := idx + consumed }

  -- 2c1. `", then reveal/exile cards ..."` / `", then look at ..."`
  if sLow.contains ", then reveal cards from the top of " ||
      sLow.contains ", then exile cards from the top of " ||
      sLow.contains ", then look at the top " then
    if let some (lhsS, rhsS) := sl.splitFirstLow? ", then " then
      if let some (i1, b1, ctx1) := parseSingleClause qp ctx lhsS then
        let (v1?, ctxMid) := if b1 then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
        let mut fakeSents : Array String := #[rhsS]
        for k in [idx + 1 : sents.size] do
          fakeSents := fakeSents.push sents[k]!
        if let some (inspI, consumed, ctx2) := parseInspectLibrarySeq? ctxMid fakeSents 0 then
          let (v2, ctx3) := ctx2.allocVar
          let revPred? : Option ObjectPred :=
            match inspI with
            | .player (.inspectLibrary { source := .revealUntil _ pred _ _, action := .none, .. }) => some pred
            | _ => none
          return some { ctx := { ctx3 with lastRevealUntilPred? := revPred? }, steps := steps.push (v1?, i1) |>.push (some v2, inspI), idx := idx + consumed }
  return none

/-- Sections 2c2–2d: Cloak and Dagger, Super-Adaptoid, choose-a-counter,
Salt Vampire, Vulcan Mind-Meld, Pavel Chekov, and opponent-reveal discard/exile. -/
@[noinline] private def tryParseHandAndCounterMultiIdiom?
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 2c2. 3-sentence `Cloak and Dagger`
  if sLow == "choose target opponent and up to one target creature they control" && idx + 2 < sents.size then
    let s1 := lower (cleanClause sents[idx + 1]!)
    let s2 := lower (cleanClause sents[idx + 2]!)
    if s1 == "they reveal their hand" && s2.startsWith "you may exile a nonland card from their hand or the chosen creature until " then
      let (_, ctx1) := ctx.pushTargetSlot { domain := .player .opponent, count := .exact 1 }
      let (_, ctx2) := ctx1.pushTargetSlot {
        domain := .object .battlefield (.all #[
          .hasType .creature,
          .controlledBy { relation := .opponent, pred := .matchesExpr (.target 0) }
        ])
        count := .upTo 1
      }
      let nonlandPred : ObjectPred :=
        (parseNounPhrase "nonland card").map (·.filter.pred) |>.getD (.not (.hasType .land))
      let ch : MoveChoiceSpec := { chooser := .controller, count := .exact (.const 1) }
      let pool : ObjectExpr := .union #[.inZones (.handOf (.target 0)) nonlandPred, .target 1]
      return some {
        ctx := { ctx2 with lastPlayer? := some (.target 0) }
        steps := steps.push (none, .player (.reveal (.target 0) (.inZones (.handOf (.target 0)) .anyObject)))
                      |>.push (none, .optional .you none
                        (.moveZone pool .exile .exile { choice? := some ch, exileUntilSourceLeaves := true })
                        .noop)
        idx := idx + 3
      }

  -- 2c3. 2-sentence keyword-counter copying (`Super-Adaptoid`)
  if sLow.contains "has haste and " && idx + 1 < sents.size && (lower (cleanClause sents[idx + 1]!)).startsWith "do the same for " then
    let srcObj := ctx.lastSubject?.getD (.target (ctx.lastTargetSlot?.getD 0))
    return some { st with steps := steps.push (none, .permanent (.modifyCounters (.copyMissingKeywords srcObj) .this)), idx := idx + 2 }

  -- 2c4. 2-sentence `"Choose a counter on <obj>. Put another counter of that kind on it."`
  if let some objRaw := sl.dropPrefixLow? "choose a counter on " then
    if idx + 1 < sents.size && lower (cleanClause sents[idx + 1]!) == "put another counter of that kind on it" then
      if let some (obj, ctx1) := parseObjWithCtx ctx objRaw then
        return some { ctx := { ctx1 with lastSubject? := some obj }, steps := steps.push (none, .permanent (.modifyCounters .putAnotherOfChosen obj)), idx := idx + 2 }

  -- 2c5. 2-sentence `Salt Vampire`
  if let some chooseRaw := sl.dropPrefixLow? "you may choose " then
    if let some cardRaw := dropSuffixCI? chooseRaw " from it" then
      if idx + 1 < sents.size then
        if lower (cleanClause sents[idx + 1]!) == "if you do, that player exiles that card, then draws a card" then
          if let some who := ctx.lastPlayer? then
            let whatClean := ((dropPrefixCI? cardRaw "a ").orElse fun _ => dropPrefixCI? cardRaw "an ") |>.getD cardRaw
            let pred : ObjectPred :=
              if lower whatClean == "card" then .anyObject
              else (parseNounPhrase whatClean).map (·.filter.pred) |>.getD .anyObject
            let ch : MoveChoiceSpec := { chooser := .controller, count := .exact (.const 1) }
            let (vEx, ctx1) := ctx.allocVar
            let body := Instruction.bind vEx
              (.moveZone (.inZones (.handOf who) pred) .exile .exile { choice? := some ch })
              (.ifCond (.stepSucceeded vEx) (.player (.drawCards who (.const 1))) .noop)
            return some { ctx := ctx1, steps := steps.push (none, .optional .you none body .noop), idx := idx + 2 }

  -- 2c6. 4-sentence `Vulcan Mind-Meld`
  if sLow == "target opponent looks at the top card of your library, then exiles it face down" && idx + 3 < sents.size then
    let s1 := lower (cleanClause sents[idx + 1]!)
    let s2 := lower (cleanClause sents[idx + 2]!)
    let s3 := lower (cleanClause sents[idx + 3]!)
    if s1.startsWith "you look at the top " && s1.endsWith " of their library, then exile them face down" &&
        s2.startsWith "for each card exiled this way, the player who exiled it may play it for as long as it remains exiled" &&
        s3.startsWith "mana of any type can be spent" then
      let nStr0 := (dropPrefixCI? s1 "you look at the top ").getD "two"
      let nStr := (splitFirstUnquotedCI? nStr0 " cards").map Prod.fst |>.getD "two"
      let n : Nat := (parseNatWord? nStr).getD 2
      let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
      let opp : PlayerExpr := .target slotIdx
      let gp1 : GrantPlayPermSpec := {
        duration := .whileInZone .this .exile, landsAllowed := true, anyManaColor := true, beneficiary? := some opp
      }
      let gp2 : GrantPlayPermSpec := {
        duration := .whileInZone .this .exile, landsAllowed := true, anyManaColor := true
      }
      let (v1, ctx2) := ctx1.allocVar
      let (v2, ctx3) := ctx2.allocVar
      return some {
        ctx := { ctx3 with lastPlayer? := some opp }
        steps := steps.push (some v1, .moveZone (.topOfLibrary .you (.const 1)) .exile .exile { enterFaceDown := true, grantPlayPerm? := some gp1 })
                      |>.push (some v2, .moveZone (.topOfLibrary opp (.const (Int.ofNat n))) .exile .exile { enterFaceDown := true, grantPlayPerm? := some gp2 })
        idx := idx + 4
      }

  -- 2c7. 3-sentence `Ensign Pavel Chekov`
  if let some exTail := sl.dropPrefixLow? "each opponent exiles the top x cards of their library, where x is " then
    if idx + 2 < sents.size then
      let s1 := cleanClause sents[idx + 1]!
      let s2 := lower (cleanClause sents[idx + 2]!)
      if let some choosePart := dropPrefixCI? s1 "for each opponent, choose " then
        if (lower choosePart).contains " exiled this way" &&
            s2.startsWith "you may play the chosen cards for as long as they remain exiled" then
          if let some valX := parseValueWithCtx ctx exTail then
            let predPart0 := (splitFirstUnquotedCI? choosePart " that player owns").map Prod.fst |>.getD choosePart
            let predClean := ((dropPrefixCI? predPart0 "a ").orElse fun _ => dropPrefixCI? predPart0 "an ") |>.getD predPart0
            let predCore := (dropSuffixCI? predClean " card").getD predClean
            let filtPred? : Option ObjectPred :=
              if lower predCore == "card" then none
              else (parseNounPhrase predCore).map (·.filter.pred)
            let (vLoop, ctx1) := ctx.allocLoopVar
            let gp : GrantPlayPermSpec := {
              duration := .whileInZone .this .exile
              landsAllowed := true
              maxCasts? := some 1
              filter? := filtPred?
            }
            return some {
              ctx := ctx1
              steps := steps.push (none, .forEach (.eachPlayer .opponent) vLoop
                (.moveZone (.topOfLibrary (.stepPlayers vLoop) valX) .exile .exile { grantPlayPerm? := some gp }))
              idx := idx + 3
            }

  -- 2d. 3-sentence `"<opponent> reveals ... You choose <card> ... <who> discards/exiles that card."`
  if (sl.endsWithLow " reveals their hand" || sLow.contains " reveals a number of cards from their hand equal to ") && idx + 2 < sents.size then
    let s1 := cleanClause sents[idx + 1]!
    let s2 := lower (cleanClause sents[idx + 2]!)
    let isDiscard := s2.contains "discards that card" || s2.contains "discard that card"
    let isExile := s2.contains "exile that card" || s2.contains "exiles that card"
    if (lower s1).startsWith "you choose " && (isDiscard || isExile) then
      if let some (whoStr, eqStr) := sl.splitFirstLow? " reveals a number of cards from their hand equal to " then
        if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
          if let some cnt := parseValueWithCtx ctx1 eqStr then
            let (vRev, ctx2) := ctx1.allocVar
            let revealStep : Instruction :=
              .player (.reveal who (.inZones (.handOf who) .anyObject) (some (.exact cnt)))
            let (dest, verb) := if isExile then (DestZoneSpec.exile, ZoneVerb.exile) else (DestZoneSpec.graveyard, ZoneVerb.discard)
            let ch : MoveChoiceSpec := { chooser := .player .you, count := .exact (.const 1) }
            let moveStep : Instruction :=
              .moveZone (.stepObjects vRev) dest verb { choice? := some ch }
            return some { ctx := ctx2, steps := steps.push (none, .bind vRev revealStep moveStep), idx := idx + 3 }
      let whoStr := (sl.dropSuffixLow? " reveals their hand").getD ""
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        let whatRaw := ((dropPrefixCI? s1 "you choose ").bind fun r =>
          (dropSuffixCI? r " from it").orElse fun _ => some r) |>.getD "a card"
        let whatClean := ((dropPrefixCI? whatRaw "a ").orElse fun _ => dropPrefixCI? whatRaw "an ") |>.getD whatRaw
        let whatCore := (dropSuffixCI? whatClean " card").getD whatClean
        let pred : ObjectPred :=
          if whatCore.isEmpty || lower whatCore == "card" then .anyObject
          else (parseNounPhrase (whatCore ++ " card")).map (·.filter.pred) |>.getD .anyObject
        let ch : MoveChoiceSpec := { chooser := .player .you, count := .exact (.const 1), revealFirst := true }
        let (dest, verb) := if isExile then (DestZoneSpec.exile, ZoneVerb.exile) else (DestZoneSpec.graveyard, ZoneVerb.discard)
        return some { ctx := ctx1, steps := steps.push (none, .moveZone (.inZones (.handOf who) pred) dest verb { choice? := some ch }), idx := idx + 3 }
  return none

/-- Sections 2d2–2e: multi-sentence reflexive/delayed triggers, multi-sentence
`for each`, discard-count follow-ups, and `instead choose` target alt-domains. -/
@[noinline] private def tryParseTailTriggerAndForEachIdiom? (qp : QuotedAbilityParsers)
    (opts : EffectParseOpts) (recParse : String → EffectParseOpts → Option Effect)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low
  let cardName := opts.cardName

  -- 2d2. Multi-sentence reflexive trigger
  let reflPrefix? : Option (Option ObjectPred × String) :=
    if let some r := sl.dropPrefixLow? "when one or more cards are milled this way, " then some (none, r)
    else if let some r := sl.dropPrefixLow? "when you do, " then
      if idx + 1 < sents.size then some (none, r) else none
    else if let some afterWhen := sl.dropPrefixLow? "when " then
      if let some (evPart, bodyPart) := splitFirstUnquotedCI? afterWhen " this way, " then
        let filt? : Option ObjectPred :=
          let dRest? :=
            (dropPrefixCI? evPart "you discard one or more ").orElse fun _ =>
            (dropPrefixCI? evPart "you discard a ").orElse fun _ =>
            dropPrefixCI? evPart "you discard an "
          dRest?.bind fun dRest =>
            (parseNounPhrase dRest).map fun np =>
              match np.filter.pred with
              | .isKind .card => .anyObject
              | .all ps =>
                let kept := ps.filter (· != .isKind .card)
                match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
              | other => other
        let filtClean? := match filt? with | some .anyObject => none | other => other
        some (filtClean?, bodyPart)
      else none
    else none
  if let some (filt?, reflStart) := reflPrefix? then
    let mut reflSents : Array String := #[reflStart]
    for k in [idx + 1 : sents.size] do
      reflSents := reflSents.push (cleanClause sents[k]!)
    let reflJoined := String.intercalate ". " reflSents.toList
    if let some reflEff := recParse reflJoined { cardName, isTrigger := true, initNextVarIdx := ctx.nextVarIdx } then
      let v := ctx.lastActionVar?.getD ⟨0⟩
      let cond : Condition :=
        match filt? with
        | some fp => .exists (.filter (.stepObjects v) fp)
        | none => .stepSucceeded v
      return some { st with steps := steps.push (none, .ifCond cond (mkReflexiveWhenYouDo reflEff) .noop), idx := sents.size }

  -- 2d3. Multi-sentence delayed trigger
  if sl.startsWithLow "until end of turn, at the beginning of " ||
      sl.startsWithLow "at the beginning of the next combat this turn, " ||
      (sl.startsWithLow "at the beginning of the next end step, " &&
        (sLow.contains "reveal cards " || sLow.contains "look at " || idx + 1 < sents.size)) then
    let trigStr := (sl.dropPrefixLow? "until end of turn, ").getD sent
    let hdrs := parseTriggerClauses trigStr cardName
    if let some hdr := hdrs[0]? then
      let mut bodySents : Array String := #[hdr.effectText]
      for k in [idx + 1 : sents.size] do
        bodySents := bodySents.push (cleanClause sents[k]!)
      let bodyJoined := String.intercalate ". " bodySents.toList
      if let some bodyEff := recParse bodyJoined {
        cardName, isTrigger := true, initLastActionVar? := ctx.lastActionVar?,
        initLastSubject? := ctx.lastSubject?, initNextVarIdx := ctx.nextVarIdx
      } then
        let isOneShot := sl.startsWithLow "at the beginning of the next " || sl.startsWithLow "when you next "
        return some {
          st with
          steps := steps.push (none, .installEffect (.createDelayedTrigger {
            pattern := hdr.pattern
            grouping := hdr.grouping
            duration := .untilEndOfTurn
            oneShot := isOneShot
            interveningIf? := hdr.interveningIf?
            effect := bodyEff
          }))
          idx := sents.size
        }

  -- 2d4. Multi-sentence `"For each a player / an opponent, <s1>. <s2>"`
  if let some forRest := sl.dropPrefixLow? "for each " then
    if idx + 1 < sents.size then
      let nxt := cleanClause sents[idx + 1]!
      let nxtLow := lower nxt
      if nxtLow.startsWith "if that player does, " || nxtLow.startsWith "if the number of those objects " then
        if let some (iterStr0, bodyStart) := splitFirstUnquotedCI? forRest ", " then
          let iterStr := ((dropPrefixCI? iterStr0 "a ").orElse fun _ => dropPrefixCI? iterStr0 "an ") |>.getD iterStr0
          if let some pf := (parsePlayerFilter? iterStr0).orElse (fun _ => parsePlayerFilter? iterStr) then
            let (v, ctx1) := ctx.allocVar
            let subJoined := bodyStart ++ ". " ++ nxt
            if let some subEff := recParse subJoined {
              cardName, isTrigger := opts.isTrigger, initLastPlayer? := some (.stepPlayers v)
            } then
              return some { ctx := ctx1, steps := steps.push (none, .forEach (.eachPlayer pf) v subEff.body), idx := idx + 2 }

  -- 2d4b. `"Each opponent discards <N> cards. For each opponent who didn't discard <M> <pred> cards this way, <follow>."`
  if let some discRest := sl.dropPrefixLow? "each opponent discards " then
    if idx + 1 < sents.size then
      let nxt := cleanClause sents[idx + 1]!
      if let some afterWho := dropPrefixCI? nxt "for each opponent who didn't discard " then
        if let some (reqStr, followStr) := splitFirstUnquotedCI? afterWho " this way, " then
          let nStr := ((dropSuffixCI? discRest " cards").orElse fun _ => dropSuffixCI? discRest " card") |>.getD discRest
          if let some n := parseNatWord? nStr then
            let ws := splitWordsRaw reqStr
            if ws.size >= 2 then
              if let some m := parseNatWord? ws[0]! then
                let predRaw := String.intercalate " " (ws.extract 1 ws.size).toList
                let predCore := ((dropSuffixCI? predRaw " cards").orElse fun _ => dropSuffixCI? predRaw " card") |>.getD predRaw
                let filtPred : ObjectPred :=
                  if lower predCore == "nonland" then .not (.hasType .land)
                  else (parseNounPhrase ("a " ++ predCore)).map (·.filter.pred) |>.getD .anyObject
                if let some (followInstr, _, ctx1) := parseSingleClause qp ctx followStr then
                  let (vLoop, ctx2) := ctx1.allocLoopVar
                  let (vDisc, ctx3) := ctx2.allocLoopVar
                  let body := Instruction.bind vDisc (Instruction.discardFixed n (.stepPlayers vLoop))
                    (.ifCond (.cmp .lt (.aggregate .count .one (.filter (.stepObjects vDisc) filtPred)) (.const m)) followInstr .noop)
                  return some { ctx := ctx3, steps := steps.push (none, .forEach (.eachPlayer .opponent) vLoop body), idx := idx + 2 }

  -- 2e. `"If <castPred>, instead choose <altTarget>."`
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (condStr, insteadRest) := splitFirstUnquotedCI? ifRest ", instead choose " then
      if let some cond := parseInstrCondition? condStr cardName (some ctx) then
        if let some altSlot := parseTargetSlot insteadRest then
          if !ctx.slots.isEmpty then
            let lastI := ctx.slots.size - 1
            return some {
              st with
              ctx := { ctx with slots := ctx.slots.set! lastI { ctx.slots[lastI]! with altDomainIf? := some (cond, altSlot.domain) } }
              idx := idx + 1
            }
  return none

/-- Multi-sentence idioms, library inspect/search sequences, multi-sentence
reflexive/delayed triggers, and `instead choose` target alt-domains (Sections 2a0–2e). -/
def tryParseMultiSentenceIdiom? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState :=
  (tryParseLeadMultiSentenceIdiom? qp opts sents sent sl st).orElse fun _ =>
  (tryParseLibrarySeqIdiom? qp sents sl st).orElse fun _ =>
  (tryParseHandAndCounterMultiIdiom? sents sl st).orElse fun _ =>
  tryParseTailTriggerAndForEachIdiom? qp opts recParse sents sent sl st

end Mtg.Engine.Parser
