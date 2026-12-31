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

/-- Sections 2a0–2a0b: self-exile, Comeuppance, Winds of Change, non-targeted choose,
multi-sentence mana production, and Emergent Ultimatum. -/
@[noinline] private def tryParseLeadMultiSentenceIdiomA1? (qp : QuotedAbilityParsers)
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

  -- 2a0a. 3-sentence `Comeuppance` prevention + dealback (Gatherer & canonical rendered forms)
  -- 2a0a0b. `Shellshock`: `"For each opponent/player, choose <targetSlot>."` target-introducer sentence
  if let some feRest := sl.dropPrefixLow? "for each " then
    if let some (whoStr, chBody) := splitFirstUnquotedCI? feRest ", choose " then
      if (lower chBody).contains "target " then
        if let some pf := parsePlayerFilter? whoStr then
          if pf == .opponent || pf == .any then
            if let some slot := parseTargetSlot s!"for each {whoStr}, {chBody}" then
              let (_, ctx1) := ctx.pushTargetSlot slot
              return some { st with ctx := { ctx1 with lastSubject? := some .allTargets }, idx := idx + 1 }

  -- 2a0a0b1. `Tempt with Mayhem` (must run before `2a0a0c` single-slot target introducer):
  if sLow == "choose target instant or sorcery spell" then
    if h3 : idx + 3 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3Low := lower (cleanClause (sents[idx + 3]'(by omega)))
      if s1Low == "each opponent may copy that spell and may choose new targets for the copy they control" &&
          s2Low == "you copy that spell once plus an additional time for each opponent who copied the spell this way" &&
          s3Low == "you may choose new targets for the copies you control" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .stack (.all #[.isSpell, .any #[.hasType .instant, .hasType .sorcery]])
        }
        return some {
          ctx := ctx1
          steps := steps.push (none, .stack (.temptingOfferCopySpell (.target slotIdx)))
          idx := idx + 4
        }

  -- 2a0a0b2. `Benthic Anomaly`:
  if sLow == "for each opponent, choose a creature that player controls" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "create a token that's a copy of one of those creatures, except its power is equal to the total power of those creatures, its toughness is equal to the total toughness of those creatures, and it's a colorless eldrazi creature" then
        return some {
          st with
          steps := steps.push (none, .create .benthicAnomalyCopy)
          idx := idx + 2
        }

  -- 2a0a0b3. `Selective Obliteration`:
  if sLow == "each player chooses a color" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "then exile each permanent unless it's colorless or it's only the color its controller chose" ||
          s1Low == "exile each permanent unless it's colorless or it's only the color its controller chose" then
        return some {
          st with
          steps := steps.push (none, .player .selectiveObliteration)
          idx := idx + 2
        }

  -- 2a0a0b4. `Ulalek, Fused Atrocity`:
  if sLow == "you may pay {c}{c}" then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1Low == "if you do, copy all spells you control, then copy all other activated and triggered abilities you control" &&
          s2Low == "you may choose new targets for the copies" then
        let ccCost := CostSpec.ofItem (.mana { symbols := #[.colorless, .colorless] })
        return some {
          st with
          steps := steps.push (none, .optional .you (some ccCost) (.stack .copyAllSpellsThenOtherAbilities) .noop)
          idx := idx + 3
        }
  if sLow == "copy all spells you control, then copy all other activated and triggered abilities you control" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "you may choose new targets for the copies" then
        return some {
          st with
          steps := steps.push (none, .stack .copyAllSpellsThenOtherAbilities)
          idx := idx + 2
        }

  -- 2a0a0b5. `Ugin, the Ineffable` (+1):
  if sLow == "exile the top card of your library face down and look at it" then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1Low == "create a 2/2 colorless spirit creature token" &&
          (s2Low.startsWith "when " || s2Low.startsWith "whenever ") &&
          (s2Low.contains "leaves the battlefield" || s2Low.contains "leave the battlefield") &&
          s2Low.contains ", put " &&
          s2Low.endsWith " into your hand" then
        let (vEx, ctx1) := ctx.allocVar
        let (vTok, ctx2) := ctx1.allocVar
        let spiritSpec : TokenSpec := .custom {
          name? := some "Spirit"
          colors := ColorSet.empty
          types := #[.creature]
          subtypes := #[.spirit]
          power? := some (.const 2)
          toughness? := some (.const 2)
          abilities := #[]
        }
        let exStep : Instruction :=
          .moveZone (.topOfLibrary .you (.const 1)) .exile .exile { enterFaceDown := true, controllerMayLookAt := true }
        let tokStep : Instruction :=
          .create (.tokens .you (.const 1) spiritSpec {})
        let delStep : Instruction :=
          .installEffect (.createDelayedTrigger {
            pattern := .permanentLeaves (.sameAs (.stepVar vTok))
            duration := .indefinite
            effect := { body := .moveZone (.stepObjects vEx) (.hand .controller) .put {} }
            oneShot := true
          })
        return some {
          ctx := ctx2
          steps := steps.push (some vEx, exStep) |>.push (some vTok, tokStep) |>.push (none, delStep)
          idx := idx + 3
        }

  -- 2a0a0b6. `Exterminator Magmarch` (post-intervening-if body; intervening `if` is parsed in `TriggerGrammar`):
  if sLow == "choose one of those permanents" ||
      sLow == "choose a nonland permanent another opponent controls that spell could target" then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause (sents[idx + 2]'(by omega)))
      if (s1Low == "copy that spell" || s1Low == "copy that object" || s1Low == "copy it") &&
          s2Low.startsWith "the copy targets " then
        let (vCh, ctx1) := ctx.allocVar
        let pool : ObjectExpr :=
          .inZones .battlefield (.all #[.not (.hasType .land), .couldBeTargetedByTriggerSpell true])
        let body : Instruction :=
          .bind vCh (.player (.chooseObjects .you pool (.exact (.const 1))))
            (.stack (.copyStackObject .triggerSubject (.const 1) false (fixedTarget? := some (.stepObjects vCh))))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 2a0a0b7. `Suffer the Past` (2 target slots: target player + X target cards from that player's graveyard; single life-loss & life-gain events):
  if sLow == "exile x target cards from target player's graveyard" then
    let mkSuffer (c0 : DiscourseCtx) (stSteps : Array (Option VarId × Instruction)) (nextIdx : Nat) : EffectLoopState :=
      let (slotP, c1) := c0.pushTargetSlot { domain := .player .any }
      let (slotC, c2) := c1.pushTargetSlot {
        count := .exactX
        domain := .object { zones := #[.graveyard], owner := .ofPlayer (.target slotP) } (.isKind .card)
      }
      let (vEx, c3) := c2.allocVar
      {
        ctx := { c3 with lastPlayer? := some (.target slotP), lastSubject? := some (.target slotC) }
        steps := stSteps.push (some vEx, .moveZone (.target slotC) .exile .exile {})
          |>.push (none, .life (.lose (.target slotP) (.stepMetric .movedCount vEx)))
          |>.push (none, .life (.gain .you (.stepMetric .movedCount vEx)))
        idx := nextIdx
      }
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "for each card exiled this way, that player loses 1 life and you gain 1 life" then
        return some (mkSuffer ctx steps (idx + 2))
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause (sents[idx + 2]'(by omega)))
      if (s1Low == "that player loses life equal to the number of cards moved this way" ||
          s1Low == "target player loses life equal to the number of cards moved this way") &&
          s2Low == "you gain life equal to the number of cards moved this way" then
        return some (mkSuffer ctx steps (idx + 3))

  -- 2a0a0c0. `Kraul Harpooner`: `"Choose up to one target creature you don't control with flying. This creature gets +X/+0 until end of turn, where X is <val>, then you may have this creature fight that creature."`
  if let some tgtStr := sl.dropPrefixLow? "choose " then
    let tgtLow := lower tgtStr
    if tgtLow.startsWith "up to one target " then
      if h1 : idx + 1 < sents.size then
        let s1 := cleanClause sents[idx + 1]
        if let some (ptClause, fightClause) := splitFirstUnquotedCI? s1 ", then you may have this creature fight that creature" then
          if fightClause.trimAscii.isEmpty then
            if let some slot := parseTargetSlot tgtStr then
              if let some (ptI, _, ctxPt) := parseSingleClause qp ctx ptClause then
                let (slotIdx, ctx1) := ctxPt.pushTargetSlot slot
                return some {
                  ctx := { ctx1 with lastSubject? := some (.target slotIdx) }
                  steps := steps.push (none, ptI) |>.push (none, .optional .you none (.damage (.fight .this (.target slotIdx) false)) .noop)
                  idx := idx + 2
                }

  -- 2a0a0c. Single-slot target introducer (`Swallowed by Leviathan`: `"Choose target spell."`,
  -- `Ghost of Ramirez DePietro`: `"Choose up to one target card in a graveyard ..."`,
  -- `Wreck Hunter`: `"Choose target player."`).
  if let some tgtStr := sl.dropPrefixLow? "choose " then
    let tgtLow := lower tgtStr
    if (tgtLow.startsWith "target " || tgtLow.startsWith "up to one target card in a graveyard") &&
        !tgtLow.contains " and " && idx + 1 < sents.size then
      if let some slot := parseTargetSlot tgtStr then
        let (slotIdx, ctx1) := ctx.pushTargetSlot slot
        let ctx2 := match slot.domain with
          | .player _ => { ctx1 with lastPlayer? := some (.target slotIdx) }
          | _ => { ctx1 with lastSubject? := some (.target slotIdx) }
        return some { st with ctx := ctx2, idx := idx + 1 }

  -- 2a0a0c0a. `Portal Manipulator`: `"Choose target player and any number of target attacking creatures their opponents control. Those creatures are now attacking that player."`
  if sLow.startsWith "choose target player and any number of target attacking creatures " then
    if h1 : idx + 1 < sents.size then
      if lower (cleanClause sents[idx + 1]) == "those creatures are now attacking that player" then
        let (slotP, ctx1) := ctx.pushTargetSlot { domain := .player .any }
        let (slotA, ctx2) := ctx1.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .combatRole .attacking,
            .controlledBy { relation := .anyPlayer, pred := .isOpponentOf (.target slotP) }])
          count := .anyNumber
        }
        return some {
          ctx := { ctx2 with lastPlayer? := some (.target slotP), lastSubject? := some (.target slotA) }
          steps := steps.push (none, .permanent (.setAttackTarget (.target slotA) (.target slotP)))
          idx := idx + 2
        }

  -- 2a0a0c0b. `Amzu, Swarm's Hunger`: `"you may create <tok>, then put a number of <kind> counters on it equal to <val>"`
  if let some createTail := sl.dropPrefixLow? "you may create " then
    if let some (tokPart0, putTail) := splitFirstUnquotedCI? createTail ", then put a number of " then
      if let some (ctrHead, valStr) := splitFirstUnquotedCI? putTail " on it equal to " then
        let kindCore := ((dropSuffixCI? ctrHead " counters").orElse fun _ => dropSuffixCI? ctrHead " counter") |>.getD ctrHead
        let kWords := (splitWordsRaw kindCore).toList.map lower
        let tokPart := ((dropPrefixCI? tokPart0 "an ").orElse fun _ => dropPrefixCI? tokPart0 "a ") |>.getD tokPart0
        match parseTokenDesc? qp ctx tokPart parseObjWithCtx, CounterKind.ofPrefix kWords, parseValueWithCtx ctx valStr with
        | some (spec, mods, ctx1), some (kind, consumed), some val =>
          if consumed == kWords.length then
            let (vTok, ctx2) := ctx1.allocVar
            let body : Instruction :=
              .optional .you none
                (.bind vTok (.create (.tokens .you (.const 1) spec mods))
                  (.permanent (.modifyCounters (.put kind val) (.stepObjects vTok)))) .noop
            return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 1 }
        | _, _, _ => pure ()

  -- 2a0a0c0c. `Firespout`: `"<self> deals <N1> damage to <objs1> if <cond1> and <N2> damage to <objs2> if <cond2>"`
  if let some (srcStr, dealsTail) := sl.splitFirstLow? " deals " then
    let srcNorm := replaceCardNameOutsideQuotes srcStr cardName "this spell"
    if isSelfObjectPhrase srcNorm then
      if let some (br1, br2) := splitFirstUnquotedCI? dealsTail " and " then
        let parseDmgIfBranch (cIn : DiscourseCtx) (b : String) : Option ((Condition × RecipientExpr × ValueExpr) × DiscourseCtx) := do
          let (amtStr, rest1) ← splitFirstUnquotedCI? b " damage to "
          let (objsStr, condStr) ← splitFirstUnquotedCI? rest1 " if "
          let amt ← parseCountVal? amtStr
          let (objs, cOut) ←
            match dropPrefixCI? objsStr "each " with
            | some eachCore => (parseNounPhrase eachCore).map fun np => (.inZones np.filter.zones np.filter.pred, cIn)
            | none => parseObjWithCtx cIn objsStr
          let cond ← parseInstrCondition? condStr cardName (some cOut)
          return ((cond, .objects objs, amt), cOut)
        match parseDmgIfBranch ctx br1 with
        | some (b1, ctx1) =>
          match parseDmgIfBranch ctx1 br2 with
          | some (b2, ctx2) =>
            return some {
              ctx := ctx2
              steps := steps.push (none, .damage (.dealConditional .this #[b1, b2]))
              idx := idx + 1
            }
          | none => pure ()
        | none => pure ()

  -- 2a0a0c0d. `Discovery // Dispersal` (`Dispersal`):
  -- `"Each opponent returns <np> they control with the greatest mana value among permanents they control to its owner's hand[, then discards a card]"`
  if let some retRest := sl.dropPrefixLow? "each opponent returns " then
    let (retCore, alsoDiscard) : String × Bool :=
      match dropSuffixCI? retRest ", then discards a card" with
      | some pre => (pre, true)
      | none => (retRest, false)
    if let some npStr := dropSuffixCI? retCore " they control with the greatest mana value among permanents they control to its owner's hand" then
      if let some np := parseNounPhrase npStr then
        let (vP, ctx1) := ctx.allocLoopVar
        let ctrlPred := ObjectPred.controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers vP) }
        let fullPred := ObjectPred.andAll #[np.filter.pred, ctrlPred]
        let retI : Instruction :=
          .forEach (.eachPlayer .opponent) vP
            (.moveZone (.inZones .battlefield fullPred) (.hand .owner) .returnToHand
              { choice? := some { chooser := .player (.stepPlayers vP), count := .exact (.const 1), extremeMetric? := some (true, .stat .manaValue) } })
        if alsoDiscard then
          let (vD, ctx2) := ctx1.allocVar
          let discI : Instruction :=
            .forEach (.eachPlayer .opponent) vD
              (.moveZone (.inZones (.handOf (.stepPlayers vD)) .anyObject) .graveyard .discard
                { choice? := some { chooser := .player (.stepPlayers vD), count := .exact (.const 1) } })
          return some { ctx := ctx2, steps := steps.push (none, retI) |>.push (none, discI), idx := idx + 1 }
        else
          return some { ctx := ctx1, steps := steps.push (none, retI), idx := idx + 1 }

  -- 2a0a0c0e. `Duskmantle Seer`:
  -- `"Each player reveals the top card of their library, loses life equal to that card's mana value, then puts it into their hand"`
  if sLow == "each player reveals the top card of their library, loses life equal to that card's mana value, then puts it into their hand" then
    let (vP, ctx1) := ctx.allocLoopVar
    let (vTop, ctx2) := ctx1.allocVar
    let body : Instruction :=
      .forEach (.eachPlayer .any) vP
        (.bind vTop (.player (.reveal (.stepPlayers vP) (.topOfLibrary (.stepPlayers vP) (.const 1))))
          (.seq #[
            .life (.lose (.stepPlayers vP) (.objectStat .manaValue (.stepObjects vTop))),
            .moveZone (.stepObjects vTop) (.hand .owner) .put {}
          ]))
    return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 1 }

  -- 2a0a0c0f. `Rakdos, the Showstopper`:
  -- `"Flip a coin for each <np>. Destroy each creature whose coin comes up tails/heads."`
  if let some flipRest := sl.dropPrefixLow? "flip a coin for each " then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      let keepHeads? : Option Bool :=
        if s1Low == "destroy each creature whose coin comes up tails" then some false
        else if s1Low == "destroy each creature whose coin comes up heads" then some true
        else none
      if let some keepHeads := keepHeads? then
        if let some np := parseNounPhrase flipRest then
          let (vCoin, ctx1) := ctx.allocVar
          let body : Instruction :=
            .bind vCoin (.player (.flipCoinForEach (.inZones .battlefield np.filter.pred) keepHeads))
              (.moveZone (.stepObjects vCoin) .graveyard .destroy {})
          return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 2a0a0c1. `Fall of the First Civilization` Ch III / `Divine Reckoning`:
  -- `"Each player chooses <N> <noun> they control. Destroy all other <noun>."` / `"Destroy the rest."`
  if let some restCh := sl.dropPrefixLow? "each player chooses " then
    if let some keepStr := dropSuffixCI? restCh " they control" then
      if h1 : idx + 1 < sents.size then
        let s1Low := lower (cleanClause sents[idx + 1])
        if s1Low.startsWith "destroy all other " || s1Low == "destroy the rest" then
          let ws := splitWordsRaw keepStr
          if hws : ws.size >= 2 then
            let w0 := ws[0]'(by omega)
            let n? :=
              if lower w0 == "a" || lower w0 == "an" then some 1
              else parseNatWord? w0
            if let some n := n? then
              let nounStr := String.intercalate " " (ws.extract 1 ws.size).toList
              if let some np := parseNounPhrase nounStr then
                let destF? : Option ObjectPred :=
                  match dropPrefixCI? (cleanClause sents[idx + 1]) "destroy all other " with
                  | some destNoun =>
                    let dnLow := lower (cleanClause destNoun)
                    if dnLow == "permanents" || dnLow == "permanent" then
                      if np.filter.pred == .anyObject then none else some .anyObject
                    else
                      match parseNounPhrase destNoun with
                      | some np2 => if np2.filter.pred == np.filter.pred then none else some np2.filter.pred
                      | none => none
                  | none => none
                return some {
                  st with
                  steps := steps.push (none, .player (.chooseUpToThenSacrificeRest np.filter.pred n true destF?))
                  idx := idx + 2
                }

  -- 2a0a0c1b. `Become Anonymous` / `Expose the Culprit`:
  -- `"Exile <obj>[ and the top <N> cards of your library] in a face-down pile, shuffle that pile, then cloak those cards/them[. They enter tapped.]"`
  if let some exRest := sl.dropPrefixLow? "exile " then
    let pileSplit? :=
      (splitFirstUnquotedCI? exRest " in a face-down pile, shuffle that pile, then cloak those cards").orElse
        fun _ => splitFirstUnquotedCI? exRest " in a face-down pile, shuffle that pile, then cloak them"
    if let some (objAndTop, _) := pileSplit? then
      if let some (objStr, topTail) := splitFirstUnquotedCI? objAndTop " and the top " then
        let cntStr? : Option String :=
          (dropSuffixCI? topTail " cards of your library").orElse fun _ =>
          (dropSuffixCI? topTail " card of your library").orElse fun _ =>
          if lower topTail == "card of your library" then some "1" else none
        if let some cntStr := cntStr? then
          match parseObjWithCtx ctx objStr, parseCountVal? cntStr with
          | some (obj, ctx1), some topCnt =>
            let enterTapped :=
              if h1 : idx + 1 < sents.size then
                lower (cleanClause sents[idx + 1]) == "they enter tapped"
              else false
            return some {
              ctx := ctx1
              steps := steps.push (none, .player (.exileAndCloakPile obj topCnt enterTapped))
              idx := idx + (if enterTapped then 2 else 1)
            }
          | _, _ => pure ()
      else
        let objRaw := (dropPrefixCI? objAndTop "any number of ").getD objAndTop
        if let some (obj, ctx1) := parseObjWithCtx ctx objRaw then
          let enterTapped :=
            if h1 : idx + 1 < sents.size then
              lower (cleanClause sents[idx + 1]) == "they enter tapped"
            else false
          return some {
            ctx := ctx1
            steps := steps.push (none, .player (.exileAndCloakPile obj (.const 0) enterTapped))
            idx := idx + (if enterTapped then 2 else 1)
          }

  -- 2a0a0c1c. `Apple of Eden, Isu Relic` (Gatherer & canonical RT):
  -- `"Look at target opponent's hand and exile those cards face down. You may play those cards this turn, and mana of any type can be spent to cast them. Until end of turn, whenever you play a land or cast a spell this way, its owner draws a card. At the beginning of the next end step, return the exiled cards to their owner's hand."`
  if sLow == "look at target opponent's hand and exile those cards face down" ||
      sLow == "exile all cards from target opponent's hand face down" ||
      sLow == "target opponent exiles their hand face down" then
    if h3 : idx + 3 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3Low := lower (cleanClause sents[idx + 3])
      if (s1Low == "you may play those cards this turn, and mana of any type can be spent to cast them" ||
          s1Low == "you may play those cards until end of turn, and mana of any type can be spent to cast them" ||
          s1Low == "you may look at and play those cards until end of turn, and mana of any type can be spent to cast them") &&
          s2Low == "until end of turn, whenever you play a land or cast a spell this way, its owner draws a card" &&
          (s3Low == "at the beginning of the next end step, return the exiled cards to their owner's hand" ||
           s3Low == "at the beginning of the next end step, return those cards to its owner's hand" ||
           s3Low == "at the beginning of the next end step, return those cards to their owner's hand" ||
           s3Low == "at the beginning of the next end step, return those objects to its owner's hand" ||
           s3Low == "at the beginning of the next end step, return those objects to their owner's hand") then
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
        let (vEx, ctx2) := ctx1.allocVar
        let perm : GrantPlayPermSpec := {
          duration := .untilEndOfTurn
          landsAllowed := true
          anyManaColor := true
          mayLookAt := true
          ownerDrawsOnPlay := true
        }
        let exI : Instruction :=
          .moveZone (.inZones (.handOf (.target slotIdx)) .anyObject) .exile .exile
            { enterFaceDown := true, grantPlayPerm? := some perm }
        let retDt : DelayedTriggerSpec := {
          pattern := .stepEachEndStep
          duration := .untilEndOfTurn
          oneShot := true
          effect := { body := .moveZone (.stepObjects vEx) (.hand .owner) .returnToHand {} }
        }
        return some {
          ctx := { ctx2 with lastPlayer? := some (.target slotIdx) }
          steps := steps.push (some vEx, exI) |>.push (none, .installEffect (.createDelayedTrigger retDt))
          idx := idx + 4
        }

  -- 2a0a0c2. `Druid of Purification` / `Sadistic Shell Game`:
  -- `"Starting with you / the next opponent in turn order, each player [may] choose(s) <pred> you don't control. Destroy each permanent chosen this way / the chosen creatures."`
  let druidStart? : Option (String × Bool) :=
    (sl.dropPrefixLow? "starting with you, each player may choose ").map (·, false)
    |>.orElse fun _ => (sl.dropPrefixLow? "starting with the next opponent in turn order, each player chooses ").map (·, true)
    |>.orElse fun _ => (sl.dropPrefixLow? "starting with the next opponent in turn order, each player may choose ").map (·, true)
  if let some (restD, startWithNextOpp) := druidStart? then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "destroy each permanent chosen this way" || s1 == "destroy those permanents" ||
          s1 == "destroy the chosen creatures" || s1 == "destroy the chosen permanents" then
        if let some predPart0 := dropSuffixCI? restD " you don't control" then
          let (maxC, predRaw) : Nat × String :=
            match dropPrefixCI? predPart0 "up to " with
            | some upRest =>
              let ws := splitWordsRaw upRest
              if hws : ws.size ≥ 2 then
                match parseNatWord? ws[0] with
                | some n => (n, String.intercalate " " (ws.extract 1 ws.size).toList)
                | none => (1, predPart0)
              else (1, predPart0)
            | none => (1, predPart0)
          if let some np := parseNounPhrase predRaw then
            return some {
              st with
              steps := steps.push (none, .player (.eachPlayerChoosesThenExile np.filter.pred maxC true startWithNextOpp))
              idx := idx + 2
            }

  -- 2a0a0d. `Stolen Uniform`: `"Choose target creature you control and target Equipment. Gain control of that Equipment until end of turn. Attach it to the chosen creature. When you lose control of that Equipment this turn, if it's attached to a creature you control, unattach it."`
  if sLow == "choose target creature you control and target equipment" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause sents[idx + 3])
      if s1.startsWith "gain control of that equipment until end of turn" &&
          s2 == "attach it to the chosen creature" &&
          s3.startsWith "when you lose control of that equipment this turn" then
        let (s0Idx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you]) }
        let (s1Idx, ctx2) := ctx1.pushTargetSlot { domain := .object .battlefield (.hasSubtype (.literal .equipment)) }
        let gainI : Instruction := .installEffect (.applyContinuous .untilEndOfTurn (.target s1Idx) (.gainControl .you))
        let attI : Instruction := .permanent (.attach (.target s1Idx) (.target s0Idx))
        let unattDt : DelayedTriggerSpec := {
          pattern := .controlLost (.sameAs (.target s1Idx)) .you none
          duration := .untilEndOfTurn
          oneShot := true
          interveningIf? := some (.exists (.filter .triggerSubject (.attachedTo (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])))))
          effect := { body := .permanent (.unattach .triggerSubject) }
        }
        return some {
          ctx := { ctx2 with lastSubject? := some (.target s1Idx) }
          steps := steps.push (none, gainI) |>.push (none, attI) |>.push (none, .installEffect (.createDelayedTrigger unattDt))
          idx := idx + 4
        }

  -- 2a0a0. `Sword of Hearth and Home`: exile <target>, then search <lib>. Put both cards <dest>, then shuffle (Gatherer & canonical)
  if let some (exPart, searchPart) := sl.splitFirstLow? ", then search " then
    if (lower exPart).startsWith "exile " then
      if h1 : idx + 1 < sents.size then
        let s1 := cleanClause sents[idx + 1]
        if let some bothRest := dropPrefixCI? s1 "put both cards " then
          let (destRaw, shuf) :=
            match dropSuffixCI? bothRest ", then shuffle" with
            | some a => (a, true)
            | none => (bothRest, false)
          if let some (exI, _, ctx1) := parseSingleClause qp ctx exPart then
            let (vEx, ctx2) := ctx1.allocVar
            if let some (.player (.searchLibrary sp0), _, ctx3) := parseSearchLibrarySeq? ctx2 #["search " ++ searchPart] 0 then
              if let some (dest, mods, ctx4) := parseDestZoneWithMods? ctx3 destRaw then
                let sp : SearchLibrarySpec := { sp0 with dest, mods, shuffle := shuf, alsoPutToDest? := some (.stepObjects vEx) }
                return some {
                  ctx := ctx4
                  steps := steps.push (some vEx, exI) |>.push (none, .player (.searchLibrary sp))
                  idx := idx + 2
                }
  if sl.startsWithLow "search " then
    if let some vEx := ctx.lastActionVar? then
      if h1 : idx + 1 < sents.size then
        let s1 := cleanClause sents[idx + 1]
        if let some bothRest := dropPrefixCI? s1 "put both cards " then
          let (destRaw, shuf) :=
            match dropSuffixCI? bothRest ", then shuffle" with
            | some a => (a, true)
            | none => (bothRest, false)
          if let some (.player (.searchLibrary sp0), _, ctx1) := parseSearchLibrarySeq? ctx #[sent] 0 then
            if let some (dest, mods, ctx2) := parseDestZoneWithMods? ctx1 destRaw then
              let sp : SearchLibrarySpec := { sp0 with dest, mods, shuffle := shuf, alsoPutToDest? := some (.stepObjects vEx) }
              return some {
                ctx := ctx2
                steps := steps.push (none, .player (.searchLibrary sp))
                idx := idx + 2
              }

  if sLow == "prevent all damage that would be dealt to you and planeswalkers you control this turn by sources you don't control" ||
      sLow == "prevent all damage that would be dealt to you and planeswalkers you control by sources you don't control" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1.startsWith "if damage from a creature source is prevented this way" &&
          s2.startsWith "if damage from a noncreature source is prevented this way" then
        let notYou := ObjectPred.not (.controlledBy .you)
        let pwYou : ObjectFilter := { zones := .battlefield, pred := .all #[.hasType .planeswalker, .controlledBy .you] }
        let repl : StaticReplacementSpec := .all #[
          .preventDamageToPlayer .you none false (some notYou) none true none,
          .preventDamage (.matching pwYou) none (some notYou) false none none true
        ]
        return some { st with steps := steps.push (none, .installEffect (.applyReplacement .untilEndOfTurn repl)), idx := idx + 3 }

  -- 2a0a1. `Winds of Change`: per-player shuffle hand into library, then draw that many cards
  if sLow == "each player shuffles the cards from their hand into their library, then draws that many cards" then
    let (vP, ctx1) := ctx.allocLoopVar
    let (vM, ctx2) := ctx1.allocVar
    let body : Instruction :=
      .bind vM
        (.moveZone (.inZones (.handOf (.stepPlayers vP)) .anyObject) (.library .owner .shuffledIn false) .shuffleIntoLibrary {})
        (.player (.drawCards (.stepPlayers vP) (.stepMetric .movedCount vM)))
    return some { ctx := ctx2, steps := steps.push (none, .forEach (.eachPlayer .any) vP body), idx := idx + 1 }
  if sLow == "for each a player, shuffle card in that player's hand into its owner's library" ||
      sLow == "for each player, shuffle card in that player's hand into its owner's library" ||
      sLow == "for each a player, that player shuffles their hand into their library" ||
      sLow == "for each player, that player shuffles their hand into their library" then
    if h1 : idx + 1 < sents.size then
      if lower (cleanClause sents[idx + 1]) == "that player draws the number of cards moved this way cards" then
        let (vP, ctx1) := ctx.allocLoopVar
        let (vM, ctx2) := ctx1.allocVar
        let body : Instruction :=
          .bind vM
            (.moveZone (.inZones (.handOf (.stepPlayers vP)) .anyObject) (.library .owner .shuffledIn false) .shuffleIntoLibrary {})
            (.player (.drawCards (.stepPlayers vP) (.stepMetric .movedCount vM)))
        return some { ctx := ctx2, steps := steps.push (none, .forEach (.eachPlayer .any) vP body), idx := idx + 2 }

  -- 2a0a1a. `Turtles in Time`: each player may shuffle hand + graveyard into library, then each player who does draws 7
  if sLow == "each player may shuffle their hand and graveyard into their library, then each player who does draws seven cards" then
    let (vP, ctx1) := ctx.allocLoopVar
    let body : Instruction :=
      .optional (.stepPlayers vP) none
        (.seq #[
          .moveZone (.inZones { zones := #[.hand, .graveyard], owner := .ofPlayer (.stepPlayers vP) } .anyObject)
            (.library .owner .shuffledIn false) .shuffleIntoLibrary {},
          .player (.drawCards (.stepPlayers vP) (.const 7))
        ]) .noop
    return some { ctx := ctx1, steps := steps.push (none, .forEach (.eachPlayer .any) vP body), idx := idx + 1 }

  -- 2a0a1b. `Pox Plague`: each player loses half life, then discards half hand, then sacrifices half permanents (rounded down each time)
  if sLow == "each player loses half their life, then discards half the cards in their hand, then sacrifices half the permanents they control of their choice" then
    let roundDownNext :=
      (sents[idx + 1]?.map (fun s => lower (cleanClause s) == "round down each time")).getD false
    let (v1, ctx1) := ctx.allocLoopVar
    let (v2, ctx2) := ctx1.allocLoopVar
    let (v3, ctx3) := ctx2.allocLoopVar
    let p1 : PlayerExpr := .stepPlayers v1
    let p2 : PlayerExpr := .stepPlayers v2
    let p3 : PlayerExpr := .stepPlayers v3
    let loseI : Instruction :=
      .forEach (.eachPlayer .any) v1 (.life (.lose p1 (.binary .divFloor (.playerMetric .life p1) (.const 2))))
    let discI : Instruction :=
      .forEach (.eachPlayer .any true) v2
        (.moveZone (.inZones (.handOf p2) .anyObject) .graveyard .discard
          { choice? := some { chooser := .player p2, count := .exact (.binary .divFloor (.playerMetric .handSize p2) (.const 2)) } })
    let permPool : ObjectExpr := .inZones .battlefield (.controlledBy { relation := .anyPlayer, pred := .matchesExpr p3 })
    let sacI : Instruction :=
      .forEach (.eachPlayer .any true) v3
        (.moveZone permPool .graveyard .sacrifice
          { choice? := some { chooser := .player p3, count := .exact (.binary .divFloor (.aggregate .count .one permPool) (.const 2)) } })
    return some {
      ctx := ctx3
      steps := steps.push (none, loseI) |>.push (none, discI) |>.push (none, sacI)
      idx := idx + (if roundDownNext then 2 else 1)
    }

  -- 2a0a1c. `Smallpox`: each player loses 1 life, discards a card, sacrifices a creature of their choice, then sacrifices a land of their choice
  if sLow == "each player loses 1 life, discards a card, sacrifices a creature of their choice, then sacrifices a land of their choice" then
    let (v1, ctx1) := ctx.allocLoopVar
    let (v2, ctx2) := ctx1.allocLoopVar
    let (v3, ctx3) := ctx2.allocLoopVar
    let (v4, ctx4) := ctx3.allocLoopVar
    let p1 : PlayerExpr := .stepPlayers v1
    let p2 : PlayerExpr := .stepPlayers v2
    let p3 : PlayerExpr := .stepPlayers v3
    let p4 : PlayerExpr := .stepPlayers v4
    let loseI : Instruction := .forEach (.eachPlayer .any true) v1 (.life (.lose p1 (.const 1)))
    let discI : Instruction :=
      .forEach (.eachPlayer .any true) v2
        (.moveZone (.inZones (.handOf p2) .anyObject) .graveyard .discard
          { choice? := some { chooser := .player p2, count := .exact (.const 1) } })
    let creaPool : ObjectExpr :=
      .inZones .battlefield (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr p3 }])
    let sacCreaI : Instruction :=
      .forEach (.eachPlayer .any true) v3
        (.moveZone creaPool .graveyard .sacrifice
          { choice? := some { chooser := .player p3, count := .exact (.const 1) } })
    let landPool : ObjectExpr :=
      .inZones .battlefield (.all #[.hasType .land, .controlledBy { relation := .anyPlayer, pred := .matchesExpr p4 }])
    let sacLandI : Instruction :=
      .forEach (.eachPlayer .any true) v4
        (.moveZone landPool .graveyard .sacrifice
          { choice? := some { chooser := .player p4, count := .exact (.const 1) } })
    return some {
      ctx := ctx4
      steps := steps.push (none, loseI) |>.push (none, discI) |>.push (none, sacCreaI) |>.push (none, sacLandI)
      idx := idx + 1
    }

  -- 2a0a1d. `Living End`: simultaneous exile graveyard creatures -> sacrifice all creatures -> return exiled cards
  if sLow == "each player exiles all creature cards from their graveyard, then sacrifices all creatures they control, then puts all cards they exiled this way onto the battlefield" then
    let (vEx, ctx1) := ctx.allocVar
    let exStep : Instruction :=
      .moveZone (.inZones { zones := #[.graveyard], owner := .any } (.hasType .creature)) .exile .exile {}
    let sacStep : Instruction :=
      .moveZone (.inZones .battlefield (.hasType .creature)) .graveyard .sacrifice {}
    let retStep : Instruction :=
      .moveZone (.stepObjects vEx) (.battlefield .owner) .put {}
    return some {
      ctx := ctx1
      steps := steps.push (none, .bind vEx exStep (.seq #[sacStep, retStep]))
      idx := idx + 1
    }

  -- 2a0a1e. `Winnowing`: choose a creature each player controls, sacrifice all other creatures not sharing a creature type
  if sLow == "for each player, you choose a creature that player controls" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "then each player sacrifices all other creatures they control that don't share a creature type with the chosen creature they control" then
        return some { st with steps := steps.push (none, .player (.chooseOnePerPlayerThenSacrificeUnshared .you (.hasType .creature))), idx := idx + 2 }

  -- 2a0a1f. `Goliath Daydreamer` / `River Song's Diary`: exile spell with optional counter/link instead of putting it into graveyard as it resolves
  if let some exRest := sl.dropPrefixLow? "exile " then
    let resSplit? : Option (String × Bool) :=
      ((splitFirstUnquotedCI? exRest " instead of putting it into your graveyard as it resolves").map fun (a, _) => (a, false))
      |>.orElse fun _ => ((splitFirstUnquotedCI? exRest " instead of putting it into its owner's graveyard as it resolves").map fun (a, _) => (a, false))
      |>.orElse fun _ => ((splitFirstUnquotedCI? exRest " instead of putting it into a graveyard as it resolves").map fun (a, _) => (a, true))
    if let some (lhsRes0, genericGyLink) := resSplit? then
      let (lhsRes, explicitLink) :=
        match dropSuffixCI? lhsRes0 " linked to this permanent" with
        | some pre => (pre, true)
        | none => (lhsRes0, false)
      let linkToSrc := genericGyLink || explicitLink
      let (objStr, ctrKind?) : String × Option CounterKind :=
        match splitFirstUnquotedCI? lhsRes " with " with
        | some (oPart, ctrTail) =>
          let ctrCore := (dropSuffixCI? ctrTail " on it").getD ctrTail
          match parseCounterSpec? ctrCore with
          | some (k, _) => (oPart, some k)
          | none => (lhsRes, none)
        | none => (lhsRes, none)
      let obj? : Option ObjectExpr :=
        let ol := lower objStr
        if ol == "that card" || ol == "that spell" || ol == "that permanent" || ol == "it" then some .triggerSubject
        else (parseObjWithCtx ctx objStr).map Prod.fst
      if let some obj := obj? then
        return some { st with steps := steps.push (none, .installEffect (.applyReplacement .untilEndOfTurn (.exileSpellOnResolve obj ctrKind? false 1 false linkToSrc))), idx := idx + 1 }

  -- 2a0a1g. `Spinerock Tyrant`: `"You may copy it. If you do, those spells gain <kws>. You may choose new targets for the copy."`
  if sLow == "you may copy it" || sLow == "you may copy that spell" then
    if h2 : idx + 2 < sents.size then
      let s1 := cleanClause (sents[idx + 1]'(by omega))
      let s2Low := lower (cleanClause sents[idx + 2])
      if s2Low == "you may choose new targets for the copy" then
        let kwRest? :=
          (dropPrefixCI? s1 "if you do, those spells gain ").orElse fun _ =>
          dropPrefixCI? s1 "those spells gain "
        if let some kwRest := kwRest? then
          if let some kws := parseKeywordList? kwRest then
            if !kws.isEmpty then
              return some { st with
                steps := steps.push (none, .optional .you none
                  (.stack (.copyStackObject .triggerSubject (.const 1) true none false false none none false kws)) .noop)
                idx := idx + 3
              }

  -- 2a0a1g1. `Parker Luck`: `"Two target players each reveal the top card of their library. They each lose life equal to the mana value of the card revealed by the other player. Then they each put the card they revealed into their hand."`
  if let some whoPart := sl.dropSuffixLow? " each reveal the top card of their library" then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause sents[idx + 2])
      if s1Low == "they each lose life equal to the mana value of the card revealed by the other player" &&
          s2Low == "then they each put the card they revealed into their hand" then
        if let some slot := parseTargetSlot whoPart then
          let (tIdx, ctx1) := ctx.pushTargetSlot slot
          return some {
            ctx := ctx1
            steps := steps.push (none, .player (.mutualTopCardRevealLifeLoss (.target tIdx)))
            idx := idx + 3
          }

  -- 2a0a1g1b. `Trial of Agony`: `"Choose two target creatures controlled by the same opponent. That player chooses one of those creatures. <self> deals <N> damage to that creature, and the other can't block this turn."`
  if sLow == "choose two target creatures controlled by the same opponent" ||
      sLow == "choose two target creatures an opponent controls controlled by the same player" then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Norm := cleanClause (replaceCardNameOutsideQuotes sents[idx + 2] cardName "this permanent")
      let s2Sl := LowerSlice.of s2Norm
      if s1Low == "that player chooses one of those creatures" then
        if let some (preBlock, _) := s2Sl.splitFirstLow? " damage to that creature, and the other can't block this turn" then
          if let some amtStr := (LowerSlice.of preBlock).splitFirstLow? " deals " |>.map Prod.snd then
            if let some amt := parseValueWithCtx ctx amtStr then
              let (_, ctx1) := ctx.pushTargetSlot {
                domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .opponent])
                count := .exact 2
                groupConstraint? := some .sameController
              }
              return some {
                ctx := ctx1
                steps := steps.push (none, .player (.opponentPicksOneOfTwoTargets amt))
                idx := idx + 3
              }

  -- 2a0a1g1c. `Hauntwoods Shrieker`: `"Reveal target face-down permanent. If it's a creature card, you may turn it face up."`
  if let some revObjStr := sl.dropPrefixLow? "reveal " then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "if it's a creature card, you may turn it face up" ||
          s1Low == "if it is a creature card, you may turn it face up" ||
          s1Low == "you may turn it face up" then
        if let some (obj, ctx1) := parseObjWithCtx ctx revObjStr then
          let creaOnly := s1Low.contains "creature card"
          return some {
            ctx := ctx1
            steps := steps.push (none, .permanent (.revealAndMayTurnFaceUp obj creaOnly))
            idx := idx + 2
          }

  -- 2a0a1g1d. `Osseous Sticktwister` / `Zoyowa Lava-Tongue`: `"Each opponent may sacrifice <perm> of their choice or discard a card"` / `"Each opponent may discard a card or sacrifice <perm> of their choice"`
  let permRaw0? : Option String :=
    match sl.dropPrefixLow? "each opponent may sacrifice " with
    | some s => dropSuffixCI? s " or discard a card"
    | none => sl.dropPrefixLow? "each opponent may discard a card or sacrifice "
  if let some permRaw0 := permRaw0? then
      if h1 : idx + 1 < sents.size then
        let s1Norm := cleanClause (replaceCardNameOutsideQuotes sents[idx + 1] cardName "this permanent")
        let s1Sl := LowerSlice.of s1Norm
        let preWho? :=
          (s1Sl.splitFirstLow? " to each opponent who didn't sacrifice a permanent or discard a card this way").map Prod.fst
          |>.orElse fun _ => (s1Sl.dropSuffixLow? " to each opponent who didn't")
        if let some preWho := preWho? then
          if let some dealsTail := (LowerSlice.of preWho).splitFirstLow? " deals " |>.map Prod.snd then
            let amt? : Option ValueExpr :=
              if let some eqStr := dropPrefixCI? dealsTail "damage equal to " then
                if lower eqStr == "its power" then some (.objectStat .power .this)
                else parseValueWithCtx ctx eqStr
              else if let some aStr := dropSuffixCI? dealsTail " damage" then
                parseValueWithCtx ctx aStr
              else none
            let permRaw := (dropSuffixCI? permRaw0 " of their choice").getD permRaw0
            let permClean := ((dropPrefixCI? permRaw "a ").orElse fun _ => dropPrefixCI? permRaw "an ") |>.getD permRaw
            let permPred? : Option ObjectPred :=
              if lower permClean == "permanent" then some .anyObject
              else (parseNounPhrase permClean).map (·.filter.pred)
            if let (some amt, some permPred) := (amt?, permPred?) then
              let (v, ctx1) := ctx.allocVar
              return some {
                ctx := ctx1
                steps := steps.push (none, .bind v (.player (.eachMayDiscardOrSacrifice .opponent .anyObject permPred))
                  (.damage (.deal .this (.players (.stepPlayers v)) amt {})))
                idx := idx + 2
              }

  -- 2a0a1g2. `The Death of Gwen Stacy`: `"Each player may <cost>. Each player who doesn't <onNo>."`
  if let some mayCostStr := (sl.dropPrefixLow? "each player may ").orElse (fun _ => sl.dropPrefixLow? "each opponent may ") then
    let pf : PlayerFilter := if sl.startsWithLow "each opponent " then .opponent else .any
    if h1 : idx + 1 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      let s1Sl := LowerSlice.of s1
      let onNoStr? : Option String :=
        (s1Sl.dropPrefixLow? "each player who doesn't ").orElse fun _ =>
        s1Sl.dropPrefixLow? "each opponent who doesn't "
      if let some onNoStr := onNoStr? then
        if let some cost := parseCostSpec mayCostStr then
          let (vP, ctx1) := ctx.allocLoopVar
          let loopCtx : DiscourseCtx := { ctx1 with lastPlayer? := some (.stepPlayers vP) }
          if let some (onNoI, _, ctx2) := parseSingleClause qp loopCtx ("that player " ++ onNoStr) then
            return some {
              ctx := ctx2
              steps := steps.push (none, .forEach (.eachPlayer pf) vP (.optional (.stepPlayers vP) (some cost) .noop onNoI))
              idx := idx + 2
            }

  -- 2a0a1g3. `Entropic Battlecruiser` / `Refurbished Familiar`: `"Each opponent/player discards a card. Each opponent/player who can't <onFail>."` / `"For each opponent/player who can't, <onFail>."`
  if sLow == "each opponent discards a card" || sLow == "each player discards a card" then
    let pf : PlayerFilter := if sLow.startsWith "each opponent" then .opponent else .any
    if h1 : idx + 1 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      let s1Sl := LowerSlice.of s1
      let (onFailStr?, prependThatPlayer) : Option String × Bool :=
        match (s1Sl.dropPrefixLow? "each opponent who can't ").orElse (fun _ => s1Sl.dropPrefixLow? "each player who can't ") with
        | some r => (some r, true)
        | none =>
          match (s1Sl.dropPrefixLow? "for each opponent who can't, ").orElse (fun _ => s1Sl.dropPrefixLow? "for each player who can't, ") with
          | some r => (some r, false)
          | none => (none, true)
      if let some onFailStr := onFailStr? then
        let (vP, ctx1) := ctx.allocLoopVar
        let (vD, ctx2) := ctx1.allocVar
        let loopCtx : DiscourseCtx := { ctx2 with lastPlayer? := some (.stepPlayers vP) }
        let onFailClause := if prependThatPlayer then "that player " ++ onFailStr else onFailStr
        if let some (onFailI, _, ctx3) := parseSingleClause qp loopCtx onFailClause then
          let discI := Instruction.moveZone (.inZones (.handOf (.stepPlayers vP)) .anyObject) .graveyard .discard
            { choice? := some { chooser := .player (.stepPlayers vP), count := .exact (.const 1) } }
          let body := Instruction.bind vD discI (.ifCond (.not (.stepSucceeded vD)) onFailI .noop)
          return some {
            ctx := ctx3
            steps := steps.push (none, .forEach (.eachPlayer pf) vP body)
            idx := idx + 2
          }

  -- 2a0a1g3b. `Momentum Breaker`: `"Each opponent/player sacrifices <pred> of their choice. Each opponent/player who can't <onFail>."`
  if let some sacRest0 := (sl.dropPrefixLow? "each opponent sacrifices ").orElse
      (fun _ => sl.dropPrefixLow? "each player sacrifices ") then
    let pf : PlayerFilter := if sl.startsWithLow "each opponent " then .opponent else .any
    if h1 : idx + 1 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      let s1Sl := LowerSlice.of s1
      let onFailStr? : Option String :=
        (s1Sl.dropPrefixLow? "each opponent who can't ").orElse fun _ =>
        s1Sl.dropPrefixLow? "each player who can't "
      if let some onFailStr := onFailStr? then
        let sacCore := (dropSuffixCI? sacRest0 " of their choice").getD sacRest0
        if let some np := parseNounPhrase sacCore then
          let (vP, ctx1) := ctx.allocLoopVar
          let (vS, ctx2) := ctx1.allocVar
          let loopCtx : DiscourseCtx := { ctx2 with lastPlayer? := some (.stepPlayers vP) }
          if let some (onFailI, _, ctx3) := parseSingleClause qp loopCtx ("that player " ++ onFailStr) then
            let ctrlPred := ObjectPred.controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers vP) }
            let flat := match np.filter.pred with | .all ps => ps | p => #[p]
            let poolPred := ObjectPred.andAll (flat.push ctrlPred)
            let sacI := Instruction.moveZone (.inZones .battlefield poolPred) .graveyard .sacrifice
              { choice? := some { chooser := .player (.stepPlayers vP), count := .exact (.const 1) } }
            let body := Instruction.bind vS sacI (.ifCond (.not (.stepSucceeded vS)) onFailI .noop)
            return some {
              ctx := ctx3
              steps := steps.push (none, .forEach (.eachPlayer pf) vP body)
              idx := idx + 2
            }

  -- 2a0a1g3c. `Alacrian Armory`: `"choose up to one target Mount or Vehicle you control. Until end of turn, that permanent becomes saddled if it's a Mount and becomes an artifact creature if it's a Vehicle."`
  if sLow == "choose up to one target mount or vehicle you control" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "until end of turn, that permanent becomes saddled if it's a mount and becomes an artifact creature if it's a vehicle" then
        if let some slot := parseTargetSlot "up to one target Mount or Vehicle you control" then
          let (tIdx, ctx1) := ctx.pushTargetSlot slot
          let tgt : ObjectExpr := .target tIdx
          let saddI := Instruction.ifCond (.exists (.filter tgt (.hasSubtype (.literal .mount))))
            (.permanent (.setDesignation tgt .saddled true)) .noop
          let vehI := Instruction.ifCond (.exists (.filter tgt (.hasSubtype (.literal .vehicle))))
            (.installEffect (.applyContinuous .untilEndOfTurn tgt (.modifyTypes { types := #[.artifact, .creature] }))) .noop
          return some {
            ctx := ctx1
            steps := steps.push (none, saddI) |>.push (none, vehI)
            idx := idx + 2
          }

  -- 2a0a1g3c2. `Aurelia, Exemplar of Justice`: `"choose up to one target creature you control. Until end of turn, that creature gets +2/+0, gains trample if it's red, and gains vigilance if it's white."`
  if sLow == "choose up to one target creature you control" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "until end of turn, that creature gets +2/+0, gains trample if it's red, and gains vigilance if it's white" then
        if let some slot := parseTargetSlot "up to one target creature you control" then
          let (tIdx, ctx1) := ctx.pushTargetSlot slot
          let tgt : ObjectExpr := .target tIdx
          let ptI := Instruction.installEffect (.applyContinuous .untilEndOfTurn tgt (.modifyPT (.const 2) (.const 0)))
          let redI := Instruction.ifCond (.exists (.filter tgt (.hasColor (.literal .red))))
            (.installEffect (.applyContinuous .untilEndOfTurn tgt (.grantKeywords #[Keyword.trample]))) .noop
          let whtI := Instruction.ifCond (.exists (.filter tgt (.hasColor (.literal .white))))
            (.installEffect (.applyContinuous .untilEndOfTurn tgt (.grantKeywords #[Keyword.vigilance]))) .noop
          return some {
            ctx := { ctx1 with lastSubject? := some tgt }
            steps := steps.push (none, ptI) |>.push (none, redI) |>.push (none, whtI)
            idx := idx + 2
          }

  -- 2a0a1g3d. `Oviya, Automech Artisan`: `"You may put a <pred> from your hand onto the battlefield. If you put an artifact onto the battlefield this way, put two +1/+1 counters on it."`
  if let some putRest := sl.dropPrefixLow? "you may put " then
    if (lower putRest).endsWith " from your hand onto the battlefield" then
      if h1 : idx + 1 < sents.size then
        let s1 := cleanClause sents[idx + 1]
        if let some ifPutRest := dropPrefixCI? s1 "if you put " then
          if let some (predPart, afterWay) := splitFirstUnquotedCI? ifPutRest " onto the battlefield this way, " then
            match parseSingleClause qp ctx ("put " ++ putRest), parseNounPhrase predPart with
            | some (putI, _, ctx1), some artNp =>
              let (vPut, ctx2) := ctx1.allocVar
              let subCtx : DiscourseCtx := { ctx2 with lastSubject? := some (.stepObjects vPut) }
              if let some (thenI, _, ctx3) := parseSingleClause qp subCtx afterWay then
                return some {
                  ctx := ctx3
                  steps := steps.push (some vPut, .optional .you none putI .noop 1)
                    |>.push (none, .ifCond (.exists (.filter (.stepObjects vPut) artNp.filter.pred)) thenI .noop)
                  idx := idx + 2
                }
            | _, _ => pure ()

  -- 2a0a1h. `Foraging Wickermaw`: `"Add one mana of any color. This creature becomes that color until end of turn."`
  if sLow == "add one mana of any color" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause (replaceCardNameOutsideQuotes sents[idx + 1] ctx.cardName "this permanent"))
      if s1Low == "this creature becomes that color until end of turn" ||
          s1Low == "this permanent becomes that color until end of turn" ||
          s1Low == "this creature becomes the color of your choice until end of turn" ||
          s1Low == "this permanent becomes the color of your choice until end of turn" then
        let (vM, ctx1) := ctx.allocVar
        let addI : Instruction := .player (.addMana .you { spec := .oneOf .anyColor (.const 1) })
        let colI : Instruction := .installEffect (.applyContinuous .untilEndOfTurn .this
          (.modifyColors { colors := ColorSet.empty, mode := .set, useStepColor? := some vM.idx }))
        return some { ctx := ctx1, steps := steps.push (some vM, addI) |>.push (none, colI), idx := idx + 2 }

  -- 2a0a1i. `Burning Curiosity`: `"Exile the top N cards of your library. If <cond>, exile the top M cards instead. <grantPlayPerm>"`
  -- and canonical `"If <cond>, exile the top M cards of your library. Otherwise, exile the top N cards of your library. <grantPlayPerm>"`
  if let some exRest := sl.dropPrefixLow? "exile the top " then
    if let some nStr := dropSuffixCI? exRest " cards of your library" then
      if let some vN := parseCountVal? nStr then
        if h2 : idx + 2 < sents.size then
          let s1 := cleanClause (sents[idx + 1]'(by omega))
          let s2 := cleanClause sents[idx + 2]
          if let some ifRest := dropPrefixCI? s1 "if " then
            if let some (cStr, altPart) := splitFirstUnquotedCI? ifRest ", exile the top " then
              if let some mStr := (dropSuffixCI? altPart " cards instead").orElse
                  (fun _ => dropSuffixCI? altPart " cards of your library instead") then
                match parseInstrCondition? cStr cardName (some ctx), parseCountVal? mStr with
                | some cond, some vM =>
                  let (vEx, ctx1) := ctx.allocVar
                  if let some (_, gpp, ctx2) := parseGrantPlayPermClause? ctx1 s2 then
                    let exM := Instruction.moveZone (.topOfLibrary .you vM) .exile .exile {}
                    let exN := Instruction.moveZone (.topOfLibrary .you vN) .exile .exile {}
                    return some {
                      ctx := ctx2
                      steps := steps.push (some vEx, .ifCond cond exM exN)
                        |>.push (none, .stack (.mayCastOrPlay (.stepObjects vEx) gpp))
                      idx := idx + 3
                    }
                | _, _ => pure ()
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (cStr, mRest) := splitFirstUnquotedCI? ifRest ", exile the top " then
      if let some mStr := dropSuffixCI? mRest " cards of your library" then
        if h2 : idx + 2 < sents.size then
          let s1 := cleanClause (sents[idx + 1]'(by omega))
          let s2 := cleanClause sents[idx + 2]
          if let some nRest := dropPrefixCI? s1 "otherwise, exile the top " then
            if let some nStr := dropSuffixCI? nRest " cards of your library" then
              match parseInstrCondition? cStr cardName (some ctx), parseCountVal? mStr, parseCountVal? nStr with
              | some cond, some vM, some vN =>
                let (vEx, ctx1) := ctx.allocVar
                if let some (_, gpp, ctx2) := parseGrantPlayPermClause? ctx1 s2 then
                  let exM := Instruction.moveZone (.topOfLibrary .you vM) .exile .exile {}
                  let exN := Instruction.moveZone (.topOfLibrary .you vN) .exile .exile {}
                  return some {
                    ctx := ctx2
                    steps := steps.push (some vEx, .ifCond cond exM exN)
                      |>.push (none, .stack (.mayCastOrPlay (.stepObjects vEx) gpp))
                    idx := idx + 3
                  }
              | _, _, _ => pure ()

  -- 2a0a1j. `Dream Harvest`: `"Each opponent exiles cards from the top of their library until they have exiled cards with total mana value N or greater this way. <grantPlayPerm>"`
  if let some dhRest := (sl.dropPrefixLow? "each opponent exiles cards from the top of their library until they have exiled cards with total mana value ").orElse
      (fun _ => (sl.dropPrefixLow? "for each opponent, exile cards from the top of that player's library until you exile cards with total mana value ").orElse
        (fun _ => sl.dropPrefixLow? "for each an opponent, exile cards from the top of that player's library until you exile cards with total mana value ")) then
    let mvPart := (dropSuffixCI? dhRest " this way").getD dhRest
    if let some (.ge, minMv) := parseCmpBound? mvPart then
      if h1 : idx + 1 < sents.size then
        let s1 := cleanClause sents[idx + 1]
        let (vP, ctx1) := ctx.allocLoopVar
        if let some (_, gpp, ctx2) := parseGrantPlayPermClause? { ctx1 with lastActionVar? := some ⟨0⟩ } s1 then
          let insp : Instruction := .player (.inspectLibrary {
            source := .exileUntilTotalMv (.stepPlayers vP) minMv
            action := .moveAll .exile { grantPlayPerm? := some gpp }
            rest := .leaveInPlace
          })
          return some { ctx := ctx2, steps := steps.push (none, .forEach (.eachPlayer .opponent) vP insp), idx := idx + 2 }

  -- 2a0a1k. `Bre of Clan Stoutarm` & `Solstice Revelations`: exile until nonland + conditional cast free + otherwise hand
  if sLow == "exile cards from the top of your library until you exile a nonland card" then
    if h2 : idx + 2 < sents.size then
      let s1 := cleanClause (sents[idx + 1]'(by omega))
      let s1Low := lower s1
      let s2Low := lower (cleanClause sents[idx + 2])
      let isHandFallback :=
        s2Low == "otherwise, put it into your hand" ||
        s2Low == "if you don't, put those cards into your hand" ||
        s2Low == "if not (you do), put those cards into your hand" ||
        s2Low == "if you don't cast that card this way, put it into your hand"
      if isHandFallback && (s1Low.startsWith "you may cast " || s1Low.contains ", you may cast ") then
        let cond? : Option Condition :=
          if s1Low.contains "life you gained this turn" then
            some (.cmp .le (.objectStat .manaValue (.stepObjects ⟨ctx.nextVarIdx⟩)) (.playerMetric .lifeGainedThisTurn .you))
          else if let some (_, rhsLess) := ((splitFirstUnquotedCI? s1 " mana value is less than ").orElse
              (fun _ => splitFirstUnquotedCI? s1 "'s mana value is less than ")) then
            (parseValueWithCtx ctx rhsLess).map fun rhsV =>
              .cmp .lt (.objectStat .manaValue (.stepObjects ⟨ctx.nextVarIdx⟩)) rhsV
          else if let some (_, rhsLe) := ((splitFirstUnquotedCI? s1 " mana value is less than or equal to ").orElse
              (fun _ => splitFirstUnquotedCI? s1 "'s mana value is less than or equal to ")) then
            (parseValueWithCtx ctx rhsLe).map fun rhsV =>
              .cmp .le (.objectStat .manaValue (.stepObjects ⟨ctx.nextVarIdx⟩)) rhsV
          else none
        if let some cond := cond? then
          let (vEx, ctx1) := ctx.allocVar
          let (vCast, ctx2) := ctx1.allocVar
          let insp : Instruction := .player (.inspectLibrary {
            source := .revealUntil .you (.not (.hasType .land)) (.const 1) true
            action := .none
            rest := .leaveInPlace
          })
          let castI : Instruction := .stack (.mayCastOrPlay (.stepObjects vEx) {
            duration := .untilEndOfTurn
            landsAllowed := false
            freeCast := true
            castNow := true
            condition? := some cond
          })
          let handI : Instruction := .ifCond (.not (.stepSucceeded vCast)) (.moveZone (.stepObjects vEx) (.hand .controller) .put {}) .noop
          return some {
            ctx := ctx2
            steps := steps.push (some vEx, insp) |>.push (some vCast, castI) |>.push (none, handI)
            idx := idx + 3
          }

  -- 2a0a1l. `Mornsong Aria`: `"that player loses 3 life, searches their library for a card, puts it into their hand, then shuffles"`
  if let some (losePart, searchRest) := sl.splitFirstLow? ", searches " then
    if let some (whoStr, _) := splitFirstUnquotedCI? losePart " loses " then
      if let some (loseI, _, ctx1) := parseSingleClause qp ctx losePart then
        if let some (searchI, _, ctx2) := parseSearchLibrarySeq? ctx1 #[whoStr ++ " searches " ++ searchRest] 0 then
          return some { ctx := ctx2, steps := steps.push (none, loseI) |>.push (none, searchI), idx := idx + 1 }

  -- 2a0a1m. `Spry and Mighty`: `"Choose exactly two creatures you control. You draw X cards and the chosen creatures get +X/+X and gain trample until end of turn, where X is the difference between the chosen creatures' powers."`
  if sLow == "choose exactly two creatures you control" then
    if h1 : idx + 1 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      let s1Low := lower s1
      if s1Low.startsWith "you draw x cards and the chosen creatures get +x/+x and gain trample until end of turn, where x is the difference between the chosen creatures' powers" then
        let (vCh, ctx1) := ctx.allocVar
        let chI : Instruction := .player (.chooseObjects .you (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])) (.exact (.const 2)))
        let diffV : ValueExpr := .stepMetric .powerDiff vCh
        let drawI : Instruction := .player (.drawCards .you diffV)
        let buffI : Instruction := .installEffect (.applyContinuous .untilEndOfTurn (.stepObjects vCh)
          (.all #[.modifyPT diffV diffV, .grantKeywords #[Keyword.trample]]))
        return some { ctx := ctx1, steps := steps.push (some vCh, chI) |>.push (none, drawI) |>.push (none, buffI), idx := idx + 2 }

  -- 2a0a1n. `End-Blaze Epiphany`: `"exile a number of cards from the top of your library equal to its power, then choose a card exiled this way. Until the end of your next turn, you may play that card."`
  if let some (exPart, chPart) := sl.splitFirstLow? ", then choose a card exiled this way" then
    if chPart.isEmpty then
      if let some eqStr := dropPrefixCI? exPart "exile a number of cards from the top of your library equal to " then
        if h1 : idx + 1 < sents.size then
          let s1 := cleanClause sents[idx + 1]
          if let some amt := parseValueWithCtx ctx eqStr then
            let (vEx, ctx1) := ctx.allocVar
            let (vCh, ctx2) := ctx1.allocVar
            if let some (_, gpp, ctx3) := parseGrantPlayPermClause? ctx2 s1 then
              let exI : Instruction := .moveZone (.topOfLibrary .you amt) .exile .exile {}
              let chI : Instruction := .player (.chooseObjects .you (.stepObjects vEx) (.exact (.const 1)))
              let playI : Instruction := .stack (.mayCastOrPlay (.stepObjects vCh) gpp)
              return some {
                ctx := ctx3
                steps := steps.push (some vEx, exI) |>.push (some vCh, chI) |>.push (none, playI)
                idx := idx + 2
              }

  -- 2a0a1n1b. `Feldon, Ronom Excavator`: `"Exile that many cards from the top of your library. Choose one of them. Until the end of your next turn, you may play that card."`
  if let some exAmtRest := sl.dropPrefixLow? "exile " then
    if let some amtStr := (dropSuffixCI? exAmtRest " cards from the top of your library").orElse
        (fun _ => dropSuffixCI? exAmtRest " card from the top of your library") then
      let amt? : Option ValueExpr :=
        let al := lower (cleanClause amtStr)
        if al == "that many" || al == "that much" then some .eventAmount
        else parseValueWithCtx ctx amtStr
      if let some amt := amt? then
        if h2 : idx + 2 < sents.size then
          let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
          if s1Low == "choose one" || s1Low == "choose one of them" || s1Low == "choose a card exiled this way" then
            let s2 := cleanClause sents[idx + 2]
            let (vEx, ctx1) := ctx.allocVar
            let (vCh, ctx2) := ctx1.allocVar
            if let some (_, gpp, ctx3) := parseGrantPlayPermClause? ctx2 s2 then
              let exI : Instruction := .moveZone (.topOfLibrary .you amt) .exile .exile {}
              let chI : Instruction := .player (.chooseObjects .you (.stepObjects vEx) (.exact (.const 1)))
              let playI : Instruction := .stack (.mayCastOrPlay (.stepObjects vCh) gpp)
              return some {
                ctx := ctx3
                steps := steps.push (some vEx, exI) |>.push (some vCh, chI) |>.push (none, playI)
                idx := idx + 3
              }

  -- 2a0a1n2. `Chandra, Flameshaper` (+2) / `Party Thrasher`: `"Exile the top N cards of your library[. Choose one. / , then choose one of them.] You may play that card ..."`
  if let some topRest := sl.dropPrefixLow? "exile the top " then
    if let some (exPart, _) := splitFirstUnquotedCI? topRest ", then choose one of them" then
      if let some nStr := (dropSuffixCI? exPart " cards of your library").orElse
          (fun _ => dropSuffixCI? exPart " card of your library") then
        if let some amt := parseValueWithCtx ctx nStr then
          if h1 : idx + 1 < sents.size then
            let s1 := cleanClause sents[idx + 1]
            let (vEx, ctx1) := ctx.allocVar
            let (vCh, ctx2) := ctx1.allocVar
            if let some (_, gpp, ctx3) := parseGrantPlayPermClause? ctx2 s1 then
              let exI : Instruction := .moveZone (.topOfLibrary .you amt) .exile .exile {}
              let chI : Instruction := .player (.chooseObjects .you (.stepObjects vEx) (.exact (.const 1)))
              let playI : Instruction := .stack (.mayCastOrPlay (.stepObjects vCh) gpp)
              return some {
                ctx := ctx3
                steps := steps.push (some vEx, exI) |>.push (some vCh, chI) |>.push (none, playI)
                idx := idx + 2
              }
    if let some nStr := (dropSuffixCI? topRest " cards of your library").orElse
        (fun _ => dropSuffixCI? topRest " card of your library") then
      if let some amt := parseValueWithCtx ctx nStr then
        if h2 : idx + 2 < sents.size then
          let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
          if s1Low == "choose one" || s1Low == "choose one of them" || s1Low == "choose a card exiled this way" then
            let s2 := cleanClause sents[idx + 2]
            let (vEx, ctx1) := ctx.allocVar
            let (vCh, ctx2) := ctx1.allocVar
            if let some (_, gpp, ctx3) := parseGrantPlayPermClause? ctx2 s2 then
              let exI : Instruction := .moveZone (.topOfLibrary .you amt) .exile .exile {}
              let chI : Instruction := .player (.chooseObjects .you (.stepObjects vEx) (.exact (.const 1)))
              let playI : Instruction := .stack (.mayCastOrPlay (.stepObjects vCh) gpp)
              return some {
                ctx := ctx3
                steps := steps.push (some vEx, exI) |>.push (some vCh, chI) |>.push (none, playI)
                idx := idx + 3
              }

  -- 2a0a2. Non-targeted 2-sentence `"Choose a/an <noun>. <follow-up referencing it>"` (`Final Showdown`, `Dauthi Voidwalker`, `Zenos yae Galvus`)
  if let some chooseRest0 := sl.dropPrefixLow? "choose " then
    let (chooseRest, isLinkedChoose) :=
      match dropSuffixCI? chooseRest0 " (linked)" with
      | some pre => (pre, true)
      | none => (chooseRest0, false)
    let crLow := lower chooseRest
    let isSpecialChoose :=
      crLow.contains "target " || crLow.contains "from outside the game" ||
      crLow == "odd or even" || crLow == "a color" || crLow == "a creature type" ||
      crLow == "land or nonland" || crLow == "two players" || crLow == "a planeswalker type" ||
      crLow == "left or right" ||
      crLow == "a card name" || crLow == "one of them" ||
      crLow.startsWith "a player" || crLow.startsWith "an opponent" ||
      crLow.startsWith "a card name"
    if !isSpecialChoose then
      if h1 : idx + 1 < sents.size then
        if let some np := parseNounPhrase chooseRest then
          if !np.isTarget && (np.quantifier == .singular || np.quantifier == .exact 1) then
            let s1Low := lower sents[idx + 1]
            if isLinkedChoose || s1Low.contains "the chosen " then
              if let some (bodyI, _, ctx2) := parseSingleClause qp ctx sents[idx + 1] then
                let pool := np.filter.toExpr
                return some {
                  ctx := ctx2
                  steps := steps.push (none, .player (.chooseObjects .you pool (.exact (.const 1)) true))
                                |>.push (none, bodyI)
                  idx := idx + 2
                }
            let (vCh, ctx1) := ctx.allocLoopVar
            let followCtx : DiscourseCtx := { ctx1 with lastSubject? := some (.stepObjects vCh), lastActionVar? := some vCh }
            if let some (bodyI, _, ctx2) := parseSingleClause qp followCtx sents[idx + 1] then
              let pool := np.filter.toExpr
              return some {
                ctx := ctx2
                steps := steps.push (none, .forEach (.chosenObjects .you pool (.exact (.const 1))) vCh bodyI)
                idx := idx + 2
              }

  -- 2a. Multi-sentence `Add <mana>. Spend this mana only ... / This mana can't be spent ... / Until end of turn, you don't lose this mana...`
  if sl.startsWithLow "add " then
    if h1 : idx + 1 < sents.size then
      let n1Low := lower sents[idx + 1]
      if n1Low.startsWith "spend this mana only" || n1Low.startsWith "this mana can't be spent" ||
          n1Low.contains "don't lose this mana as steps and phases end" then
        let (ctxAdd, pushedIdx?) : DiscourseCtx × Option Nat :=
          if sLow.contains "target opponent" then
            let (tIdx, c1) := ctx.pushTargetSlot { domain := .player .opponent }
            (c1, some tIdx)
          else if sLow.contains "target player" then
            let (tIdx, c1) := ctx.pushTargetSlot { domain := .player .any }
            (c1, some tIdx)
          else (ctx, none)
        if let some mp0 := parseManaProductionSpec #[sents[idx], sents[idx + 1]] cardName then
          let mp :=
            match pushedIdx? with
            | some tIdx =>
              if tIdx > 0 then
                ({ expr := { onPlayerExpr := fun | .target 0 => .target tIdx | p => p } } : AstTransform).mapManaProductionSpec mp0
              else mp0
            | none => mp0
          return some { ctx := ctxAdd, steps := steps.push (none, .player (.addMana .you mp)), idx := idx + 2 }

  -- 2a0b. 4-sentence `Emergent Ultimatum` (runs before `tryParseLibrarySeqIdiom?`)
  if sLow == "search your library for up to three monocolored cards with different names and exile them" then
   if h3 : idx + 3 < sents.size then
    let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
    let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
    let s3 := lower (cleanClause sents[idx + 3])
    if s1 == "an opponent chooses one of those cards" &&
        s2 == "shuffle that card into your library" &&
        s3 == "you may cast the other cards without paying their mana costs" then
      let (v0, ctx1) := ctx.allocVar
      let (v1, ctx2) := ctx1.allocVar
      let searchSpec : SearchLibrarySpec := {
        searcher := .you
        zones := .libraryOf .you
        count := .upTo (.const 3)
        filter := .colorCount .eq 1
        groupConstraint? := some .distinctNames
        dest := .exile
        shuffle := false
      }
      let oppPick : Instruction := .moveZone (.stepObjects v0) (.library .owner .shuffledIn false) .put {
        choice? := some { chooser := .player (.chosenBy .you (.exact 1) .opponent), count := .exact (.const 1) }
      }
      let castOthers : Instruction := .stack (.mayCastOrPlay (.diff (.stepObjects v0) (.stepObjects v1)) {
        duration := .untilEndOfTurn, landsAllowed := false, castNow := true, freeCast := true
      })
      return some {
        ctx := ctx2
        steps := steps.push (some v0, .player (.searchLibrary searchSpec))
                      |>.push (some v1, oppPick)
                      |>.push (none, castOthers)
        idx := idx + 4
      }
  return none

/-- Sections 2a1–2a6: Parley, surveil-reveal, shared keywords, Promise of Loyalty, Troi, and T'Pring. -/
@[noinline] private def tryParseLeadMultiSentenceIdiomA2? (qp : QuotedAbilityParsers)
    (sents : Array String) (sent : String) (sl : LowerSlice)
    (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 2a1. Multi-sentence Parley
  if sLow == "each player reveals the top card of their library, then draws a card" then
    let (vRev, ctx1) := ctx.allocVar
    return some {
      ctx := { ctx1 with lastPlayer? := some .eachPlayer }
      steps := steps.push (some vRev, .player (.reveal .eachPlayer (.topOfLibrary .eachPlayer (.const 1))))
                    |>.push (none, .player (.drawCards .eachPlayer (.const 1)))
      idx := idx + 1
    }
  if sLow == "each player reveals the top card of each player's library" &&
      (sents[idx + 1]?.map (fun s => lower (cleanClause s) == "each player draws a card")).getD false then
    let (vRev, ctx1) := ctx.allocVar
    return some {
      ctx := { ctx1 with lastPlayer? := some .eachPlayer }
      steps := steps.push (some vRev, .player (.reveal .eachPlayer (.topOfLibrary .eachPlayer (.const 1))))
                    |>.push (none, .player (.drawCards .eachPlayer (.const 1)))
      idx := idx + 2
    }

  -- 2a2. `"Surveil/Scry <N>, then you may reveal the top card of your library."`
  if (sl.startsWithLow "surveil " || sl.startsWithLow "scry ") && sLow.contains ", then you may reveal the top card of your library" then
    if let some (survPart, revPart) := sl.splitFirstLow? ", then " then
      if let some (survI, _, ctx1) := parseSingleClause qp ctx survPart then
        if let some (revI, _, ctx2) := parseSingleClause qp ctx1 revPart then
          let (vRev, ctx3) := ctx2.allocVar
          return some { ctx := ctx3, steps := steps.push (none, survI) |>.push (some vRev, revI), idx := idx + 1 }

  -- 2a3. 2-sentence shared keywords (`Concerted Effort`, `Oddric, Lunar Marquis`)
  if h1 : idx + 1 < sents.size then
    let s1Clean := cleanClause sents[idx + 1]
    if (lower s1Clean).startsWith "the same is true for " then
      if let some (toStr, gainRest) := sl.splitFirstLow? " gain " then
        if let some (kwDurPart, ifPart) := splitFirstUnquotedCI? gainRest " if " then
          if let some (fromStr, _) := splitFirstUnquotedCI? ifPart " has " then
            let (kw0Str, dur?) := peelTrailingDuration kwDurPart (some ctx)
            if let some kw0 := KeywordTag.ofOracle? kw0Str then
              let listRest00 := (dropPrefixCI? s1Clean "the same is true for ").getD ""
              let (listRest0, grantSacAddC) :=
                match splitFirstCI? listRest00 ", and the activated ability \"sacrifice this creature: add {c}" with
                | some (pre, _) => (pre, true)
                | none => (listRest00, false)
              let listNorm := listRest0.replace ", and " ", " |>.replace " and " ", "
              let kwParts := listNorm.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
              let extraKws := kwParts.filterMap KeywordTag.ofOracle? |>.toArray
              if extraKws.size == kwParts.length && !extraKws.isEmpty then
                match parseObjWithCtx ctx toStr, parseNounPhrase fromStr with
                | some (toObjs, ctx1), some fromNp =>
                  let dur := dur?.getD .untilEndOfTurn
                  let shareI : Instruction := .permanent (.shareKeywords fromNp.filter toObjs (#[kw0] ++ extraKws) dur)
                  if grantSacAddC then
                    let sacAb : ActivatedAbility := {
                      cost := CostSpec.ofItem (.sacrifice (.exact 1) .self)
                      effect := { targets := .none, body := .player (.addMana .you { spec := .fixed #[.colorless] }) }
                    }
                    let condSac : Condition := .exists (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .isKind .hasSacrificeAddColorless]))
                    let grantI : Instruction := .ifCond condSac (.installEffect (.applyContinuous dur toObjs (.grantActivated #[sacAb]))) .noop
                    return some { ctx := ctx1, steps := steps.push (none, shareI) |>.push (none, grantI), idx := idx + 2 }
                  return some { ctx := ctx1, steps := steps.push (none, shareI), idx := idx + 2 }
                | _, _ => pure ()

  -- 2a4. `Promise of Loyalty` (original 2-sentence & canonical 3-sentence forms)
  if sl.startsWithLow "each player puts " && sl.endsWithLow " on a creature they control and sacrifices the rest" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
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
       sl.endsWithLow " on that player chooses a among creature that player controls") then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      let s2Low := lower (cleanClause sents[idx + 2])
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
  if sLow.contains " may cast a spell from their hand without paying its mana cost" ||
      (sLow.contains " may cast up to 1 of card in " && sLow.contains " hand now without paying their mana costs") then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      let s2 := lower (cleanClause sents[idx + 2])
      let s3 := cleanClause sents[idx + 3]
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
  if sLow == "you may have the chosen creatures fight each other" && ctx.slots.size >= 2 then
    if h1 : idx + 1 < sents.size then
      let s1 := cleanClause sents[idx + 1]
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

  -- 2a6b. `Aang's Journey`: 3-sentence kicked dual-filter search with shared reveal/put/shuffle tail
  if sl.startsWithLow "search " && !sLow.contains "reveal" && !sLow.contains "put " && !sLow.contains "shuffle" then
    if h2 : idx + 2 < sents.size then
      let s1 := cleanClause (sents[idx + 1]'(by omega))
      let s2 := cleanClause sents[idx + 2]
      let s2Low := lower s2
      if s2Low.startsWith "reveal " || s2Low.startsWith "put " then
        if let some ifRest := dropPrefixCI? s1 "if " then
          if let some (condStr, insteadSearch) := splitFirstUnquotedCI? ifRest ", instead search " then
            if let some cond := parseInstrCondition? condStr "" (some ctx) then
              match parseSearchLibrarySeq? ctx #[sent, s2] 0,
                    parseSearchLibrarySeq? ctx #["search " ++ insteadSearch, s2] 0 with
              | some (normalSearch, _, _), some (kickedSearch, _, ctx1) =>
                return some { ctx := ctx1, steps := steps.push (none, .ifCond cond kickedSearch normalSearch), idx := idx + 3 }
              | _, _ => pure ()

  -- 2a6c. `Accumulate Wisdom`: 3-sentence look-top-N + conditional put-all-into-hand instead
  if sl.startsWithLow "look at the top " then
    if h2 : idx + 2 < sents.size then
      let s1 := cleanClause (sents[idx + 1]'(by omega))
      let s2 := cleanClause sents[idx + 2]
      if let some (altPart, condStr) := splitFirstUnquotedCI? s2 " instead if " then
        if lower altPart == "put each of those cards into your hand" || lower altPart == "put all of those cards into your hand" then
          if let some cond := parseInstrCondition? condStr "" (some ctx) then
            if let some (.player (.inspectLibrary spec0), 2, ctx1) := parseInspectLibrarySeq? ctx #[sent, s1] 0 then
              let allHand : Instruction := .player (.inspectLibrary { spec0 with action := .moveAll (.hand .controller) {}, rest := .leaveInPlace })
              return some { ctx := ctx1, steps := steps.push (none, .ifCond cond allHand (.player (.inspectLibrary spec0))), idx := idx + 3 }

  -- 2a6d. `The Legend of Yangchen` Ch I: 2-sentence Gatherer form
  if let some restY := sl.dropPrefixLow? "starting with you, each player chooses up to " then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "exile those permanents" || s1Low == "exile them" then
        let fromSplit? :=
          (splitFirstUnquotedCI? restY " from among permanents your opponents control").orElse fun _ =>
          splitFirstUnquotedCI? restY " from among permanents they don't control"
        if let some (pickPart, _) := fromSplit? then
          let ws := splitWordsRaw pickPart
          if hws : ws.size >= 2 then
            if let some maxC := parseNatWord? ws[0] then
              let predRaw := String.intercalate " " (ws.extract 1 ws.size).toList
              if let some np := parseNounPhrase predRaw then
                return some { ctx, steps := steps.push (none, .player (.eachPlayerChoosesThenExile np.filter.pred maxC)), idx := idx + 2 }
      -- `Disciple of Caelus Nin`: `"Starting with you, each player chooses up to five permanents they control. All permanents other than this creature that weren't chosen this way phase out."`
      if s1Low == "all permanents other than this creature that weren't chosen this way phase out" ||
          s1Low == "all permanents other than this permanent that weren't chosen this way phase out" then
        if let some pickPart := dropSuffixCI? restY " they control" then
          let ws := splitWordsRaw pickPart
          if hws : ws.size >= 2 then
            if let some maxC := parseNatWord? ws[0] then
              let predRaw := String.intercalate " " (ws.extract 1 ws.size).toList
              let pred? : Option ObjectPred :=
                let pl := lower (cleanClause predRaw)
                if pl == "permanent" || pl == "permanents" then some .anyObject
                else (parseNounPhrase predRaw).map (·.filter.pred)
              if let some pred := pred? then
                return some { ctx, steps := steps.push (none, .player (.eachPlayerChoosesThenExile pred maxC false false true false false true)), idx := idx + 2 }

  -- 2a6e. `The Last Agni Kai`: fight tracking excess damage dealt to the second creature
  if sLow.contains " fights " then
    if h1 : idx + 1 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      let s1Low := lower s1
      if (s1Low.startsWith "if the creature the opponent controls is dealt excess damage this way, " ||
          s1Low.startsWith "if the second creature is dealt excess damage this way, " ||
          s1Low.startsWith "if the excess damage dealt this way is greater than 0, ") then
        if let some (.damage (.fight a b false), _, ctx1) := parseSingleClause qp ctx sent then
          let (vFight, ctx2) := ctx1.allocVar
          if let some (_, bodyStr) := splitFirstUnquotedCI? s1 ", " then
            let bodyNorm := bodyStr.replace "add that much {R}" "add {R} equal to the excess damage dealt this way"
              |>.replace "add that much {r}" "add {R} equal to the excess damage dealt this way"
            let followI? : Option Instruction :=
              if lower (cleanClause bodyStr) == "add that much {r}" then
                some (.player (.addMana .you { spec := .sequence #[(.colored .red, .stepMetric .excessDamage vFight)] }))
              else (parseSingleClause qp ctx2 bodyNorm).map fun (i, _, _) => i
            if let some followI := followI? then
              return some {
                ctx := ctx2
                steps := steps.push (some vFight, .damage (.fight a b false))
                              |>.push (none, .ifCond (.cmp .gt (.stepMetric .excessDamage vFight) (.const 0)) followI .noop)
                idx := idx + 2
              }

  return none

@[noinline] private def tryParseLeadMultiSentenceIdiomA? (qp : QuotedAbilityParsers)
    (opts : EffectParseOpts) (sents : Array String) (sent : String) (sl : LowerSlice)
    (st : EffectLoopState) : Option EffectLoopState :=
  (tryParseLeadMultiSentenceIdiomA1? qp opts sents sent sl st).orElse fun _ =>
  tryParseLeadMultiSentenceIdiomA2? qp sents sent sl st

/-- Sections 2a7–2a10: Miss Highwater, Olinda, Itazura, and Zagorka. -/
@[noinline] private def tryParseLeadMultiSentenceIdiomB1? (qp : QuotedAbilityParsers)
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 2a7. `Miss Highwater`: `"For as long as they have a <k> counter, when they lose the game, ..."`
  -- and canonical `"Whenever that player loses the game for as long as that player has a <k> counter, ..."`
  if let some (whoStr, ctrStr, bodyStr) :=
      (match sl.dropPrefixLow? "for as long as " with
       | some r =>
         match splitFirstUnquotedCI? r ", when " with
         | some (durPart, afterWhen) =>
           match (splitFirstUnquotedCI? durPart " have ").orElse (fun _ => splitFirstUnquotedCI? durPart " has "),
                 splitFirstUnquotedCI? afterWhen " lose the game, " |>.orElse (fun _ => splitFirstUnquotedCI? afterWhen " loses the game, ") with
           | some (wS, cS), some (_, bS) => some (wS, cS, bS)
           | _, _ => none
         | none => none
       | none =>
         match sl.dropPrefixLow? "whenever " with
         | some r =>
           match splitFirstUnquotedCI? r " loses the game for as long as " with
           | some (wS, afterAs) =>
             match splitFirstUnquotedCI? afterAs ", " with
             | some (durPart, bS) =>
               match (splitFirstUnquotedCI? durPart " has ").orElse (fun _ => splitFirstUnquotedCI? durPart " have ") with
               | some (_, cS) => some (wS, cS, bS)
               | none => none
             | none => none
           | none => none
         | none => none) then
    if let some (k, _) := parseCounterSpec? ctrStr then
      let who := (parsePlayerWithCtx ctx whoStr).map Prod.fst |>.getD (ctx.lastPlayer?.getD (.triggerPlayer .damagedPlayer))
      let bodyNorm := bodyStr.replace "artifact and creature they controlled" "artifact or creature that player controls"
      let (bodyInstr?, _) : Option Instruction × DiscourseCtx :=
        match parseSingleClause qp { ctx with lastPlayer? := some who } bodyNorm with
        | some (bi, _, c1) => (some bi, c1)
        | none => (none, ctx)
      if let some bodyI := bodyInstr? then
        let dt : DelayedTriggerSpec := {
          pattern := .playerAction (.ofExpr who) .losesGame
          duration := .whilePlayerHasCounter who k
          oneShot := false
          effect := { targets := .none, body := bodyI }
        }
        return some { st with steps := steps.push (none, .installEffect (.createDelayedTrigger dt)), idx := idx + 1 }

  -- 2a8. `Olinda the Oblivious`: `"Each of those creatures has \"...\" for as long as it has an odor counter on it."`
  if let some restEach := sl.dropPrefixLow? "each of those creatures has " then
    if hsteps : 0 < steps.size then
      let (vPrev?, prevInstr) := steps[steps.size - 1]
      let (vBind, steps1, ctx1) :=
        match vPrev? with
        | some v => (v, steps, ctx)
        | none =>
          let (v, c) := ctx.allocVar
          (v, steps.set (steps.size - 1) (some v, prevInstr) (by omega), c)
      let (vLoop, ctx2) := ctx1.allocLoopVar
      let loopCtx : DiscourseCtx := { ctx2 with lastSubject? := some (.stepObjects vLoop) }
      if let some (innerI, _, ctx3) := parseSingleClause qp loopCtx ("it has " ++ restEach) then
        return some {
          ctx := ctx3
          steps := steps1.push (none, .forEach (.eachObject (.stepObjects vBind)) vLoop innerI)
          idx := idx + 1
        }

  -- 2a9. `Itazura, Lingering Wick` (Gatherer 6-sentence & canonical 7-sentence rendered sequence)
  if sLow == "exile the top three cards of your library" || sLow == "exile the top 3 cards of your library" then
    if h5 : idx + 5 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      let s2 := lower (cleanClause sents[idx + 2])
      let s3 := lower (cleanClause sents[idx + 3])
      if s1 == "each opponent secretly chooses a number 0 or greater" &&
          s2 == "then those numbers are revealed" &&
          s3 == "choose an opponent with the highest number" then
        let (vEx, ctx1) := ctx.allocVar
        let (vBid, ctx2) := ctx1.allocVar
        let (vCast, ctx3) := ctx2.allocVar
        let exI := Instruction.moveZone (.topOfLibrary .you (.const 3)) .exile .exile {}
        let bidI := Instruction.player (.secretNumberBid .opponent)
        let dmgI := Instruction.damage (.deal .this (.players (.stepPlayers vBid)) (.stepMetric .chosenNumber vBid) {})
        let castI := Instruction.stack (.mayCastOrPlay (.stepObjects vEx) {
          duration := .untilEndOfTurn, landsAllowed := false, freeCast := true
          castNow := true, maxCasts? := some 1, beneficiary? := some (.stepPlayers vBid)
        })
        let handI := Instruction.moveZone (.diff (.stepObjects vEx) (.stepObjects vCast)) (.hand .controller) .put
          { choice? := some { chooser := .controller, count := .exact (.const 1) } }
        let consumed := if idx + 6 < sents.size && !(lower (cleanClause sents[idx + 4])).contains ", then " then 7 else 6
        return some {
          ctx := ctx3
          steps := steps.push (some vEx, exI)
                        |>.push (some vBid, bidI)
                        |>.push (none, dmgI)
                        |>.push (some vCast, castI)
                        |>.push (none, handI)
          idx := idx + consumed
        }

  -- 2a10. `Zagorka, Mother of Sanctum` (2-sentence Gatherer & canonical `forEach` form)
  if let some tokDesc0 :=
      (sl.dropPrefixLow? "each player may create ").orElse fun _ =>
      (sl.dropPrefixLow? "for each a player, that player may create ").orElse fun _ =>
      sl.dropPrefixLow? "for each player, that player may create " then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "each opponent who does can't attack you during their next turn" ||
          s1 == "if that player does, if that player is each opponent, creature that player controls can't attack you until the end of that player's next turn" then
        let tokDescClean := ((dropPrefixCI? tokDesc0 "a ").orElse fun _ => dropPrefixCI? tokDesc0 "an ") |>.getD tokDesc0
        if let some (spec, mods, ctx0) := parseTokenDesc? qp ctx tokDescClean parseObjWithCtx then
          let (vPl, ctx1) := ctx0.allocLoopVar
          let tokI := Instruction.create (.tokens (.stepPlayers vPl) (.const 1) spec mods)
          let cantAtkI := Instruction.installEffect (.applyRule (.untilEndOfNextTurnOf (.stepPlayers vPl))
            (.combat (.cantAttackPlayer (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers vPl))]) .you none true)))
          let body := Instruction.optional (.stepPlayers vPl) none
            (.seq #[tokI, .ifCond (.playerPred (.stepPlayers vPl) (.matchesExpr .opponents)) cantAtkI .noop]) .noop
          return some { ctx := ctx1, steps := steps.push (none, .forEach (.eachPlayer .any) vPl body), idx := idx + 2 }
  return none

/-- Sections 2a11–2a12: Chaos Warp, Tragic Arrogance, Willie Lumpkin, and Massimo. -/
@[noinline] private def tryParseLeadMultiSentenceIdiomB2? (qp : QuotedAbilityParsers)
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 2a11. `Chaos Warp` (Gatherer 2-sentence & canonical 3-sentence rendered form)
  let isChaosWarp :=
    (sLow == "the owner of target permanent shuffles it into their library, then reveals the top card of their library" && idx + 1 < sents.size) ||
    (sLow == "shuffle target permanent into its owner's library" &&
      (sents[idx + 1]?.map (fun s => (lower (cleanClause s)).startsWith "its owner reveals the top card of ")).getD false &&
      (sents[idx + 2]?.map (fun s => (lower (cleanClause s)).startsWith "if there is those objects matching permanent card, ")).getD false)
  if isChaosWarp then
    let isCanon := sLow.startsWith "shuffle "
    let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield .anyObject }
    let tgt : ObjectExpr := .target slotIdx
    let own : PlayerExpr := .ownerOf tgt
    let (vRev, ctx2) := ctx1.allocVar
    let shufI := Instruction.moveZone tgt (.library .owner .shuffledIn false) .shuffleIntoLibrary {}
    let revI := Instruction.player (.reveal own (.topOfLibrary own (.const 1)))
    let putI := Instruction.ifCond (.exists (.filter (.stepObjects vRev) (.isKind .permanentCard)))
      (.moveZone (.stepObjects vRev) (.battlefield (.player own)) .put {}) .noop
    let consumed := if isCanon then 3 else 2
    return some {
      ctx := { ctx2 with lastSubject? := some tgt, lastPlayer? := some own }
      steps := steps.push (none, shufI) |>.push (some vRev, revI) |>.push (none, putI)
      idx := idx + consumed
    }

  -- 2a12b. `Tragic Arrogance`: 2-sentence `"For each player, you choose from among the permanents that player controls an artifact, a creature, an enchantment, and a planeswalker. Then each player sacrifices all other nonland permanents they control."`
  if sl.startsWithLow "for each player, you choose from among the permanents that player controls " then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low.contains "sacrifices all other nonland permanents" then
        let typePart := (sl.dropPrefixLow? "for each player, you choose from among the permanents that player controls ").getD ""
        let parts := splitTopLevelList typePart
        let cts := parts.filterMap fun p =>
          let pc := ((dropPrefixCI? (cleanClause p) "an ").orElse fun _ => dropPrefixCI? (cleanClause p) "a ") |>.getD (cleanClause p)
          CardType.ofOracle? (lower pc)
        if cts.size >= 2 && cts.size == parts.size then
          let (vPl, ctx1) := ctx.allocLoopVar
          let pool : ObjectExpr := .inZones .battlefield (.all #[.not (.hasType .land), .controlledBy (.ofExpr (.stepPlayers vPl))])
          let ch : MoveChoiceSpec := { chooser := .controller, count := .exact (.const 1), invertSelection := true, onePerType := cts }
          return some {
            ctx := ctx1
            steps := steps.push (none, .forEach (.eachPlayer .any) vPl (.moveZone pool .graveyard .sacrifice { choice? := some ch }))
            idx := idx + 2
          }

  -- 2a12b2. `Ajani, Nacatl Avenger` (-4): `"Each opponent/player chooses an artifact, a creature, an enchantment, and a planeswalker from among the nonland permanents they control, then sacrifices the rest."`
  if let some restCh := (sl.dropPrefixLow? "each opponent chooses ").orElse (fun _ => sl.dropPrefixLow? "each player chooses ") then
    let pf : PlayerFilter := if sl.startsWithLow "each opponent " then .opponent else .any
    if let some (typePart, _) := splitFirstUnquotedCI? restCh " from among the nonland permanents they control, then sacrifices the rest" then
      let parts := splitTopLevelList typePart
      let cts := parts.filterMap fun p =>
        let pc := ((dropPrefixCI? (cleanClause p) "an ").orElse fun _ => dropPrefixCI? (cleanClause p) "a ") |>.getD (cleanClause p)
        CardType.ofOracle? (lower pc)
      if cts.size >= 2 && cts.size == parts.size then
        let (vPl, ctx1) := ctx.allocLoopVar
        let pool : ObjectExpr := .inZones .battlefield (.all #[.not (.hasType .land), .controlledBy (.ofExpr (.stepPlayers vPl))])
        let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers vPl), count := .exact (.const 1), invertSelection := true, onePerType := cts }
        return some {
          ctx := ctx1
          steps := steps.push (none, .forEach (.eachPlayer pf) vPl (.moveZone pool .graveyard .sacrifice { choice? := some ch }))
          idx := idx + 1
        }

  -- 2a12b3. `Eladamri, Korvecdal`: `"Reveal a card from your hand or the top card of your library. If you reveal a <pred> card this way, put it onto the battlefield."`
  if sLow == "reveal a card from your hand or the top card of your library" then
    if h1 : idx + 1 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      if let some revRest := dropPrefixCI? s1 "if you reveal " then
        if let some whatStr := dropSuffixCI? revRest " this way, put it onto the battlefield" then
          if let some np := parseNounPhrase whatStr then
            let pred := match np.filter.pred with
              | .isKind .card => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
              | other => other
            return some {
              st with
              steps := steps.push (none, .player (.revealHandOrTopAndPut .you pred))
              idx := idx + 2
            }

  -- 2a12b4. `Rosheen, Roaring Prophet`: `"Reveal any number of cards with {X} in their mana cost in your hand. Add {C}{C} for each card revealed this way. Spend this mana only on costs that contain {X}."`
  if sLow == "reveal any number of cards with {x} in their mana cost in your hand" then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1Low == "add {c}{c} for each card revealed this way" &&
          s2Low == "spend this mana only on costs that contain {x}" then
        let (vRev, ctx1) := ctx.allocVar
        let revI : Instruction := .player (.reveal .you (.inZones (.handOf .you) (.isKind .hasXInManaCost)) (some .anyNumber))
        let addI : Instruction := .player (.addMana .you {
          spec := .sequence #[(.colorless, .binary .mul (.const 2) (.stepMetric .movedCount vRev))]
          restriction := some .onlyForCostsWithX
        })
        return some {
          ctx := ctx1
          steps := steps.push (some vRev, revI) |>.push (none, addI)
          idx := idx + 3
        }

  -- 2a12b5. `Kozilek, the Broken Reality`: `"<tgtPlayers> each manifest <N> cards from their hands. For each card manifested this way, you draw a card."`
  if let some (whoStr, manTail) := sl.splitFirstLow? " each manifest " then
    if let some cntStr0 := dropSuffixCI? manTail " from their hands" then
      let cntStr := ((dropSuffixCI? cntStr0 " cards").orElse fun _ => dropSuffixCI? cntStr0 " card") |>.getD cntStr0
      if let some cntVal := parseCountVal? cntStr then
        if let some slot := parseTargetSlot whoStr then
          let (slotIdx, ctx1) := ctx.pushTargetSlot slot
          let (vP, ctx2) := ctx1.allocLoopVar
          let manI : Instruction := .forEach (.eachPlayer { relation := .anyPlayer, pred := .matchesExpr (.target slotIdx) }) vP
            (.moveZone (.inZones (.handOf (.stepPlayers vP)) .anyObject) (.battlefield (.player (.stepPlayers vP))) .put
              { enterAsManifest := true, choice? := some { chooser := .player (.stepPlayers vP), count := .exact cntVal } })
          let hasDrawFollow : Bool :=
            match sents[idx + 1]? with
            | some s1 =>
              let s1Low := lower (cleanClause s1)
              s1Low == "for each card manifested this way, you draw a card" || s1Low == "for each card manifested this way, draw a card"
            | none => false
          match hasDrawFollow with
          | true =>
            let (vMan, ctx3) := ctx2.allocVar
            return some {
              ctx := ctx3
              steps := steps.push (some vMan, manI) |>.push (none, .player (.drawCards .you (.stepMetric .movedCount vMan)))
              idx := idx + 2
            }
          | false =>
            return some {
              ctx := ctx2
              steps := steps.push (none, manI)
              idx := idx + 1
            }

  -- 2a12b6. `Suppression Ray` (round-trip): `"Choose up to that many ... Put <ctr> on each of them."`
  if sl.startsWithLow "choose up to that many " && !sLow.contains "target" then
    if h1 : idx + 1 < sents.size then
      let s1Sl := LowerSlice.of (cleanClause sents[idx + 1])
      if let some putTail := s1Sl.dropPrefixLow? "put " then
        if let some ctrStr := (dropSuffixCI? putTail " on each of them").orElse (fun _ => dropSuffixCI? putTail " on them") then
          if let some (k, v) := parseCounterSpec? ctrStr then
            let poolObj : ObjectExpr :=
              match ctx.lastActionVar? with
              | some vPrev => .stepObjects vPrev
              | none => .inZones .battlefield (.hasType .creature)
            return some {
              ctx
              steps := steps.push (none, .permanent (.modifyCounters (.put k v false) poolObj
                (some { chooser := .controller, count := .upTo .eventAmount })))
              idx := idx + 2
            }

  -- 2a12c. `Willie Lumpkin, Postman`: `"<A> and <who> may <B>. If they do, <C>."`
  if let some (lhsA, rhsMay) := sl.splitFirstLow? " and " then
    if (lower rhsMay).contains " may " then
      if h1 : idx + 1 < sents.size then
        let s1 := cleanClause sents[idx + 1]
        if let some ifDoBody := (dropPrefixCI? s1 "if they do, ").orElse (fun _ => dropPrefixCI? s1 "if that player does, ") then
          if let some (whoStr, mayAct) := splitFirstUnquotedCI? rhsMay " may " then
            if lower whoStr != "you" then
              if let some (iA, bA, ctx1) := parseSingleClause qp ctx lhsA then
                if let some (who, ctx2) := parsePlayerWithCtx ctx1 whoStr then
                  if let some (iB0, _, ctx3) := parseSingleClause qp { ctx2 with lastPlayer? := some who } mayAct then
                    let iB := match iB0 with | .player (.drawCards .you n upTo rev) => .player (.drawCards who n upTo rev) | other => other
                    if let some (iC, _, ctx4) := parseSingleClause qp { ctx3 with lastPlayer? := some who } ifDoBody then
                      let (vA?, ctx5) := if bA then let (v, c) := ctx4.allocVar; (some v, c) else (none, ctx4)
                      return some {
                        ctx := ctx5
                        steps := steps.push (vA?, iA) |>.push (none, .optional who none (flattenInstrSeq #[iB, iC]) .noop)
                        idx := idx + 2
                      }

  -- 2a12. `Massimo, the Magician`: grant combat-damage copy-and-cast trigger to `.triggerSubject`
  -- referencing the bound exile `VarId` (Gatherer & canonical rendered forms)
  if sLow == "if a card is exiled this way, that creature gains \"whenever this creature deals combat damage to a player, copy the exiled card. you may cast the copy without paying its mana cost\"" ||
      sLow == "if you do, that permanent gains \"whenever this deals combat damage to a player, copy the objects from step 0. you may cast the objects from step 0 now without paying their mana costs.\" for the rest of the game" then
    if hsteps : 0 < steps.size then
      let (vPrev?, prevInstr) := steps[steps.size - 1]
      let (vExile, steps1, ctx1) :=
        match vPrev? with
        | some v => (v, steps, ctx)
        | none =>
          let (v, c) := ctx.allocVar
          (v, steps.set (steps.size - 1) (some v, prevInstr) (by omega), c)
      let grantTr : TriggeredAbility := {
        word := .whenever
        pattern := .damageDealt (.sameAs .this) (.player .any) true
        effect := {
          targets := .none
          body := .stack (.mayCastOrPlay (.stepObjects vExile) {
            duration := .untilEndOfTurn
            landsAllowed := false
            freeCast := true
            copyAndCast := true
            castNow := true
          })
        }
      }
      let body := Instruction.ifCond (.stepSucceeded vExile)
        (.installEffect (.applyContinuous .indefinite .triggerSubject (.grantTriggered #[grantTr]))) .noop
      return some { ctx := ctx1, steps := steps1.push (none, body), idx := idx + 1 }

  return none

@[noinline] private def tryParseLeadMultiSentenceIdiomB? (qp : QuotedAbilityParsers)
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState :=
  (tryParseLeadMultiSentenceIdiomB1? qp sents sl st).orElse fun _ =>
  tryParseLeadMultiSentenceIdiomB2? qp sents sl st

@[noinline] private def tryParseLeadMultiSentenceIdiom? (qp : QuotedAbilityParsers)
    (opts : EffectParseOpts) (sents : Array String) (sent : String) (sl : LowerSlice)
    (st : EffectLoopState) : Option EffectLoopState :=
  (tryParseLeadMultiSentenceIdiomA? qp opts sents sent sl st).orElse fun _ =>
  tryParseLeadMultiSentenceIdiomB? qp sents sl st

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
      | some rest =>
        let fakeSents : Array String := #[rest] ++ sents.extract (idx + 1) sents.size
        parseInspectLibrarySeq? ctx fakeSents 0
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
    let nextIsOptionalFollow :=
      match sents[idx + 1]? with
      | some nxt =>
        let nl := lower (cleanClause nxt)
        nl.startsWith "if you do, " ||
          ((nl.startsWith "if you search your library this way, " ||
            nl.startsWith "if you searched your library this way, ") &&
            nl != "if you search your library this way, shuffle" &&
            nl != "if you searched your library this way, shuffle")
      | none => false
    if !nextIsOptionalFollow then
      let fakeSents : Array String := #["search " ++ maySearch] ++ sents.extract (idx + 1) sents.size
      if let some (instr, consumed, ctx1) := parseSearchLibrarySeq? ctx fakeSents 0 then
        let (v, ctx2) := ctx1.allocVar
        return some { ctx := ctx2, steps := steps.push (some v, .optional .you none instr .noop), idx := idx + consumed }
  if let some (whoStr, maySearch) := sl.splitFirstLow? " may search " then
    if lower whoStr != "you" then
      if let some (who, ctx0) := parsePlayerWithCtx ctx whoStr then
        let fakeSents : Array String := #["search " ++ maySearch] ++ sents.extract (idx + 1) sents.size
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
        let fakeSents : Array String := #[rhsS] ++ sents.extract (idx + 1) sents.size
        if let some (inspI, consumed, ctx2) := parseInspectLibrarySeq? ctxMid fakeSents 0 then
          let (v2, ctx3) := ctx2.allocVar
          let revPred? : Option ObjectPred :=
            match inspI with
            | .player (.inspectLibrary { source := .revealUntil _ pred _ _, action := .none, .. }) => some pred
            | _ => none
          return some { ctx := { ctx3 with lastRevealUntilPred? := revPred? }, steps := steps.push (v1?, i1) |>.push (some v2, inspI), idx := idx + consumed }
  return none

/-- Sections 2c2–2c7: Cloak and Dagger, Super-Adaptoid, choose-a-counter,
Salt Vampire, Vulcan Mind-Meld, and Pavel Chekov. -/
@[noinline] private def tryParseHandAndCounterMultiIdiomA?
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 2c2. 3-sentence `Cloak and Dagger`
  if sLow == "choose target opponent and up to one target creature they control" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      let s2 := lower (cleanClause sents[idx + 2])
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
  if sLow.contains "has haste and " &&
      (sents[idx + 1]?.map (fun s => (lower (cleanClause s)).startsWith "do the same for ")).getD false then
    let srcObj := ctx.lastSubject?.getD (.target (ctx.lastTargetSlot?.getD 0))
    return some { st with steps := steps.push (none, .permanent (.modifyCounters (.copyMissingKeywords srcObj) .this)), idx := idx + 2 }

  -- 2c4. 2-sentence `"Choose a counter on <obj>. Put another/an additional counter of that kind on it/that permanent."`
  if let some objRaw := sl.dropPrefixLow? "choose a counter on " then
    if (sents[idx + 1]?.map (fun s =>
        let l1 := lower (cleanClause s)
        l1 == "put another counter of that kind on it" ||
        l1 == "put an additional counter of that kind on that permanent" ||
        l1 == "put an additional counter of that kind on it")).getD false then
      if let some (obj, ctx1) := parseObjWithCtx ctx objRaw then
        return some { ctx := { ctx1 with lastSubject? := some obj }, steps := steps.push (none, .permanent (.modifyCounters .putAnotherOfChosen obj)), idx := idx + 2 }

  -- 2c5. 2-sentence `Salt Vampire`
  if let some chooseRaw := sl.dropPrefixLow? "you may choose " then
    if let some cardRaw := dropSuffixCI? chooseRaw " from it" then
      if h1 : idx + 1 < sents.size then
        if lower (cleanClause sents[idx + 1]) == "if you do, that player exiles that card, then draws a card" then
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
  if sLow == "target opponent looks at the top card of your library, then exiles it face down" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      let s2 := lower (cleanClause sents[idx + 2])
      let s3 := lower (cleanClause sents[idx + 3])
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

  -- 2c6b. 3-sentence `Gonti, Night Minister`:
  -- `"its controller looks at the top card of that opponent's library and exiles it face down.
  --   They may play that card for as long as it remains exiled. Mana of any type can be spent to cast a spell this way."`
  if sLow == "its controller looks at the top card of that opponent's library and exiles it face down" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "they may play that card for as long as it remains exiled" &&
          s2.startsWith "mana of any type can be spent" then
        let gp : GrantPlayPermSpec := {
          duration := .whileInZone .this .exile
          landsAllowed := true
          anyManaColor := true
          beneficiary? := some (.controllerOf .triggerSubject)
        }
        let oppP : PlayerExpr := ctx.triggerPlayerRole?.getD (.triggerPlayer .damagedPlayer)
        return some {
          ctx := { ctx with lastPlayer? := some (.controllerOf .triggerSubject) }
          steps := steps.push (none, .moveZone (.topOfLibrary oppP (.const 1)) .exile .exile {
            enterFaceDown := true
            grantPlayPerm? := some gp
          })
          idx := idx + 3
        }

  -- 2c7. 3-sentence `Ensign Pavel Chekov`
  if let some exTail := sl.dropPrefixLow? "each opponent exiles the top x cards of their library, where x is " then
    if h2 : idx + 2 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      let s2 := lower (cleanClause sents[idx + 2])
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

  return none

/-- Sections 2d–2d1c: opponent-reveal discard/exile, Council's dilemma, and Sylvan Library. -/
@[noinline] private def tryParseHandAndCounterMultiIdiomB?
    (qp : QuotedAbilityParsers) (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 2c9. `Oildeep Gearhulk` & `Cracked Skull`: `"look at target player's hand. You may choose a [nonland] card from it. [If you do, ]that player discards that card[, then draws a card]."`
  if let some handTail := sl.dropPrefixLow? "look at " then
    if let some whoRaw := dropSuffixCI? handTail " hand" then
      if h2 : idx + 2 < sents.size then
        let s1 := cleanClause sents[idx + 1]
        let s1Low := lower s1
        let s2Low := lower (cleanClause sents[idx + 2])
        if s1Low == "you may choose a card from it" &&
            (s2Low == "if you do, that player discards that card, then draws a card" ||
             s2Low == "if you do, that player discards it, then draws a card") then
          if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
            let (vDisc, ctx2) := ctx1.allocVar
            let ch : MoveChoiceSpec := { chooser := .player .you, count := .upTo (.const 1), revealFirst := true }
            let discI := Instruction.moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard { choice? := some ch }
            let drawI := Instruction.ifCond (.stepSucceeded vDisc) (.player (.drawCards who (.const 1))) .noop
            return some {
              ctx := { ctx2 with lastPlayer? := some who }
              steps := steps.push (some vDisc, discI) |>.push (none, drawI)
              idx := idx + 3
            }
        if let some chooseRest := dropPrefixCI? s1 "you may choose " then
          if s2Low == "if you do, that player reveals the chosen card, puts it on the bottom of their library, then draws a card" ||
              s2Low == "if you do, that player puts it on the bottom of their library, then draws a card" then
            if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
              let whatRaw := (dropSuffixCI? chooseRest " from it").getD chooseRest
              let whatClean := ((dropPrefixCI? whatRaw "a ").orElse fun _ => dropPrefixCI? whatRaw "an ") |>.getD whatRaw
              let whatCore := (dropSuffixCI? whatClean " card").getD whatClean
              let pred : ObjectPred :=
                if whatCore.isEmpty || lower whatCore == "card" then .anyObject
                else (parseNounPhrase (whatCore ++ " card")).map (·.filter.pred) |>.getD .anyObject
              let (vBot, ctx2) := ctx1.allocVar
              let ch : MoveChoiceSpec := { chooser := .player .you, count := .upTo (.const 1), revealFirst := true }
              let putI := Instruction.moveZone (.inZones (.handOf who) pred) (.library .owner .bottom false) .put { choice? := some ch }
              let drawI := Instruction.ifCond (.stepSucceeded vBot) (.player (.drawCards who (.const 1))) .noop
              return some {
                ctx := { ctx2 with lastPlayer? := some who }
                steps := steps.push (some vBot, putI) |>.push (none, drawI)
                idx := idx + 3
              }
          if s2Low == "that player discards that card" || s2Low == "that player discards it" ||
              s2Low == "if you do, that player discards that card" || s2Low == "if you do, that player discards it" then
            if let some (who, ctx1) := parsePossessivePlayerWithCtx ctx whoRaw then
              let whatRaw := (dropSuffixCI? chooseRest " from it").getD chooseRest
              let whatClean := ((dropPrefixCI? whatRaw "a ").orElse fun _ => dropPrefixCI? whatRaw "an ") |>.getD whatRaw
              let whatCore := (dropSuffixCI? whatClean " card").getD whatClean
              let pred : ObjectPred :=
                if whatCore.isEmpty || lower whatCore == "card" then .anyObject
                else (parseNounPhrase (whatCore ++ " card")).map (·.filter.pred) |>.getD .anyObject
              let (vDisc, ctx2) := ctx1.allocVar
              let ch : MoveChoiceSpec := { chooser := .player .you, count := .upTo (.const 1), revealFirst := true }
              let discI := Instruction.moveZone (.inZones (.handOf who) pred) .graveyard .discard { choice? := some ch }
              return some {
                ctx := { ctx2 with lastPlayer? := some who }
                steps := steps.push (some vDisc, discI)
                idx := idx + 3
              }

  -- 2d. 3-sentence `"<opponent> reveals ... You choose <card> ... <who> discards/exiles that card."`
  -- (plus optional 4th sentence `"If an instant or sorcery card is exiled this way, ..."` on `Taster of Wares`)
  if sl.endsWithLow " reveals their hand" ||
      sLow.contains " reveals a number of cards from their hand equal to " ||
      sLow.contains " reveals x cards from their hand, where x is " ||
      (sLow.contains " reveals " && sLow.endsWith " cards from their hand") then
    if h2 : idx + 2 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      let s2 := lower (cleanClause sents[idx + 2])
      let isDiscard :=
        s2.contains "discards that card" || s2.contains "discard that card" ||
        s2.contains "discards it" || s2.contains "discards those cards" ||
        s2.contains "discard those cards"
      let isExile :=
        s2.contains "exile that card" || s2.contains "exiles that card" ||
        s2.contains "exiles it" || s2.contains "exiles those cards" ||
        s2.contains "exile those cards"
      let s1Low := lower s1
      let isOptChoose := s1Low.startsWith "you may choose " && s2.startsWith "if you do, "
      let s1AlreadyMoves := s1Low.endsWith " and exile that card" || s1Low.endsWith " and discard that card"
      if !s1AlreadyMoves && (s1Low.startsWith "you choose " || isOptChoose) && (isDiscard || isExile) then
        let revNumSplit? : Option (String × String × Bool) :=
          ((sl.splitFirstLow? " reveals a number of cards from their hand equal to ").map fun (a, b) => (a, b, false)).orElse fun _ =>
          ((sl.splitFirstLow? " reveals x cards from their hand, where x is ").map fun (a, b) => (a, b, false)).orElse fun _ =>
            (sl.dropSuffixLow? " cards from their hand").bind fun pre =>
              ((LowerSlice.of pre).splitFirstLow? " reveals ").map fun (a, b) => (a, b, true)
        if let some (whoStr, eqStr, isFixedCount) := revNumSplit? then
          if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
            if let some cnt := parseValueWithCtx ctx1 eqStr then
              let chooseCnt? : Option ValueExpr :=
                match (dropPrefixCI? s1 "you choose ").bind (fun r => dropSuffixCI? r " of them") with
                | some nStr => parseValueWithCtx ctx1 nStr
                | none => if isFixedCount then none else some (.const 1)
              if let some chooseCnt := chooseCnt? then
                let (vRev, ctx2) := ctx1.allocVar
                let revealStep : Instruction :=
                  .player (.reveal who (.inZones (.handOf who) .anyObject) (some (.exact cnt)))
                let (dest, verb) := if isExile then (DestZoneSpec.exile, ZoneVerb.exile) else (DestZoneSpec.graveyard, ZoneVerb.discard)
                let ch : MoveChoiceSpec := { chooser := .player .you, count := .exact chooseCnt }
                let moveStep : Instruction :=
                  .moveZone (.stepObjects vRev) dest verb { choice? := some ch }
                if isExile then
                  if h3 : idx + 3 < sents.size then
                    let s3 := cleanClause sents[idx + 3]
                    if let some ifRest := dropPrefixCI? s3 "if " then
                      if let some (cPart, playPart) := splitFirstUnquotedCI? ifRest ", " then
                        let (vEx, ctx3) := ctx2.allocVar
                        if let some cond := parseInstrCondition? cPart "" (some ctx3) then
                          if let some (_, gpp, ctx4) := parseGrantPlayPermClause? ctx3 playPart then
                            let afterEx : Instruction := .ifCond cond (.stack (.mayCastOrPlay (.stepObjects vEx) gpp)) .noop
                            return some {
                              ctx := ctx4
                              steps := steps.push (none, .bind vRev revealStep (.bind vEx moveStep afterEx))
                              idx := idx + 4
                            }
                return some { ctx := ctx2, steps := steps.push (none, .bind vRev revealStep moveStep), idx := idx + 3 }
        let whoStr := (sl.dropSuffixLow? " reveals their hand").getD ""
        if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
          let pfxChoose := if isOptChoose then "you may choose " else "you choose "
          let whatRaw := ((dropPrefixCI? s1 pfxChoose).bind fun r =>
            (dropSuffixCI? r " from it").orElse fun _ => some r) |>.getD "a card"
          let whatClean := ((dropPrefixCI? whatRaw "a ").orElse fun _ => dropPrefixCI? whatRaw "an ") |>.getD whatRaw
          let whatCore := (dropSuffixCI? whatClean " card").getD whatClean
          let pred : ObjectPred :=
            if whatCore.isEmpty || lower whatCore == "card" then .anyObject
            else (parseNounPhrase (whatCore ++ " card")).map (·.filter.pred) |>.getD .anyObject
          let cntR : ExprCountRange := if isOptChoose then .upTo (.const 1) else .exact (.const 1)
          let ch : MoveChoiceSpec := { chooser := .player .you, count := cntR, revealFirst := true }
          let (dest, verb) := if isExile then (DestZoneSpec.exile, ZoneVerb.exile) else (DestZoneSpec.graveyard, ZoneVerb.discard)
          let (vM, ctx2) := ctx1.allocVar
          return some { ctx := { ctx2 with lastPlayer? := some who }, steps := steps.push (some vM, .moveZone (.inZones (.handOf who) pred) dest verb { choice? := some ch }), idx := idx + 3 }

  -- 2d0. 2-sentence `"<opp> reveals their hand. You choose <card> from it and exile/discard that card."` (`Thought-Knot Seer`)
  if sl.endsWithLow " reveals their hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      let s1Low := lower s1
      let isExile := s1Low.endsWith " and exile that card"
      let isDiscard := s1Low.endsWith " and discard that card"
      if s1Low.startsWith "you choose " && (isExile || isDiscard) then
        let whoStr := (sl.dropSuffixLow? " reveals their hand").getD ""
        if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
          let sfx := if isExile then " and exile that card" else " and discard that card"
          let midRaw := ((dropPrefixCI? s1 "you choose ").bind fun r =>
            (dropSuffixCI? r sfx).bind fun r2 =>
              (dropSuffixCI? r2 " from it").orElse fun _ => some r2) |>.getD "a card"
          let whatClean := ((dropPrefixCI? midRaw "a ").orElse fun _ => dropPrefixCI? midRaw "an ") |>.getD midRaw
          let whatCore := (dropSuffixCI? whatClean " card").getD whatClean
          let pred : ObjectPred :=
            if whatCore.isEmpty || lower whatCore == "card" then .anyObject
            else (parseNounPhrase (whatCore ++ " card")).map (·.filter.pred) |>.getD .anyObject
          let ch : MoveChoiceSpec := { chooser := .player .you, count := .exact (.const 1), revealFirst := true }
          let (dest, verb) := if isExile then (DestZoneSpec.exile, ZoneVerb.exile) else (DestZoneSpec.graveyard, ZoneVerb.discard)
          return some { ctx := ctx1, steps := steps.push (none, .moveZone (.inZones (.handOf who) pred) dest verb { choice? := some ch }), idx := idx + 2 }

  -- 2d1a. 3-sentence Council's dilemma (`Expropriate`, CR 701.38) & Will of the council (`Coercive Portal`, CR 207.2c)
  if let some voteTail := sl.dropPrefixLow? "starting with you, each player votes for " then
    if h2 : idx + 2 < sents.size then
      if let some (optA, optB) := splitFirstUnquotedCI? voteTail " or " then
        let s1 := cleanClause sents[idx + 1]
        let s2 := cleanClause sents[idx + 2]
        let pfxA := s!"for each {optA} vote, "
        let pfxB := s!"for each {optB} vote, "
        match dropPrefixCI? s1 pfxA, dropPrefixCI? s2 pfxB with
        | some bodyAStr, some bodyBStr =>
          let (vVote, ctx1) := ctx.allocLoopVar
          let voteCtx : DiscourseCtx := { ctx1 with lastPlayer? := some (.stepPlayers vVote) }
          match parseSingleClause qp voteCtx bodyAStr, parseSingleClause qp voteCtx bodyBStr with
          | some (onA, _, _), some (onB, _, _) =>
            return some {
              ctx := ctx1
              steps := steps.push (none, .councilsDilemma optA optB vVote onA onB)
              idx := idx + 3
            }
          | _, _ => pure ()
        | _, _ =>
          let wPfxA := s!"if {optA} gets more votes, "
          let wPfxB := s!"if {optB} gets more votes or the vote is tied, "
          match dropPrefixCI? s1 wPfxA, dropPrefixCI? s2 wPfxB with
          | some bodyAStr, some bodyBStr =>
            match parseSingleClause qp ctx bodyAStr, parseSingleClause qp ctx bodyBStr with
            | some (onA, _, _), some (onB, _, _) =>
              return some {
                ctx
                steps := steps.push (none, .willOfTheCouncilChoice optA optB onA onB)
                idx := idx + 3
              }
            | _, _ => pure ()
          | _, _ => pure ()
    -- 2-sentence Will of the council (`Trial of a Time Lord` Ch IV: `"Starting with you, each player votes for innocent or guilty. If guilty gets more votes, ..."`)
    if h1 : idx + 1 < sents.size then
      if let some (optA, optB) := splitFirstUnquotedCI? voteTail " or " then
        let s1 := cleanClause sents[idx + 1]
        let wPfxB := s!"if {optB} gets more votes, "
        if let some bodyBStr := dropPrefixCI? s1 wPfxB then
          if let some (onB, _, ctx1) := parseSingleClause qp ctx bodyBStr then
            return some {
              ctx := ctx1
              steps := steps.push (none, .willOfTheCouncilChoice (lower (cleanClause optB)) (lower (cleanClause optA)) onB .noop)
              idx := idx + 2
            }

  -- 2d1a2. 3-sentence `Zara, Renegade Recruiter`:
  -- `"Look at defending player's hand. You may put a creature card from it onto the battlefield under your control tapped and attacking that player or a planeswalker they control. Return that creature to its owner's hand at the beginning of the next end step."`
  if sLow == "look at defending player's hand" || sLow == "look at cards in defending player's hand" ||
      sLow == "look at card in the defending player's hand" then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      let s2Low := lower (cleanClause sents[idx + 2])
      if (s1Low.startsWith "you may put a creature card from it onto the battlefield under your control tapped and attacking " ||
          s1Low.startsWith "you may put a creature card from defending player's hand onto the battlefield under your control tapped and attacking " ||
          s1Low.startsWith "you may put one from creature card in the defending player's hand onto the battlefield under your control tapped and attacking ") &&
          (s2Low == "return that creature to its owner's hand at the beginning of the next end step" ||
           s2Low == "at the beginning of the next end step, return that creature to its owner's hand" ||
           s2Low == "if you do, at the beginning of the next end step, return those cards to its owner's hand" ||
           s2Low == "at the beginning of the next end step, return those cards to its owner's hand" ||
           s2Low == "at the beginning of the next end step, return the objects from step 0 to its owner's hand" ||
           s2Low == "at the beginning of the next end step, return it to its owner's hand") then
        let (vPut, ctx1) := ctx.allocVar
        let lookI : Instruction := .player (.reveal .you (.inZones (.handOf .defendingPlayer) .anyObject) none false true)
        let putI : Instruction :=
          .moveZone (.inZones (.handOf .defendingPlayer) (.all #[.hasType .creature, .isKind .card]))
            (.battlefield .controller) .put
            { tapped := true, attacking := true, attackingPlayer? := some .defendingPlayer,
              choice? := some { chooser := .controller, count := .exact (.const 1) } }
        let retTrig : Instruction :=
          .installEffect (.createDelayedTrigger {
            pattern := .stepEachEndStep
            duration := .untilEndOfTurn
            oneShot := true
            effect := { targets := .none, body := .moveZone (.stepObjects vPut) (.hand .owner) .returnToHand {} }
          })
        return some {
          ctx := ctx1
          steps := steps.push (none, lookI) |>.push (none, .optional .you none (.bind vPut putI retTrig) .noop)
          idx := idx + 3
        }

  -- 2d1a3. 2-sentence `Mimic Vat` Imprint:
  -- `"You may exile that card. If you do, return each other card exiled with this artifact to its owner's graveyard."`
  if sLow == "you may exile that card" || sLow == "you may exile that permanent linked to this permanent" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause (replaceCardNameOutsideQuotes sents[idx + 1] ctx.cardName "this permanent"))
      if s1Low == "if you do, return each other card exiled with this artifact to its owner's graveyard" ||
          s1Low == "if you do, return each other card exiled with this permanent to its owner's graveyard" ||
          s1Low == "if you do, put a card exiled with this permanent other than those cards into its owner's graveyard" then
        let (vEx, ctx1) := ctx.allocVar
        let exI : Instruction := .moveZone (.filter .triggerSubject (.inZone .graveyard)) .exile .exile { linkToSource := true }
        let retI : Instruction := .moveZone (.diff (.linkedExile .this) (.stepObjects vEx)) .graveyard .put {}
        return some {
          ctx := ctx1
          steps := steps.push (none, .optional .you none (.bind vEx exI (.ifCond (.stepSucceeded vEx) retI .noop)) .noop)
          idx := idx + 2
        }

  -- 2d1a4. 3-sentence `Timothar, Baron of Bats`:
  -- `"You may pay {1} and exile it. If you do, create a 1/1 black Bat creature token with flying. It gains \"When this token deals combat damage to a player, sacrifice it and return the exiled card to the battlefield tapped.\""`
  if sLow == "you may pay {1} and exile it" || sLow == "you may pay {1}" ||
      sLow.startsWith "you may pay {1}. if you do," then
    let mkTimothar (nextIdx : Nat) : EffectLoopState :=
      let (vEx, ctx1) := ctx.allocVar
      let (vTok, ctx2) := ctx1.allocVar
      let batSpec : TokenSpec := .custom {
        types := #[.creature]
        subtypes := #[.bat]
        colors := ColorSet.singleton .black
        power? := some (.const 1)
        toughness? := some (.const 1)
        keywords := #[.simple .flying]
      }
      let batTrig : TriggeredAbility := {
        word := .when
        pattern := .damageDealt (.sameAs .this) (.player .any) true false
        effect := {
          body := .seq #[
            .moveZone .this .graveyard .sacrifice {},
            .moveZone (.linkedExile .this) (.battlefield .controller) .put { tapped := true }
          ]
        }
      }
      let body : Instruction :=
        .ifCond (.exists (.filter .triggerSubject (.inZone .graveyard)))
          (.optional .you (some (CostSpec.ofMana { symbols := #[.generic 1] }))
            (.bind vEx (.moveZone (.filter .triggerSubject (.inZone .graveyard)) .exile .exile {})
              (.ifCond (.stepSucceeded vEx)
                (.bind vTok (.create (.tokens .you (.const 1) batSpec { linkObjects? := some (.stepObjects vEx) }))
                  (.installEffect (.applyContinuous .indefinite (.stepObjects vTok) (.grantTriggered #[batTrig]))))
                .noop))
            .noop)
          .noop
      { ctx := ctx2, steps := steps.push (none, body), idx := nextIdx }
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      let s2Low := lower (cleanClause sents[idx + 2])
      if s1Low == "if you do, create a 1/1 black bat creature token with flying" &&
          s2Low.startsWith "it gains \"when this token deals combat damage to a player, sacrifice it and return the exiled card to the battlefield tapped" then
        return some (mkTimothar (idx + 3))
    if sLow == "you may pay {1}" || sLow.startsWith "you may pay {1}. if you do," then
      -- Canonical round-trip form (single or multi-sentence)
      let joined := String.intercalate " " ((sents.extract idx sents.size).toList.map (fun s => lower (cleanClause s)))
      if joined.contains "1/1 black bat creature token with flying" &&
          joined.contains "deals combat damage to a player" &&
          (joined.contains "exiled with this permanent" || joined.contains "linked with this permanent") then
        return some (mkTimothar sents.size)

  -- 2d1b. 3-sentence repeating life-payment token creation (`Plague of Vermin`)
  if sLow == "starting with you, each player may pay any amount of life" then
    if h2 : idx + 2 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      let s2 := cleanClause sents[idx + 2]
      if lower s1 == "repeat this process until no one pays life" then
        if let some restCreate := dropPrefixCI? s2 "each player creates " then
          if let some tokDesc0 := dropSuffixCI? restCreate " for each 1 life they paid this way" then
            let tokDescClean := ((dropPrefixCI? tokDesc0 "a ").orElse fun _ => dropPrefixCI? tokDesc0 "an ") |>.getD tokDesc0
            if let some (tokSpec, _, ctx1) := parseTokenDesc? qp ctx tokDescClean parseObjWithCtx then
              return some {
                ctx := ctx1
                steps := steps.push (none, .create (.repeatPayLifeTokens tokSpec))
                idx := idx + 3
              }

  -- 2d1c. 3-sentence `Sylvan Library` (`"you may draw two additional cards. If you do, choose two cards in your hand drawn this turn. For each of those cards, pay 4 life or put the card on top of your library."`)
  if sLow == "you may draw two additional cards" then
    if h2 : idx + 2 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      let s2 := cleanClause sents[idx + 2]
      if lower s1 == "if you do, choose two cards in your hand drawn this turn" then
        if let some bodyStr := dropPrefixCI? s2 "for each of those cards, " then
          let (v0, ctx1) := ctx.allocLoopVar
          let bodyCtx : DiscourseCtx := { ctx1 with lastSubject? := some (.stepObjects v0), lastActionVar? := some v0 }
          let normBody := bodyStr.replace "the card" "those cards"
          if let some (loopBody, _, _) := parseSingleClause qp bodyCtx normBody then
            let pool : ObjectExpr := .inZones .yourHand (.all #[.isKind .card, .history .drawnThisTurn])
            let chosenLoop : Instruction := .forEach (.chosenObjects .you pool (.exact (.const 2))) v0 loopBody
            let yesBody : Instruction := .seq #[.player (.drawCards .you (.const 2)), chosenLoop]
            return some {
              ctx := ctx1
              steps := steps.push (none, .optional .you none yesBody .noop)
              idx := idx + 3
            }

  -- 2d1d. 2-sentence `Ripples of Potential` (`"Proliferate, then choose any number of permanents you control that had a counter put on them this way. Those permanents phase out."`)
  if sLow == "proliferate, then choose any number of permanents you control that had a counter put on them this way" then
    if h1 : idx + 1 < sents.size then
      if lower (cleanClause sents[idx + 1]) == "those permanents phase out" then
        let (v0, ctx1) := ctx.allocVar
        let (v1, ctx2) := ctx1.allocVar
        let instr : Instruction :=
          .bind v0 (.player (.proliferate .you))
            (.bind v1 (.player (.chooseObjects .you (.filter (.stepObjects v0) (.controlledBy .you)) .anyNumber))
              (.permanent (.phaseOut (.stepObjects v1) none)))
        return some {
          ctx := ctx2
          steps := steps.push (none, instr)
          idx := idx + 2
        }

  -- 2d1e. 3-sentence `Braids, Arisen Nightmare` (`"You may sacrifice <pred>. If you do, each opponent may sacrifice a permanent that shares a card type with it. For each opponent who doesn't, that player loses <N> life and you draw <M> card(s)."`)
  if let some sacPart := sl.dropPrefixLow? "you may sacrifice " then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      let s2 := cleanClause sents[idx + 2]
      if s1Low == "if you do, each opponent may sacrifice a permanent that shares a card type with it" ||
          s1Low == "if you do, each opponent may sacrifice a permanent of their choice that shares a card type with it" then
        if let some penStr := dropPrefixCI? s2 "for each opponent who doesn't, " then
          let parseSacTypes (rawS : String) : Option ObjectPred :=
            if lower rawS == "an artifact, creature, enchantment, land, or planeswalker" then
              some (.any #[.hasType .artifact, .hasType .creature, .hasType .enchantment, .hasType .land, .hasType .planeswalker])
            else
              let cleaned := ((dropPrefixCI? rawS "an ").orElse fun _ => dropPrefixCI? rawS "a ") |>.getD rawS
              (parseNounPhrase cleaned).map (·.filter.pred)
          if let some sacPred := parseSacTypes sacPart then
            let (vSac, ctx1) := ctx.allocVar
            let (vOpp, ctx2) := ctx1.allocLoopVar
            let (vOppSac, ctx3) := ctx2.allocVar
            let penCtx : DiscourseCtx := { ctx3 with lastPlayer? := some (.stepPlayers vOpp) }
            if let some (penInstr, _, _) := parseSingleClause qp penCtx penStr then
              let youSac : Instruction :=
                .moveZone (.inZones .battlefield (.all #[sacPred, .controlledBy .you])) .graveyard .sacrifice
                  { choice? := some { chooser := .player .you, count := .exact (.const 1), filter? := some sacPred } }
              let oppSharePred : ObjectPred := .shares .cardType (.stepObjects vSac)
              let oppCtrl : PlayerFilter := { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers vOpp) }
              let oppSac : Instruction :=
                .moveZone (.inZones .battlefield (.all #[oppSharePred, .controlledBy oppCtrl])) .graveyard .sacrifice
                  { choice? := some { chooser := .player (.stepPlayers vOpp), count := .exact (.const 1), filter? := some oppSharePred } }
              let oppBody : Instruction :=
                .bind vOppSac (.optional (.stepPlayers vOpp) none oppSac .noop)
                  (.ifCond (.not (.stepSucceeded vOppSac)) penInstr .noop)
              let onYes : Instruction :=
                .bind vSac youSac
                  (.ifCond (.stepSucceeded vSac) (.forEach (.eachPlayer .opponent) vOpp oppBody) .noop)
              return some {
                ctx := ctx3
                steps := steps.push (none, .optional .you none onYes .noop)
                idx := idx + 3
              }

  return none

/-- Sections 2c2–2d: Cloak and Dagger, Super-Adaptoid, choose-a-counter,
Salt Vampire, Vulcan Mind-Meld, Pavel Chekov, and opponent-reveal discard/exile. -/
@[noinline] private def tryParseHandAndCounterMultiIdiom?
    (qp : QuotedAbilityParsers) (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState :=
  (tryParseHandAndCounterMultiIdiomA? sents sl st).orElse fun _ =>
  tryParseHandAndCounterMultiIdiomB? qp sents sl st

/-- Sections 2d2–2e: multi-sentence reflexive/delayed triggers, multi-sentence
`for each`, discard-count follow-ups, and `instead choose` target alt-domains. -/
private def reflDiscardPrefixes : Array String := #[
  "you discard one or more ", "you discard a ", "you discard an ",
  "you reveal a ", "you reveal an ",
  "you exile a ", "you exile an "
]

private def reflPassiveSuffixes : Array String := #[
  " are exiled", " are milled", " are discarded"
]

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
  let reflPrefix? : Option (Option ObjectPred × Bool × String) :=
    if let some r := sl.dropPrefixLow? "when one or more cards are milled this way, " then some (none, false, r)
    else if let some r := sl.dropPrefixLow? "when you do, " then
      if idx + 1 < sents.size then some (none, false, r) else none
    else if let some afterWhen := sl.dropPrefixLow? "when " then
      if let some (evPart, bodyPart) := splitFirstUnquotedCI? afterWhen " this way, " then
        let evLow := lower evPart
        if evLow == "you play a card" then none
        else if evLow.startsWith "excess damage is dealt" then
          some (none, true, bodyPart)
        else
        let filt? : Option ObjectPred :=
          let dRest? :=
            (reflDiscardPrefixes.findSome? (dropPrefixCI? evPart ·)).orElse fun _ =>
              (dropPrefixCI? evPart "one or more ").bind fun r =>
                reflPassiveSuffixes.findSome? (dropSuffixCI? r ·)
          dRest?.bind fun dRest =>
            (parseNounPhrase dRest).map fun np =>
              match np.filter.pred with
              | .isKind .card => .anyObject
              | .all ps =>
                let kept := ps.filter (· != .isKind .card)
                match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
              | other => other
        let filtClean? := match filt? with | some .anyObject => none | other => other
        some (filtClean?, false, bodyPart)
      else none
    else none
  if let some (filt?, isExcess, reflStart) := reflPrefix? then
    let reflSents : Array String := #[reflStart] ++ (sents.extract (idx + 1) sents.size).map cleanClause
    let reflJoined := String.intercalate ". " reflSents.toList
    if let some reflEff0 := recParse reflJoined {
      cardName, isTrigger := true, initLastActionVar? := ctx.lastActionVar?, initNextVarIdx := ctx.nextVarIdx
    } then
      let v := ctx.lastActionVar?.getD ⟨0⟩
      let reflEff :=
        match filt? with
        | some fp =>
          let filtCount : ValueExpr := .aggregate .count .one (.filter (.stepObjects v) fp)
          let tr : AstTransform := {
            expr := { onValueExpr := fun | .eventAmount => filtCount | other => other }
          }
          { reflEff0 with body := tr.mapInstruction reflEff0.body }
        | none => reflEff0
      let cond : Condition :=
        if isExcess then .cmp .gt (.stepMetric .excessDamage v) (.const 0)
        else
          match filt? with
          | some fp => .exists (.filter (.stepObjects v) fp)
          | none => .stepSucceeded v
      return some { st with steps := steps.push (none, .ifCond cond (mkReflexiveWhenYouDo reflEff) .noop), idx := sents.size }

  -- 2d3. Multi-sentence delayed trigger
  let nextEndStepCont : Bool :=
    match sents[idx + 1]? with
    | some n =>
      let nl := lower (cleanClause n)
      nl.startsWith "put " || nl.startsWith "if " || nl.startsWith "otherwise" ||
      nl.startsWith "when you do" ||
      nl.startsWith "you may " || nl.startsWith "until end of turn, you may" ||
      nl.startsWith "until the end of your next turn, you may"
    | none => false
  let nextStartsNewTarget : Bool :=
    match sents[idx + 1]? with
    | some n => (lower (cleanClause n)).startsWith "target "
    | none => false
  if sl.startsWithLow "until end of turn, at the beginning of " ||
      (sl.startsWithLow "until end of turn, whenever " && idx + 1 < sents.size && !nextStartsNewTarget) ||
      ((sl.startsWithLow "whenever " || sl.startsWithLow "when ") && sLow.contains " this turn, " && idx + 1 < sents.size && !nextStartsNewTarget) ||
      sl.startsWithLow "when you cast it this turn, " ||
      sl.startsWithLow "at the beginning of the next combat this turn, " ||
      sl.startsWithLow "when you next cast " ||
      sl.startsWithLow "when you cast your next " ||
      (sl.startsWithLow "at the beginning of your next " && idx + 1 < sents.size) ||
      (sl.startsWithLow "at the beginning of the next end step, " &&
        (sLow.contains "reveal cards " || sLow.contains "look at " || nextEndStepCont)) then
    let trigStr0 :=
      if let some r := sl.dropPrefixLow? "until end of turn, " then r
      else if let some r := sl.dropPrefixLow? "when you next " then
        "whenever you " ++ r.replace " this turn" ""
      else if let some r := sl.dropPrefixLow? "when you cast your next " then
        "whenever you cast a " ++ r.replace " this turn" ""
      else if sl.startsWithLow "whenever " || sl.startsWithLow "when " then
        sent.replace " this turn, " ", "
      else sent
    let (trigStr, boundSubj?) : String × Option ObjectRef :=
      let tSl := LowerSlice.of trigStr0
      if let some r := (tSl.dropPrefixLow? "when target ").orElse (fun _ => tSl.dropPrefixLow? "whenever target ") then
        let ws := splitWordsRaw r
        if hws : ws.size >= 2 then
          if ws[0].all Char.isDigit then
            match ws[0].toNat? with
            | some n =>
              if n >= 1 then
                let restT := String.intercalate " " (ws.extract 1 ws.size).toList
                let kw := if tSl.startsWithLow "when " then "when " else "whenever "
                (kw ++ "this permanent " ++ restT, some (.target (n - 1)))
              else (trigStr0, none)
            | none => (trigStr0, none)
          else (trigStr0, none)
        else (trigStr0, none)
      else
        let ref? : Option ObjectRef :=
          match ctx.lastSubject? with
          | some (.target i) => some (.target i)
          | some (.stepObjects v) => some (.stepVar v)
          | _ => none
        match ref? with
        | some ref =>
          if let some r := tSl.dropPrefixLow? "when it " then ("when this permanent " ++ r, some ref)
          else if let some r := tSl.dropPrefixLow? "whenever it " then ("whenever this permanent " ++ r, some ref)
          else if let some r := tSl.dropPrefixLow? "when that creature " then ("when this permanent " ++ r, some ref)
          else if let some r := tSl.dropPrefixLow? "whenever that creature " then ("whenever this permanent " ++ r, some ref)
          else if let some r := tSl.dropPrefixLow? "when that permanent " then ("when this permanent " ++ r, some ref)
          else if let some r := tSl.dropPrefixLow? "whenever that permanent " then ("whenever this permanent " ++ r, some ref)
          else if let some r := tSl.dropPrefixLow? "when you cast it, " then ("when you cast this spell, " ++ r, some ref)
          else if let some r := tSl.dropPrefixLow? "whenever you cast it, " then ("whenever you cast this spell, " ++ r, some ref)
          else (trigStr0, none)
        | none => (trigStr0, none)
    let hdrs := parseTriggerClauses trigStr cardName
    if let some hdr := hdrs[0]? then
      let pat0 := match boundSubj? with | some subj => substTriggerPatSubj subj hdr.pattern | none => hdr.pattern
      let rec rebindSub (v : VarId) : ObjectPred → ObjectPred
        | .all ps => .all (ps.map (rebindSub v))
        | .any ps => .any (ps.map (rebindSub v))
        | .not q => .not (rebindSub v q)
        | .hasSubtype (.fromStep _) | .hasSubtype .chosenOnSource => .hasSubtype (.fromStep v)
        | q => q
      let pat :=
        match ctx.lastActionVar?, pat0 with
        | some v, .activateAbility w pr ak po fz tr sr os sp =>
          .activateAbility w (rebindSub v pr) ak po fz tr sr os sp
        | _, _ => pat0
      let bodySents : Array String := #[hdr.effectText] ++ (sents.extract (idx + 1) sents.size).map cleanClause
      let bodyJoined := String.intercalate ". " bodySents.toList
      let isObjEventPat : Bool :=
        match pat with
        | .stepBegins .. | .playerAction .. | .gainLife .. | .loseLife .. | .stateCondition .. => false
        | _ => true
      let effLow := lower bodyJoined
      let refsOuterStep := effLow.contains "this way" || effLow.contains "the objects from step "
      let initSubj? :=
        if boundSubj?.isSome || (isObjEventPat && !refsOuterStep) then some .triggerSubject
        else ctx.lastSubject?
      if let some bodyEff0 := recParse bodyJoined {
        cardName, isTrigger := true, initLastActionVar? := ctx.lastActionVar?,
        initLastSubject? := initSubj?, initNextVarIdx := ctx.nextVarIdx
      } then
        let patHasX : Bool :=
          match pat with
          | .castSpell _ _ _ _ _ _ _ _ _ true _ _ _ => true
          | _ => false
        let bodyEff :=
          if patHasX then
            let tr : AstTransform := {
              expr := { onValueExpr := fun | .chosenX => .spellChosenX .triggerSubject | other => other }
            }
            { bodyEff0 with body := tr.mapInstruction bodyEff0.body }
          else bodyEff0
        let isOneShot := sl.startsWithLow "at the beginning of the next " ||
          sl.startsWithLow "at the beginning of your next " || sl.startsWithLow "when you next " ||
          sl.startsWithLow "when you cast your next " ||
          sl.startsWithLow "when you cast it this turn, " ||
          (sl.startsWithLow "when " && !sLow.contains " this turn, ")
        let dur : DurationExpr :=
          if sl.startsWithLow "at the beginning of your next " then .indefinite
          else .untilEndOfTurn
        return some {
          st with
          steps := steps.push (none, .installEffect (.createDelayedTrigger {
            pattern := pat
            grouping := hdr.grouping
            duration := dur
            oneShot := isOneShot
            interveningIf? := hdr.interveningIf?
            effect := bodyEff
          }))
          idx := sents.size
        }

  -- 2d4. Multi-sentence `"For each a player / an opponent, <s1>. <s2>"`
  if let some forRest := sl.dropPrefixLow? "for each " then
    if h1 : idx + 1 < sents.size then
      let nxt := cleanClause sents[idx + 1]
      let nxtLow := lower nxt
      if nxtLow.startsWith "if that player does, " || nxtLow.startsWith "if the number of those objects " ||
          nxtLow.startsWith "if the number of the objects from step " then
        if let some (iterStr0, bodyStart) := splitFirstUnquotedCI? forRest ", " then
          let iterStr := ((dropPrefixCI? iterStr0 "a ").orElse fun _ => dropPrefixCI? iterStr0 "an ") |>.getD iterStr0
          if let some pf := (parsePlayerFilter? iterStr0).orElse (fun _ => parsePlayerFilter? iterStr) then
            let (v, ctx1) := ctx.allocLoopVar
            let subJoined := bodyStart ++ ". " ++ nxt
            if let some subEff := recParse subJoined {
              cardName, isTrigger := opts.isTrigger, initLastPlayer? := some (.stepPlayers v),
              initNextVarIdx := ctx1.nextVarIdx
            } then
              return some { ctx := ctx1, steps := steps.push (none, .forEach (.eachPlayer pf) v subEff.body), idx := idx + 2 }

  -- 2d4b-ii. `Kroxa, Titan of Death's Hunger`: `"Each opponent discards a card, then each opponent who didn't discard a <pred> card this way loses <N> life."`
  if let some afterDisc := sl.dropPrefixLow? "each opponent discards a card, then each opponent who didn't discard " then
    if let some (predRaw, loseRest) := splitFirstUnquotedCI? afterDisc " this way loses " then
      if let some nStr := dropSuffixCI? loseRest " life" then
        if let some n := parseNatWord? nStr then
          let pred1 := ((dropPrefixCI? predRaw "an ").orElse fun _ => dropPrefixCI? predRaw "a ") |>.getD predRaw
          let predCore := ((dropSuffixCI? pred1 " cards").orElse fun _ => dropSuffixCI? pred1 " card") |>.getD pred1
          let filtPred : ObjectPred :=
            if lower predCore == "nonland" then .not (.hasType .land)
            else (parseNounPhrase ("a " ++ predCore)).map (·.filter.pred) |>.getD .anyObject
          let (vLoop, ctx1) := ctx.allocLoopVar
          let (vDisc, ctx2) := ctx1.allocLoopVar
          let body := Instruction.bind vDisc (Instruction.discardFixed 1 (.stepPlayers vLoop))
            (.ifCond (.cmp .lt (.aggregate .count .one (.filter (.stepObjects vDisc) filtPred)) (.const 1))
              (.life (.lose (.stepPlayers vLoop) (.const (Int.ofNat n)))) .noop)
          return some { ctx := ctx2, steps := steps.push (none, .forEach (.eachPlayer .opponent) vLoop body), idx := idx + 1 }

  -- 2d4b. `"Each opponent discards <N> cards. For each opponent who didn't discard <M> <pred> cards this way, <follow>."`
  if let some discRest := sl.dropPrefixLow? "each opponent discards " then
    if h1 : idx + 1 < sents.size then
      let nxt := cleanClause sents[idx + 1]
      if let some afterWho := dropPrefixCI? nxt "for each opponent who didn't discard " then
        if let some (reqStr, followStr) := splitFirstUnquotedCI? afterWho " this way, " then
          let nStr := ((dropSuffixCI? discRest " cards").orElse fun _ => dropSuffixCI? discRest " card") |>.getD discRest
          if let some n := parseNatWord? nStr then
            let ws := splitWordsRaw reqStr
            if hws : ws.size >= 2 then
              if let some m := parseNatWord? ws[0] then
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

  -- 2d4c. Multi-sentence `"sacrifice it / you may sacrifice it. If you do, <s1>. <s2>..."` (`Glorious Purpose`)
  if (sLow == "sacrifice it" || sLow == "sacrifice this permanent" || sLow == "sacrifice this enchantment" ||
      sLow == "you may sacrifice it" || sLow == "you may sacrifice this permanent" || sLow == "you may sacrifice this enchantment") &&
      idx + 2 < sents.size then
    if let some s1 := sents[idx + 1]? then
      if let some afterIfDo := dropPrefixCI? (cleanClause s1) "if you do, " then
        let restSents := #[afterIfDo] ++ (sents.extract (idx + 2) sents.size).map cleanClause
        let restJoined := String.intercalate ". " restSents.toList
        if let some (sacI, _, ctx1) := parseSingleClause qp ctx sent then
          let (vSac, ctx2) := ctx1.allocVar
          if let some restEff := recParse restJoined {
            cardName, isTrigger := opts.isTrigger, initNextVarIdx := ctx2.nextVarIdx,
            initLastActionVar? := some vSac, initLastSubject? := ctx2.lastSubject?,
            initLastPlayer? := ctx2.lastPlayer?
          } then
            if restEff.targets == .none then
              return some {
                ctx := ctx2
                steps := steps.push (some vSac, sacI) |>.push (none, .ifCond (.stepSucceeded vSac) restEff.body .noop)
                idx := sents.size
              }

  -- 2e. `"If <castPred>, instead choose <altTarget>."`
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (condStr, insteadRest) := splitFirstUnquotedCI? ifRest ", instead choose " then
      if let some cond := parseInstrCondition? condStr cardName (some ctx) then
        if let some altSlot := parseTargetSlot insteadRest then
          if hslots : 0 < ctx.slots.size then
            let lastI := ctx.slots.size - 1
            return some {
              st with
              ctx := { ctx with slots := ctx.slots.set lastI { ctx.slots[lastI] with altDomainIf? := some (cond, altSlot.domain) } (by omega) }
              idx := idx + 1
            }
  return none

/-- SLZ multi-sentence idioms covering both Gatherer Oracle text and canonical `ToOracle`
round-trip renderings (Chain of Vapor, Power Sink, Windfall, Animate Dead, Cruel Reality,
Glimpse the Impossible, Wheel of Misfortune, Garth One-Eye, Clown Car). -/
@[noinline] private def tryParseSlzMultiSentenceIdiom?
    (sents : Array String) (_sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 1. `Garth One-Eye`: 3-sentence CR 707.13 outside-the-game named copy & cast.
  if let some restNames := sl.dropPrefixLow? "choose a card name that hasn't been chosen from among " then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "create a copy of the card with the chosen name" && s2 == "you may cast the copy" then
        let parts := splitTopLevelList restNames
        let opts := parts.filterMap NamedCopyCard.ofOracle?
        if !opts.isEmpty && opts.size == parts.size then
          return some {
            st with
            steps := steps.push (none, .stack (.createNamedCopyAndMayCast opts))
            idx := idx + 3
          }

  -- 2. `Chain of Vapor`: bounce -> controller may sacrifice land -> may copy spell.
  if sLow == "return target nonland permanent to its owner's hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.contains "may sacrifice a land" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.not (.hasType .land)) }
        let tgt : ObjectExpr := .target slotIdx
        let ctrl : PlayerExpr := .controllerOf tgt
        let retI := Instruction.moveZone tgt (.hand .owner) .returnToHand {}
        let sacCost := CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasType .land)))
        let copyI := Instruction.optional ctrl none
          (.stack (.copyStackObject .this (.const 1) true (some ctrl) false)) .noop
        let sacOpt := Instruction.optional ctrl (some sacCost) copyI .noop
        let consumed :=
          if h2 : idx + 2 < sents.size then
            let s2 := lower (cleanClause sents[idx + 2])
            if s2.contains "copy this spell" || s2.contains "copy this permanent" then 3 else 2
          else 2
        if consumed == 3 || s1.contains "copy this spell" || s1.contains "copy this permanent" then
          return some {
            ctx := ctx1
            steps := steps.push (none, retI) |>.push (none, sacOpt)
            idx := idx + consumed
          }

  -- 3. `Power Sink`: counter unless controller pays {X}; if doesn't, tap all lands with mana abilities & empty pool.
  if sLow == "counter target spell unless its controller pays {x}" ||
      sLow == "target spell's controller may pay {x}" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.contains "tap all lands with mana abilities" && s1.contains "unspent mana" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .object .stack (.isKind .spell) }
        let tgt : ObjectExpr := .target slotIdx
        let ctrl : PlayerExpr := .controllerOf tgt
        let counterI := Instruction.stack (.counterStack tgt false false)
        let tapLands := Instruction.permanent (.setTapped
          (.inZones .battlefield (.all #[.hasType .land, .isKind .hasManaAbility, .controlledBy (.ofExpr ctrl)])) true)
        let emptyPool := Instruction.player (.emptyManaPool ctrl)
        let xCost := CostSpec.ofItem (.mana { symbols := #[.x] })
        let unlessI := Instruction.unlessPays ctrl xCost (.seq #[counterI, tapLands, emptyPool])
        return some { ctx := ctx1, steps := steps.push (none, unlessI), idx := idx + 2 }

  -- 4. `Windfall`: each player discards hand, then draws equal to max discarded per player.
  if sLow == "each player discards their hand, then draws cards equal to the greatest number of cards a player discarded this way" ||
      (sLow == "each player discards their hand" &&
        (sents[idx + 1]?.map (fun s => (lower (cleanClause s)).contains "greatest number of cards a player discarded this way")).getD false) then
    let consumed := if sLow.contains ", then draws " then 1 else 2
    let (vDisc, ctx1) := ctx.allocVar
    let discI := Instruction.moveZone (.inZones (.handOf .eachPlayer) .anyObject) .graveyard .discard {}
    let drawI := Instruction.player (.drawCards .eachPlayer (.stepMetric .maxMovedPerPlayer vDisc))
    return some {
      ctx := ctx1
      steps := steps.push (some vDisc, discI) |>.push (none, drawI)
      idx := idx + consumed
    }

  -- 5. `Wheel of Misfortune`: secret bid tracking all highest & non-lowest bidders.
  if sLow.startsWith "each player secretly chooses a number 0 or greater, then all players reveal those numbers simultaneously and determine the highest and lowest numbers revealed this way" then
    if h2 : idx + 2 < sents.size then
      let (vBid, ctx1) := ctx.allocVar
      let bidI := Instruction.player (.secretNumberBid .any true)
      let dmgI := Instruction.damage (.deal .this (.players (.stepPlayers vBid)) (.stepMetric .chosenNumber vBid) {})
      let discI := Instruction.moveZone (.inZones (.handOf (.stepSecondaryPlayers vBid)) .anyObject) .graveyard .discard {}
      let drawI := Instruction.player (.drawCards (.stepSecondaryPlayers vBid) (.const 7))
      let consumed :=
        if h3 : idx + 3 < sents.size then
          let s3 := lower (cleanClause sents[idx + 3])
          if s3.contains "draws seven cards" || s3.contains "draws 7 cards" then 4 else 3
        else 3
      return some {
        ctx := ctx1
        steps := steps.push (some vBid, bidI) |>.push (none, dmgI) |>.push (none, discI) |>.push (none, drawI)
        idx := idx + consumed
      }

  -- 6. `Animate Dead`: change enchant restriction, return enchanted creature card, attach, delayed LTB sacrifice.
  if (sLow.contains "enchant creature put onto the battlefield with" && sLow.contains "loses \"enchant creature card in a graveyard\"") ||
      (sLow.contains "gains \"enchant creature\"" &&
        (sents[idx + 1]?.map (fun s => (lower (cleanClause s)).startsWith "return enchanted")).getD false) then
    let (vRet, ctx1) := ctx.allocVar
    let setEnch := Instruction.installEffect (.applyContinuous (.whileInZone .this .battlefield) .this
      (.setEnchantRestriction { domain := .object .battlefield (.hasType .creature), count := .exact 1 }))
    let retI := Instruction.moveZone .attachedHost (.battlefield .controller) .put {}
    let attI := Instruction.permanent (.attach .this (.stepObjects vRet) false)
    let ltbTrig := Instruction.installEffect (.createDelayedTrigger {
      pattern := TriggerPattern.permanentLeaves (.sameAs .this)
      duration := .indefinite
      oneShot := true
      effect := { body := .moveZone (.stepObjects vRet) .graveyard .sacrifice {} }
    })
    return some {
      ctx := ctx1
      steps := steps.push (none, setEnch) |>.push (some vRet, retI) |>.push (none, attI) |>.push (none, ltbTrig)
      idx := sents.size
    }

  -- 7. `Cruel Reality`: enchanted player sacrifices creature or planeswalker; if can't, loses 5 life.
  if (sLow == "that player sacrifices a creature or planeswalker of their choice" ||
      sLow.startsWith "enchanted player sacrifices a creature or planeswalker") &&
      (sents[idx + 1]?.map (fun s =>
        let l := lower (cleanClause s)
        l.startsWith "if the player can't, " || l.startsWith "if that player can't, " ||
          l.startsWith "if they can't, " || l.startsWith "otherwise, ")).getD false then
    let (vSac, ctx1) := ctx.allocVar
    let pool := ObjectExpr.inZones .battlefield
      (.all #[.any #[.hasType .creature, .hasType .planeswalker], .controlledBy (.ofExpr .enchantedPlayer)])
    let ch : MoveChoiceSpec := { chooser := .player .enchantedPlayer, count := .exact (.const 1) }
    let sacI := Instruction.moveZone pool .graveyard .sacrifice { choice? := some ch }
    let loseI := Instruction.ifCond (.not (.stepSucceeded vSac)) (.life (.lose .enchantedPlayer (.const 5))) .noop
    return some {
      ctx := ctx1
      steps := steps.push (some vSac, sacI) |>.push (none, loseI)
      idx := idx + 2
    }

  -- 8. `Glimpse the Impossible`: exile top 3, play this turn, delayed end-step move remaining to gy + create Eldrazi Spawns.
  if sLow == "exile the top three cards of your library" || sLow == "exile the top 3 cards of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "you may play those cards this turn" || s1.startsWith "you may play those cards" ||
          s1.startsWith "you may play those objects until end of turn") &&
          s2.startsWith "at the beginning of the next end step" && s2.contains "eldrazi spawn" then
        let (vEx, ctx1) := ctx.allocVar
        let (vGy, ctx2) := ctx1.allocVar
        let exI := Instruction.moveZone (.topOfLibrary .you (.const 3)) .exile .exile {}
        let playI := Instruction.stack (.mayCastOrPlay (.stepObjects vEx) { duration := .untilEndOfTurn, landsAllowed := true })
        let spawnTok : TokenSpec := .custom {
          types := #[.creature]
          subtypes := #[.eldrazi, .spawn]
          colors := ColorSet.empty
          power? := some (.const 0)
          toughness? := some (.const 1)
          abilities := #[.activated {
            cost := CostSpec.ofItem (.sacrifice (.exact 1) .self)
            effect := { body := .player (.addMana .you { spec := .sequence #[(.colorless, .const 1)] }) }
          }]
        }
        let stillExiled : ObjectExpr :=
          .inZones { zones := #[.exile], owner := .any } (.sameAs (.stepVar vEx))
        let gyMove := Instruction.moveZone stillExiled .graveyard .put {}
        let createSpawns := Instruction.create (.tokens .you (.stepMetric .movedCount vGy) spawnTok {})
        let dt := Instruction.installEffect (.createDelayedTrigger {
          pattern := .stepBegins .end (.player .any)
          duration := .untilEndOfTurn
          oneShot := true
          interveningIf? := some (.exists stillExiled)
          effect := { body := .bind vGy gyMove createSpawns }
        })
        let consumed :=
          if h3 : idx + 3 < sents.size then
            if (lower (cleanClause sents[idx + 3])).startsWith "those tokens have " then 4 else 3
          else 3
        return some {
          ctx := ctx2
          steps := steps.push (some vEx, exI) |>.push (none, playI) |>.push (none, dt)
          idx := idx + consumed
        }

  -- 9. `Clown Car`: roll X six-sided dice; odd -> 1/1 white Clown Robot token; even -> +1/+1 counter on this Vehicle.
  if sLow == "roll x six-sided dice" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1.contains "odd result" || s1.contains "odd results") &&
          (s2.contains "even result" || s2.contains "even results") then
        let (vRoll, ctx1) := ctx.allocVar
        let rollI := Instruction.player (.rollDie .you 6 .chosenX)
        let clownTok : TokenSpec := .custom {
          types := #[.artifact, .creature]
          subtypes := #[.clown, .robot]
          colors := ColorSet.singleton .white
          power? := some (.const 1)
          toughness? := some (.const 1)
        }
        let tokI := Instruction.create (.tokens .you (.stepMetric .oddCount vRoll) clownTok {})
        let ctrI := Instruction.permanent (.modifyCounters (.put .plusOnePlusOne (.stepMetric .evenCount vRoll)) .this)
        return some {
          ctx := ctx1
          steps := steps.push (some vRoll, rollI) |>.push (none, tokI) |>.push (none, ctrI)
          idx := idx + 3
        }

  return none

/-- SOC multi-sentence idioms covering both Gatherer Oracle text and canonical `ToOracle`
round-trip renderings (Inkshield, Channel, Mirrorwing Dragon, Brudiclad, Claim Jumper,
Fateful Tempest, Hofri Ghostforge, Keen Duelist, Oversimplify). -/
@[noinline] private def tryParseSocMultiSentenceIdiom? (qp : QuotedAbilityParsers)
    (opts : EffectParseOpts) (sents : Array String) (_sent : String) (sl : LowerSlice)
    (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low
  let cardName := opts.cardName

  -- 0a. `Ad Nauseam`: Reveal the top card of your library and put that card into your hand. You lose life equal to its mana value. You may repeat this process any number of times.
  if sLow == "reveal the top card of your library and put that card into your hand" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "you lose life equal to its mana value" &&
          s2 == "you may repeat this process any number of times" then
        let (vCard, ctx1) := ctx.allocVar
        let (vRep, ctx2) := ctx1.allocVar
        let stepBody : Instruction :=
          .bind vCard
            (.player (.inspectLibrary {
              source := .topCards .you (.const 1) true
              action := .moveAll (.hand .controller) {} .anyObject
              rest := .leaveInPlace
            }))
            (.life (.lose .you (.objectStat .manaValue (.stepObjects vCard))))
        let cond : Condition := .cmp .gt (.playerMetric .librarySize .you) (.const 0)
        return some {
          ctx := ctx2
          steps := steps.push (none, .repeatWhile cond vRep stepBody true)
          idx := idx + 3
        }
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "you lose life equal to its mana value" then
        let (vCard, ctx1) := ctx.allocVar
        let stepBody : Instruction :=
          .bind vCard
            (.player (.inspectLibrary {
              source := .topCards .you (.const 1) true
              action := .moveAll (.hand .controller) {} .anyObject
              rest := .leaveInPlace
            }))
            (.life (.lose .you (.objectStat .manaValue (.stepObjects vCard))))
        return some {
          ctx := ctx1
          steps := steps.push (none, stepBody)
          idx := idx + 2
        }
      if s1 == "each opponent loses life equal to that card's mana value" ||
          s1 == "each opponent loses life equal to its mana value" then
        let (vCard, ctx1) := ctx.allocVar
        let stepBody : Instruction :=
          .bind vCard
            (.player (.inspectLibrary {
              source := .topCards .you (.const 1) true
              action := .moveAll (.hand .controller) {} .anyObject
              rest := .leaveInPlace
            }))
            (.life (.lose .opponents (.objectStat .manaValue (.stepObjects vCard))))
        return some {
          ctx := ctx1
          steps := steps.push (none, stepBody)
          idx := idx + 2
        }

  -- 0b. `Deflecting Palm`: The next time a source of your choice would deal damage to you this turn, prevent that damage. If damage is prevented this way, <self> deals that much damage to that source's controller.
  if sLow == "the next time a source of your choice would deal damage to you this turn, prevent that damage" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (replaceCardNameOutsideQuotes sents[idx + 1] cardName "this spell"))
      if s1 == "if damage is prevented this way, this spell deals that much damage to that source's controller" ||
          s1 == "if damage is prevented this way, this permanent deals that much damage to that source's controller" then
        let (vSrc, ctx1) := ctx.allocLoopVar
        let repl : StaticReplacementSpec :=
          .preventDamageToPlayer .you none false (some (.sameAs (.stepVar vSrc))) none false none true true
        let publicZones : ZoneSetSpec :=
          { zones := #[.battlefield, .stack, .graveyard, .exile, .command], owner := .any }
        let body : Instruction :=
          .forEach (.chosenObjects .you (.inZones publicZones (.isKind .damageSource)) (.exact (.const 1))) vSrc
            (.installEffect (.applyReplacement .untilEndOfTurn repl))
        return some {
          ctx := ctx1
          steps := steps.push (none, body)
          idx := idx + 2
        }

  -- 0c. `Winds of Abandon`: For each creature exiled this way, its controller searches their library for a basic land card. Those players put those cards onto the battlefield tapped, then shuffle.
  if sLow == "for each creature exiled this way, its controller searches their library for a basic land card" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "those players put those cards onto the battlefield tapped, then shuffle" then
        let some vEx := ctx.lastActionVar? | return none
        let (vObj, ctx1) := ctx.allocLoopVar
        let ctrlExpr : PlayerExpr := .controllerOf (.stepObjects vObj)
        let searchStep : Instruction :=
          .player (.searchLibrary {
            searcher := ctrlExpr
            zones := .libraryOf ctrlExpr
            filter := .all #[.hasSupertype .basic, .hasType .land]
            count := .upTo (.const 1)
            dest := .battlefield .controller
            mods := { tapped := true }
            shuffle := true
          })
        return some {
          ctx := ctx1
          steps := steps.push (none, .forEach (.eachObject (.stepObjects vEx)) vObj searchStep)
          idx := idx + 2
        }

  -- 1. `Inkshield`: Prevent all combat damage that would be dealt to you [this turn]. For each 1 damage prevented this way, create <token>[ until end of turn].
  if sLow == "prevent all combat damage that would be dealt to you this turn" ||
      sLow == "prevent all combat damage that would be dealt to you" then
    if h1 : idx + 1 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      if let some tokTail0 := dropPrefixCI? s1 "for each 1 damage prevented this way, create " then
        let tokTail1 := (dropSuffixCI? tokTail0 " until end of turn").getD tokTail0
        let tokTail := ((dropPrefixCI? tokTail1 "a ").orElse fun _ => dropPrefixCI? tokTail1 "an ") |>.getD tokTail1
        if let some (tokSpec, _, _) := parseTokenDesc? qp ctx tokTail parseObjWithCtx then
          return some {
            st with
            steps := steps.push (none, .installEffect (.applyReplacement .untilEndOfTurn (.preventDamageCreateTokens .you true tokSpec)))
            idx := idx + 2
          }

  -- 2. `Channel` (`Yavimaya Bloomsage`): Until end of turn, any time you could activate a mana ability, you may pay 1 life. If you do, add {C}.
  if sLow == "until end of turn, any time you could activate a mana ability, you may pay 1 life" ||
      sLow == "any time you could activate a mana ability, you may pay 1 life" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you do, add {c}" || s1 == "if you do, add {c} until end of turn" then
        return some {
          st with
          steps := steps.push (none, .installEffect (.applyRule .untilEndOfTurn (.player (.payLifeForColorlessAsManaAbility .you))))
          idx := idx + 2
        }

  -- 3. `Mirrorwing Dragon` / `Zada, Hedron Grinder` / `Agrus Kos, Eternal Soldier`:
  -- `[that player copies / copy] that spell/ability for each <filter> that [the] spell/ability could target. Each copy targets a different one of those creatures/permanents.`
  if let some (tail, isAb) :=
      ((sl.dropPrefixLow? "copy that ability for each ").map (·, true)).orElse
        (fun _ => (sl.dropPrefixLow? "copy that spell for each ").map (·, false)) then
    let filterStr? :=
      if isAb then
        (dropSuffixCI? tail " that ability could target").orElse fun _ => dropSuffixCI? tail " that the ability could target"
      else
        (dropSuffixCI? tail " that the spell could target").orElse fun _ => dropSuffixCI? tail " that spell could target"
    if let some filterStr := filterStr? then
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause sents[idx + 1])
        if s1.startsWith "each copy targets a different one of those " then
          if let some np := parseNounPhrase filterStr then
            return some {
              ctx
              steps := steps.push (none, .stack (.copyStackObject .triggerSubject (.const 1) false none false false none (some np.filter) isAb))
              idx := idx + 2
            }
  if let some (whoStr, tail) := sl.splitFirstLow? " copies that spell for each " then
    if let some filterStr := (dropSuffixCI? tail " that the spell could target").orElse
        (fun _ => dropSuffixCI? tail " that spell could target") then
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause sents[idx + 1])
        if s1.startsWith "each copy targets a different one of those " then
          match parsePlayerWithCtx ctx whoStr, parseNounPhrase filterStr with
          | some (copier, ctx1), some np =>
            return some {
              ctx := ctx1
              steps := steps.push (none, .stack (.copyStackObject .triggerSubject (.const 1) false (some copier) false false none (some np.filter) false))
              idx := idx + 2
            }
          | _, _ => pure ()

  -- 4. `Brudiclad, Telchor Engineer`: [Then ]you may choose a token you control. If you do, each other token you control becomes a copy of that token.
  if sLow == "then you may choose a token you control" || sLow == "you may choose a token you control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you do, each other token you control becomes a copy of that token" then
        let (vTok, ctx1) := ctx.allocLoopVar
        let tokPool : ObjectExpr := .inZones .battlefield (.all #[.isToken true, .controlledBy .you])
        let otherToks : ObjectExpr := .inZones .battlefield (.all #[.otherThan (.stepVar vTok), .isToken true, .controlledBy .you])
        let body := Instruction.forEach (.chosenObjects .you tokPool (.exact (.const 1))) vTok
          (.installEffect (.applyContinuous .indefinite otherToks (.becomeCopyOf (.stepObjects vTok) #[])))
        return some { ctx := ctx1, steps := steps.push (none, .optional .you none body .noop), idx := idx + 2 }
  if (sLow.startsWith "you may you choose a of tokens you control, then for each of them, " ||
      sLow.startsWith "you may you choose one of token you control, then for each of them, ") &&
      (sLow.contains "become a copy of" || sLow.contains "becomes a copy of") then
    let (vTok, ctx1) := ctx.allocLoopVar
    let tokPool : ObjectExpr := .inZones .battlefield (.all #[.isToken true, .controlledBy .you])
    let otherToks : ObjectExpr := .inZones .battlefield (.all #[.otherThan (.stepVar vTok), .isToken true, .controlledBy .you])
    let body := Instruction.forEach (.chosenObjects .you tokPool (.exact (.const 1))) vTok
      (.installEffect (.applyContinuous .indefinite otherToks (.becomeCopyOf (.stepObjects vTok) #[])))
    return some { ctx := ctx1, steps := steps.push (none, .optional .you none body .noop), idx := idx + 1 }

  -- 5. `Claim Jumper`: you may <search>. Then if <cond>, repeat this process once. If you search your library this way, shuffle.
  if let some mayRest := sl.dropPrefixLow? "you may " then
    if (lower mayRest).startsWith "search " then
      if h2 : idx + 2 < sents.size then
        let s1 := cleanClause (sents[idx + 1]'(by omega))
        let s2 := lower (cleanClause sents[idx + 2])
        if let some afterThenIf := dropPrefixCI? s1 "then if " then
          if let some condStr := dropSuffixCI? afterThenIf ", repeat this process once" then
            if s2 == "if you search your library this way, shuffle" || s2 == "if you searched your library this way, shuffle" then
              match parseInstrCondition? condStr cardName (some ctx),
                    parseSearchLibrarySeq? ctx #[mayRest] 0 with
              | some cond, some (.player (.searchLibrary sp0), _, ctx1) =>
                let sp := { sp0 with shuffle := false }
                let (v1, ctx2) := ctx1.allocVar
                let (v2, ctx3) := ctx2.allocVar
                let optSearch : Instruction := .optional .you none (.player (.searchLibrary sp)) .noop
                let condSearch : Instruction := .ifCond cond optSearch .noop
                let shufI : Instruction := .ifCond (.any #[.stepSucceeded v1, .stepSucceeded v2]) (.player (.shuffle .you)) .noop
                return some {
                  ctx := ctx3
                  steps := steps.push (some v1, optSearch) |>.push (some v2, condSearch) |>.push (none, shufI)
                  idx := idx + 3
                }
              | _, _ => pure ()

  -- 6. `Fateful Tempest`: batched Council's dilemma (Gatherer 4-sentence & canonical 5-sentence)
  if sLow == "starting with you, each player votes for past or present" then
    let mkFateful (cIn : DiscourseCtx) : Instruction × DiscourseCtx :=
      let (vVote, c1) := cIn.allocLoopVar
      let (vMill, c2) := c1.allocVar
      let voteCount : ValueExpr := .stepMetric .chosenNumber vVote
      let onPast : Instruction :=
        .bind vMill (Instruction.mill voteCount .you)
          (.damage (.deal .this (.players .opponents) (.aggregate .sum (.stat .manaValue) (.stepObjects vMill)) {}))
      let onPresent : Instruction :=
        .moveZone (.topOfLibrary .you voteCount) .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfNextTurnOf .you, landsAllowed := true } }
      (.councilsDilemma "past" "present" vVote onPast onPresent true, c2)
    if h4 : idx + 4 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      let s4 := lower (cleanClause sents[idx + 4])
      if s1.startsWith "for past votes, " && s2.contains "damage to each opponent" &&
          s3.startsWith "for present votes, " && s4.contains "until the end of your next turn" then
        let (instr, ctx1) := mkFateful ctx
        return some { ctx := ctx1, steps := steps.push (none, instr), idx := idx + 5 }
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause sents[idx + 3])
      if s1.contains "mill a card for each past vote" && s2.contains "exile the top card of your library for each present vote" &&
            s3.contains "until the end of your next turn, you may play the exiled cards" then
        let (instr, ctx1) := mkFateful ctx
        return some { ctx := ctx1, steps := steps.push (none, instr), idx := idx + 4 }

  -- 6b. `Selvala's Stampede`: batched Council's dilemma (`wild` / `free`)
  if sLow == "starting with you, each player votes for wild or free" then
    let mkSelvala (cIn : DiscourseCtx) : Instruction × DiscourseCtx :=
      let (vVote, c1) := cIn.allocLoopVar
      let voteCount : ValueExpr := .stepMetric .chosenNumber vVote
      let onWild : Instruction := .player (.inspectLibrary {
        source := .revealUntil .you (.hasType .creature) voteCount false
        action := .moveAll (.battlefield .controller) {}
        rest := .shuffleIntoLibrary
      })
      let onFree : Instruction := .moveZone (.inZones .yourHand (.isKind .permanentCard)) (.battlefield .controller) .put
        { choice? := some { chooser := .controller, count := .upTo voteCount } }
      (.councilsDilemma "wild" "free" vVote onWild onFree true, c1)
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause sents[idx + 3])
      if (s1.startsWith "for wild votes, " && s3.startsWith "for free votes, ") ||
          (s1.contains "reveal cards from the top of your library until you reveal a creature card for each wild vote" &&
           s3.contains "permanent card from your hand onto the battlefield for each free vote") then
        let (instr, ctx1) := mkSelvala ctx
        return some { ctx := ctx1, steps := steps.push (none, instr), idx := idx + 4 }
    if h4 : idx + 4 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s4 := lower (cleanClause sents[idx + 4])
      if s1.startsWith "for wild votes, " && s4.startsWith "for free votes, " then
        let (instr, ctx1) := mkSelvala ctx
        return some { ctx := ctx1, steps := steps.push (none, instr), idx := idx + 5 }

  -- 6b2. `Emissary Green`: batched Council's dilemma (`profit` / `security`)
  if sLow == "starting with you, each player votes for profit or security" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      let isOrig :=
        s1 == "you create a number of treasure tokens equal to twice the number of profit votes" &&
        s2 == "put a number of +1/+1 counters on each creature you control equal to the number of security votes"
      let isCanon :=
        s1 == "for profit votes, create a number of treasure tokens equal to twice the chosen number" &&
        s2 == "for security votes, put the chosen number +1/+1 counters on each creature you control"
      if isOrig || isCanon then
        let (vVote, c1) := ctx.allocLoopVar
        let voteCount : ValueExpr := .stepMetric .chosenNumber vVote
        let onProfit : Instruction :=
          .create (.tokens .you (.binary .mul (.const 2) voteCount) (.predefined .treasure #[]) {})
        let onSecurity : Instruction :=
          .permanent (.modifyCounters (.put .plusOnePlusOne voteCount)
            (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])))
        return some {
          ctx := c1
          steps := steps.push (none, .councilsDilemma "profit" "security" vVote onProfit onSecurity true)
          idx := idx + 3
        }

  -- 6c. `Tempt with Vengeance`: Tempting offer tokens (`Create <tok>. Each opponent may create <tok>. For each opponent who does, create <tok>.`)
  if let some tokRest := sl.dropPrefixLow? "create " then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1.startsWith "each opponent may create " && s2.startsWith "for each opponent who does, create " then
        let (cntExpr, descStr) : ValueExpr × String :=
          match dropPrefixCI? tokRest "x " with
          | some r => (.chosenX, r)
          | none =>
            match parseExprCountRange? tokRest with
            | some (.exact v, r) => (v, r)
            | _ => (.const 1, tokRest)
        if let some (tokSpec, em, ctx1) := parseTokenDesc? qp ctx descStr parseObjWithCtx then
          return some { ctx := ctx1, steps := steps.push (none, .create (.temptingOfferTokens cntExpr tokSpec em)), idx := idx + 3 }

  -- 6d. `Tempt with Bunnies`: Tempting offer draw + tokens (`Draw a card and create <tok>. Then each opponent may draw a card and create <tok>. For each opponent who does, you draw a card and you create <tok>.`)
  if let some afterDraw := (sl.dropPrefixLow? "draw a card and create ").orElse (fun _ => sl.dropPrefixLow? "draw one card and create ") then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1.startsWith "then each opponent may draw " || s1.startsWith "each opponent may draw ") &&
          s2.startsWith "for each opponent who does, " then
        let (cntExpr, descStr) : ValueExpr × String :=
          match parseExprCountRange? afterDraw with
          | some (.exact v, r) => (v, r)
          | _ => (.const 1, afterDraw)
        if let some (tokSpec, em, ctx1) := parseTokenDesc? qp ctx descStr parseObjWithCtx then
          return some { ctx := ctx1, steps := steps.push (none, .create (.temptingOfferTokens cntExpr tokSpec em (drawCards := 1))), idx := idx + 3 }

  -- 6e. `Tempt with Discovery`: Tempting offer library search (`Search your library for a <pred> card and put it onto the battlefield[ tapped]. Each opponent may search their library for a <pred> card and put it onto the battlefield[ tapped]. For each opponent who searches a library this way, search your library for a <pred> card and put it onto the battlefield[ tapped]. Then each player who searched a library this way shuffles.`)
  if let some searchRest := sl.dropPrefixLow? "search your library for " then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause sents[idx + 3])
      if s1.startsWith "each opponent may search their library for " &&
          s2.startsWith "for each opponent who searches a library this way, search your library for " &&
          s3 == "then each player who searched a library this way shuffles" then
        if let some (cardPart, destPart) := splitFirstUnquotedCI? searchRest " and put it " then
          if let (some np, some (dest, mods, ctx1)) := (parseNounPhrase cardPart, parseDestZoneWithMods? ctx destPart) then
            let flt : ObjectPred := match np.filter.pred with
              | .isKind .card => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
              | other => other
            return some { ctx := ctx1, steps := steps.push (none, .player (.temptingOfferSearch flt dest mods)), idx := idx + 4 }

  -- 6f. `Selvala, Explorer Returned` (Parley): `"Each player reveals the top card of their library. For each nonland card revealed this way, add {<C>} and you gain <N> life.[ Then each player draws a card.]"`
  if sLow == "each player reveals the top card of their library" then
    if h1 : idx + 1 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      if let some parleyRest := dropPrefixCI? s1 "for each nonland card revealed this way, add " then
        let (manaPart, lifeN) : String × Nat :=
          match splitFirstUnquotedCI? parleyRest " and you gain " with
          | some (mP, lP) =>
            let n := (dropSuffixCI? lP " life").bind parseNatWord? |>.getD 0
            (mP, n)
          | none => (parleyRest, 0)
        let col? : Option Color :=
          match lower (cleanClause manaPart) with
          | "{w}" => some .white | "{u}" => some .blue | "{b}" => some .black
          | "{r}" => some .red | "{g}" => some .green | _ => none
        if let some col := col? then
          let (eachDraws, cons) : Bool × Nat :=
            if h2 : idx + 2 < sents.size then
              let s2 := lower (cleanClause sents[idx + 2])
              if s2 == "then each player draws a card" || s2 == "each player draws a card" then (true, 3)
              else (false, 2)
            else (false, 2)
          return some { ctx, steps := steps.push (none, .player (.parley col lifeN eachDraws)), idx := idx + cons }

  -- 7. `Hofri Ghostforge`: Exile it / that permanent [linked to this permanent]. If you do, create a token that's a copy of ..., linking the exiled card to the token.
  if sLow == "exile it" || sLow == "exile that permanent" || sLow == "exile that permanent linked to this permanent" then
    if h1 : idx + 1 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      if let some createRest := dropPrefixCI? s1 "if you do, create " then
        let cLow := lower createRest
        if cLow.contains "return the exiled card to its owner's graveyard" ||
            cLow.contains "put a card exiled with this permanent into its owner's graveyard" then
          let (vEx, ctx1) := ctx.allocVar
          let ctxMid := { ctx1 with lastActionVar? := some vEx }
          if let some (tokSpec, mods0, ctx2) := parseTokenDesc? qp ctxMid ((dropPrefixCI? createRest "a ").getD createRest) parseObjWithCtx then
            let mods := { mods0 with linkObjects? := some (.stepObjects vEx) }
            let exObj : ObjectExpr := if ctx.isTrigger then .triggerSubject else ctx.lastSubject?.getD .this
            let body := Instruction.bind vEx
              (.moveZone exObj .exile .exile {})
              (.ifCond (.stepSucceeded vEx) (.create (.tokens .you (.const 1) tokSpec mods)) .noop)
            return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 2 }

  -- 8. `Keen Duelist`: mutual top-card reveal, cross-MV life loss, put into hands (Gatherer 3-sentence & canonical 6-sentence)
  let mkKeenDuelist (cIn : DiscourseCtx) : Array (Option VarId × Instruction) × DiscourseCtx :=
    let (slotIdx, c1) := cIn.pushTargetSlot { domain := .player .opponent }
    let opp : PlayerExpr := .target slotIdx
    let (vYou, c2) := c1.allocVar
    let (vOpp, c3) := c2.allocVar
    (#[
      (some vYou, .player (.reveal .you (.topOfLibrary .you (.const 1)))),
      (some vOpp, .player (.reveal opp (.topOfLibrary opp (.const 1)))),
      (none, .life (.lose .you (.objectStat .manaValue (.stepObjects vOpp)))),
      (none, .life (.lose opp (.objectStat .manaValue (.stepObjects vYou)))),
      (none, .moveZone (.stepObjects vYou) (.hand .owner) .put {}),
      (none, .moveZone (.stepObjects vOpp) (.hand .owner) .put {})
    ], { c3 with lastPlayer? := some opp })
  if sLow == "you and target opponent each reveal the top card of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1.contains "each lose life equal to the mana value of the card revealed by the other player" &&
          s2.contains "each put the card you revealed into your hand" then
        let (kSteps, ctx1) := mkKeenDuelist ctx
        return some { ctx := ctx1, steps := steps ++ kSteps, idx := idx + 3 }
  if sLow == "reveal the top card of your library" then
    if h5 : idx + 5 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      let s4 := lower (cleanClause (sents[idx + 4]'(by omega)))
      let s5 := lower (cleanClause sents[idx + 5])
      if (s1 == "target opponent reveals the top card of target opponent's library" ||
            s1 == "target opponent reveals the top card of that player's library") &&
          s2.contains "you lose life equal to " && s2.contains "mana value" &&
          s3.contains "that player loses life equal to " && s3.contains "mana value" &&
          s4 == "put those cards into its owner's hand" && s5.startsWith "put the objects from step " then
        let (kSteps, ctx1) := mkKeenDuelist ctx
        return some { ctx := ctx1, steps := steps ++ kSteps, idx := idx + 6 }

  -- 9. `Oversimplify`: Exile all creatures + each player creates Fractal with +1/+1 counters equal to total power of creatures they controlled exiled this way
  let mkOversimplify (cIn : DiscourseCtx) : Array (Option VarId × Instruction) × DiscourseCtx :=
    let (vEx, c1) := cIn.allocVar
    let (vP, c2) := c1.allocLoopVar
    let (vTok, c3) := c2.allocVar
    let fractalTok : TokenSpec := .custom {
      types := #[.creature]
      subtypes := #[.fractal]
      colors := ColorSet.ofList [.green, .blue]
      power? := some (.const 0)
      toughness? := some (.const 0)
    }
    let exI := Instruction.moveZone (.inZones .battlefield (.hasType .creature)) .exile .exile {}
    let createTok := Instruction.create (.tokens (.stepPlayers vP) (.const 1) fractalTok {})
    let exiledOwned := ObjectExpr.filter (.stepObjects vEx)
      (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers vP))])
    let putCtrs := Instruction.permanent (.modifyCounters
      (.put .plusOnePlusOne (.aggregate .sum (.stat .power) exiledOwned)) (.stepObjects vTok))
    let loopI := Instruction.forEach (.eachPlayer .any) vP (.bind vTok createTok putCtrs)
    (#[(some vEx, exI), (none, loopI)], c3)
  if sLow == "exile all creatures" || sLow == "exile creature" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.startsWith "each player creates a 0/0 green and blue fractal creature token and puts a number of +1/+1 counters on it equal to the total power of creatures they controlled that were exiled this way" then
        let (oSteps, ctx1) := mkOversimplify ctx
        return some { ctx := ctx1, steps := steps ++ oSteps, idx := idx + 2 }
      if h2 : idx + 2 < sents.size then
        let s2 := lower (cleanClause sents[idx + 2])
        if (s1.contains "creates a 0/0 blue and green fractal creature token" &&
            s2.contains "the total power of those objects matching creatures that player controls") then
          let (oSteps, ctx1) := mkOversimplify ctx
          return some { ctx := ctx1, steps := steps ++ oSteps, idx := idx + 3 }

  -- 10. `Bison Whistle`: Look at the top card of your library. If it's a Bison card, you may put it onto the battlefield. If it's a creature card, you may reveal it and put it into your hand. Otherwise, you may put it into your graveyard.
  if sLow == "look at the top card of your library" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause sents[idx + 3])
      let sub? : Option CardSubtype :=
        ((dropPrefixCI? s1 "if it's a ").bind fun r =>
          (dropSuffixCI? r " card, you may put it onto the battlefield").bind CardSubtype.ofOracle?)
        |>.orElse fun _ =>
          (dropPrefixCI? s1 "if there is those objects matching ").bind fun r =>
            (dropSuffixCI? r " card, you may return those cards onto the battlefield under your control").bind CardSubtype.ofOracle?
      if let some sub := sub? then
        let s2Ok :=
          s2 == "if it's a creature card, you may reveal it and put it into your hand" ||
          s2 == "if it's a creature card, you may put it into your hand" ||
          s2 == "if not (you do), if there is those objects matching creature card, you may put those cards into your hand"
        let s3Ok :=
          s3 == "otherwise, you may put it into your graveyard" ||
          s3 == "otherwise, you may put those cards into its owner's graveyard"
        if s2Ok && s3Ok then
          let (v0, c1) := ctx.allocVar
          let (v1, c2) := c1.allocVar
          let lookI : Instruction := .player (.inspectLibrary {
            source := .topCards .you (.const 1) false
            action := .none
            rest := .leaveInPlace
          })
          let putBf := Instruction.ifCond
            (.exists (.filter (.stepObjects v0) (.all #[.hasSubtype (.literal sub), .isKind .card])))
            (.optional .you none (.moveZone (.stepObjects v0) (.battlefield .controller) .put {}) .noop)
            .noop
          let putHandOrGy := Instruction.ifCond
            (.not (.stepSucceeded v1))
            (.ifCond
              (.exists (.filter (.stepObjects v0) (.all #[.hasType .creature, .isKind .card])))
              (.optional .you none (.moveZone (.stepObjects v0) (.hand .controller) .put {}) .noop)
              (.optional .you none (.moveZone (.stepObjects v0) .graveyard .put {}) .noop))
            .noop
          return some { ctx := c2, steps := steps ++ #[(some v0, lookI), (some v1, putBf), (none, putHandOrGy)], idx := idx + 4 }

  -- 11. `Descendants' Path`: Reveal the top card of your library. If it's a creature card that shares a creature type with a creature you control, you may cast it without paying its mana cost. If you don't cast it, put it on the bottom of your library.
  if sLow == "reveal the top card of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      let isOrig :=
        s1 == "if it's a creature card that shares a creature type with a creature you control, you may cast it without paying its mana cost" &&
        s2 == "if you don't cast it, put it on the bottom of your library"
      let isRt :=
        s1 == "if there is those objects matching creature card and there is a creature you control that shares a creature type with those objects, you may cast those cards now without paying their mana costs" &&
        s2 == "if not (you do), put those cards on the bottom of its owner's library"
      if isOrig || isRt then
        let (v0, c1) := ctx.allocVar
        let (v1, c2) := c1.allocVar
        let revI : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const 1) true
          action := .none
          rest := .leaveInPlace
        })
        let shareCond : Condition := .all #[
          .exists (.filter (.stepObjects v0) (.all #[.hasType .creature, .isKind .card])),
          .exists (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .shares .creatureType (.stepObjects v0)]))
        ]
        let castI : Instruction := .ifCond shareCond
          (.stack (.mayCastOrPlay (.stepObjects v0) {
            duration := .untilEndOfTurn
            landsAllowed := false
            freeCast := true
            castNow := true
          }))
          .noop
        let botI : Instruction := .ifCond (.not (.stepSucceeded v1))
          (.moveZone (.stepObjects v0) (.library .owner .bottom) .put {})
          .noop
        return some { ctx := c2, steps := steps ++ #[(some v0, revI), (some v1, castI), (none, botI)], idx := idx + 3 }

  return none

@[noinline] private def tryParseFicMultiSentenceIdiom? (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low
  let cardName := opts.cardName

  -- 12. `Judgment of Alexander`: Prevent all [combat] damage that would be dealt to <who> [this turn] [by <src>]. When/Whenever damage [from a creature] is prevented this way, <refl>.
  -- Also `New Way Forward`: The next time a source of your choice would deal damage to you this turn, prevent that damage. When damage is prevented this way, <refl>.
  if sLow == "the next time a source of your choice would deal damage to you this turn, prevent that damage" then
    if h1 : idx + 1 < sents.size then
      let s1Clean := cleanClause sents[idx + 1]
      let s1Sl := LowerSlice.of s1Clean
      let reflBody? : Option String :=
        (s1Sl.dropPrefixLow? "when damage is prevented this way, ").orElse fun _ =>
        s1Sl.dropPrefixLow? "whenever damage is prevented this way, "
      if let some reflStr := reflBody? then
        let (vSrc, ctx1) := ctx.allocLoopVar
        if let some reflEff := recParse reflStr {
          cardName, isTrigger := true, initLastSubject? := some .triggerSubject, initNextVarIdx := ctx1.nextVarIdx
        } then
          let publicZones : ZoneSetSpec :=
            { zones := #[.battlefield, .stack, .graveyard, .exile, .command], owner := .any }
          let repl : StaticReplacementSpec :=
            .preventDamageToPlayerReflexive .you none false (some (.sameAs (.stepVar vSrc))) true reflEff
          let body : Instruction :=
            .forEach (.chosenObjects .you (.inZones publicZones (.isKind .damageSource)) (.exact (.const 1))) vSrc
              (.installEffect (.applyReplacement .untilEndOfTurn repl))
          return some {
            ctx := ctx1
            steps := steps.push (none, body)
            idx := idx + 2
          }

  if sl.startsWithLow "prevent all " && (sLow.contains "damage that would be dealt to ") then
    if h1 : idx + 1 < sents.size then
      let s1Clean := cleanClause sents[idx + 1]
      let s1Sl := LowerSlice.of s1Clean
      let reflBody? : Option String :=
        (s1Sl.dropPrefixLow? "whenever damage from a creature is prevented this way, ").orElse fun _ =>
        (s1Sl.dropPrefixLow? "when damage from a creature is prevented this way, ").orElse fun _ =>
        (s1Sl.dropPrefixLow? "whenever damage is prevented this way, ").orElse fun _ =>
        s1Sl.dropPrefixLow? "when damage is prevented this way, "
      if let some reflStr := reflBody? then
        let (combatOnly, afterKind?) :=
          if let some r := sl.dropPrefixLow? "prevent all combat damage that would be dealt to " then (true, some r)
          else (false, sl.dropPrefixLow? "prevent all damage that would be dealt to ")
        if let some afterTo := afterKind? then
          let afterToClean := afterTo.replace " this turn" ""
          let (whoPart, srcPred?) : String × Option ObjectPred :=
            match splitFirstUnquotedCI? afterToClean " by " with
            | some (w, srcStr) =>
              let sp? := (parseNounPhrase srcStr).map (·.filter.pred)
              (w, sp?)
            | none => (afterToClean, none)
          if let some whoPf := parsePlayerFilter? whoPart then
            if let some reflEff := recParse reflStr {
              cardName, isTrigger := true, initNextVarIdx := ctx.nextVarIdx
            } then
              return some {
                st with
                steps := steps.push (none, .installEffect (.applyReplacement .untilEndOfTurn
                  (.preventDamageToPlayerReflexive whoPf none combatOnly srcPred? false reflEff)))
                idx := idx + 2
              }

  -- 13. `Rejoin the Fight`: [Then ][starting with the next opponent in turn order, ]each opponent chooses <np> that hasn't been chosen[ this way]. Return/Put each card chosen this way to/onto the battlefield under your control.
  let rejoinPre? : Option String :=
    let sNoThen := (sl.dropPrefixLow? "then ").getD sent
    let sNoStart := (dropPrefixCI? sNoThen "starting with the next opponent in turn order, ").getD sNoThen
    dropPrefixCI? sNoStart "each opponent chooses "
  if let some chRest := rejoinPre? then
    if let some npStr := (dropSuffixCI? chRest " that hasn't been chosen this way").orElse
        (fun _ => dropSuffixCI? chRest " that hasn't been chosen") then
      if h1 : idx + 1 < sents.size then
        let s1Low := lower (cleanClause sents[idx + 1])
        if s1Low == "return each card chosen this way to the battlefield under your control" ||
            s1Low == "put each card chosen this way onto the battlefield under your control" then
          if let some np := parseNounPhrase npStr then
            return some {
              st with
              steps := steps.push (none, .player (.eachOpponentChoosesDistinctToBattlefield np.filter.zones np.filter.pred))
              idx := idx + 2
            }

  -- 14. `Snort`: Each player/opponent may discard their hand and draw <N> cards.
  -- Guard `each player` behind a follow-up `"discarded their hand this way"` clause so standalone
  -- wheel effects (`Arc of Fortune`, `Ruin Grinder`) preserve the standard `.forEach` AST.
  if let some (oppOnly, drawRest?) :=
      if let some r := sl.dropPrefixLow? "each player may discard their hand and draw " then some (false, some r)
      else if let some r := sl.dropPrefixLow? "each opponent may discard their hand and draw " then some (true, some r)
      else none then
    let hasFollow :=
      oppOnly ||
        (sents[idx + 1]?.any fun s1 =>
          let s1Low := lower (cleanClause s1)
          s1Low.contains "discarded their hand this way" || s1Low.contains "who is that player")
    if hasFollow then
      if let some drawStr := drawRest? then
        if let some nStr := (dropSuffixCI? drawStr " cards").orElse (fun _ => dropSuffixCI? drawStr " card") then
          if let some n := parseNatWord? nStr then
            let (v, ctx1) := ctx.allocVar
            return some {
              ctx := ctx1
              steps := steps.push (some v, .player (.eachMayDiscardHandAndDraw n oppOnly))
              idx := idx + 1
            }

  -- 15. `Summon: Valefor` Ch I: Each opponent chooses <np> with the greatest mana value among creatures they control. Return those creatures to their owners' hands.
  if let some chRest := sl.dropPrefixLow? "each opponent chooses " then
    if let some npStr := dropSuffixCI? chRest " with the greatest mana value among creatures they control" then
      if h1 : idx + 1 < sents.size then
        let s1Low := lower (cleanClause sents[idx + 1])
        if s1Low == "return those creatures to their owners' hands" then
          if let some np := parseNounPhrase npStr then
            let (vP, ctx1) := ctx.allocLoopVar
            let pool : ObjectExpr := .inZones .battlefield (.all #[np.filter.pred, .controlledBy (.ofExpr (.stepPlayers vP))])
            let moveI : Instruction := .moveZone pool (.hand .owner) .returnToHand
              { choice? := some { chooser := .player (.stepPlayers vP), count := .exact (.const 1), extremeMetric? := some (true, .stat .manaValue) } }
            return some {
              ctx := ctx1
              steps := steps.push (none, .forEach (.eachPlayer .opponent) vP moveI)
              idx := idx + 2
            }

  -- 16. `Ultimate Magic: Meteor`: [If <cond>, ]for each opponent, choose <np> that player controls. Destroy the chosen permanents.
  let meteorSplit? : Option (Option Condition × String) :=
    if let some r := sl.dropPrefixLow? "for each opponent, choose " then some (none, r)
    else if let some ifRest := sl.dropPrefixLow? "if " then
      match splitFirstUnquotedCI? ifRest ", for each opponent, choose " with
      | some (condStr, chRest) => (parseInstrCondition? condStr cardName (some ctx)).map (fun c => (some c, chRest))
      | none => none
    else none
  if let some (cond?, chRest) := meteorSplit? then
    if let some npStr := dropSuffixCI? chRest " that player controls" then
      if h1 : idx + 1 < sents.size then
        let s1Low := lower (cleanClause sents[idx + 1])
        if s1Low == "destroy the chosen permanents" || s1Low == "destroy those permanents" then
          if let some np := parseNounPhrase npStr then
            let (vP, ctx1) := ctx.allocLoopVar
            let pool : ObjectExpr := .inZones .battlefield (.all #[np.filter.pred, .controlledBy (.ofExpr (.stepPlayers vP))])
            let loopI : Instruction := .forEach (.eachPlayer .opponent) vP
              (.moveZone pool .graveyard .destroy { choice? := some { chooser := .controller, count := .exact (.const 1) } })
            let finalI : Instruction := match cond? with | some c => .ifCond c loopI .noop | none => loopI
            return some { ctx := ctx1, steps := steps.push (none, finalI), idx := idx + 2 }

  -- 17. `Mog, Moogle Warrior`: Each player may discard a card. Each player who discarded a card this way draws a card.
  if sLow == "each player may discard a card" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "each player who discarded a card this way draws a card" then
        let (vDisc, ctx1) := ctx.allocVar
        let (vP, ctx2) := ctx1.allocLoopVar
        let discStep : Instruction :=
          .forEach (.eachPlayer .any) vP
            (.optional (.stepPlayers vP) none
              (.moveZone (.inZones (.handOf (.stepPlayers vP)) .anyObject) .graveyard .discard
                { choice? := some { chooser := .player (.stepPlayers vP), count := .exact (.const 1) } })
              .noop)
        let drawStep : Instruction := .player (.drawCards (.stepPlayers vDisc) (.const 1))
        return some {
          ctx := ctx2
          steps := steps ++ #[(some vDisc, discStep), (none, drawStep)]
          idx := idx + 2
        }

  -- 18. `Coin of Fate`: An opponent chooses one of the exiled cards. You put that card on the bottom of your library and return the other to the battlefield tapped.
  if sLow == "an opponent chooses one of the exiled cards" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "you put that card on the bottom of your library and return the other to the battlefield tapped" ||
          s1Low == "put that card on the bottom of your library and return the other to the battlefield tapped" then
        let (vCh, ctx1) := ctx.allocVar
        let chooseI : Instruction := .player (.chooseObjects (.chosenBy .you (.exact 1) .opponent) .costPaidObjects (.exact (.const 1)))
        let putBotI : Instruction := .moveZone (.stepObjects vCh) (.library .owner .bottom) .put {}
        let retBfI : Instruction := .moveZone (.filter .costPaidObjects (.not (.sameAs (.stepVar vCh)))) (.battlefield .controller) .put { tapped := true }
        return some {
          ctx := ctx1
          steps := steps ++ #[(some vCh, chooseI), (none, putBotI), (none, retBfI)]
          idx := idx + 2
        }

  -- 19. `Kefka, Dancing Mad`: You may cast any number of spells from among cards exiled this way without paying their mana costs. [Then ]each player who owns a spell you cast this way loses life equal to its mana value.
  if sLow == "you may cast any number of spells from among cards exiled this way without paying their mana costs" ||
      sLow == "you may cast those cards now without paying their mana costs" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      let s1NoThen := (dropPrefixCI? s1Low "then ").getD s1Low
      if s1NoThen == "each player who owns a spell you cast this way loses life equal to its mana value" then
        if let some vEx := ctx.lastActionVar? then
          let (vCast, ctx1) := ctx.allocVar
          let (vSp, ctx2) := ctx1.allocLoopVar
          let castI : Instruction := .stack (.mayCastOrPlay (.stepObjects vEx)
            { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true })
          let loseI : Instruction := .forEach (.eachObject (.stepObjects vCast)) vSp
            (.life (.lose (.ownerOf (.stepObjects vSp)) (.objectStat .manaValue (.stepObjects vSp))))
          return some {
            ctx := ctx2
            steps := steps ++ #[(some vCast, castI), (none, loseI)]
            idx := idx + 2
          }

  -- 20. `Call the Spirit Dragons`: For each color, put <ctr> on <np> of that color. [If you put <kind> counters on <N> <...> this way, you win the game.]
  if let some restCol := sl.dropPrefixLow? "for each color, put " then
    if let some (ctrPart, afterOn) := splitFirstUnquotedCI? restCol " on " then
      if let some npPart := dropSuffixCI? afterOn " of that color" then
        if let (some (kind, _), some np) := (parseCounterSpec? ctrPart, parseNounPhrase npPart) then
          let mut winIf? : Option Nat := none
          let mut adv := 1
          if h1 : idx + 1 < sents.size then
            let s1Low := lower (cleanClause sents[idx + 1])
            if let some afterOn2 := (splitFirstUnquotedCI? s1Low " counters on ").map Prod.snd then
              if let some (cntRest, _) := splitFirstUnquotedCI? afterOn2 " this way, you win the game" then
                let firstW := (splitWordsRaw cntRest)[0]?.getD ""
                if let some n := parseNatWord? firstW then
                  winIf? := some n
                  adv := 2
          return some {
            st with
            steps := steps.push (none, .permanent (.putCounterPerColor np.filter.pred kind winIf?))
            idx := idx + adv
          }

  -- 21. `Sonic Shrieker`: <src> deals <N> damage to any target and you gain <M> life. If a player is dealt damage this way, they discard <K> card(s).
  -- (plus canonical 3-sentence RT form where life gain is a separate sentence)
  if let some (dmgPart, gainPart) := sl.splitFirstLow? " and you gain " then
    if let some gainNumStr := dropSuffixCI? gainPart " life" then
      if let some gainV := parseCountVal? gainNumStr then
        if let some (srcPart, restDeals) := splitFirstUnquotedCI? dmgPart " deals " then
          if let some amtStr := dropSuffixCI? restDeals " damage to any target" then
            if isSelfObjectPhrase srcPart || lower (cleanClause srcPart) == "it" then
              if let some dmgV := parseCountVal? amtStr then
                if h1 : idx + 1 < sents.size then
                  let s1Low := lower (cleanClause sents[idx + 1])
                  if let some discRest := (dropPrefixCI? s1Low "if a player is dealt damage this way, they discard ").orElse
                      (fun _ => dropPrefixCI? s1Low "if that player is a player, that player discards ") then
                    let cntStr := ((dropSuffixCI? discRest " cards").orElse fun _ => dropSuffixCI? discRest " card") |>.getD ""
                    if let some discV := parseCountVal? cntStr then
                      let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .anyTarget .any, count := .exact 1 }
                      let (v0, ctx2) := ctx1.allocVar
                      let dmgI : Instruction := .damage (.deal .this (.targetSlot slotIdx) dmgV {})
                      let gainI : Instruction := .life (.gain .you gainV)
                      let discI : Instruction := .ifCond (.playerPred (.stepPlayers v0) .any)
                        (.moveZone (.inZones (.handOf (.stepPlayers v0)) .anyObject) .graveyard .discard
                          { choice? := some { chooser := .player (.stepPlayers v0), count := .exact discV } })
                        .noop
                      return some {
                        ctx := ctx2
                        steps := steps ++ #[(some v0, dmgI), (none, gainI), (none, discI)]
                        idx := idx + 2
                      }
  -- 21b. `Play with Fire`: <src> deals <N> damage to any target. If a player is dealt damage this way, <follow>.
  if let some (srcPart, restDeals) := sl.splitFirstLow? " deals " then
    if let some amtStr := dropSuffixCI? restDeals " damage to any target" then
      if isSelfObjectPhrase (cleanClause (replaceCardNameOutsideQuotes srcPart cardName "this permanent")) || lower (cleanClause srcPart) == "it" then
        if let some dmgV := parseCountVal? amtStr then
          if h1 : idx + 1 < sents.size then
            let s1 := cleanClause sents[idx + 1]
            let s1Sl := LowerSlice.of s1
            if let some followStr := (s1Sl.dropPrefixLow? "if a player is dealt damage this way, ").orElse
                (fun _ => s1Sl.dropPrefixLow? "if that player is a player, ") then
              let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .anyTarget .any, count := .exact 1 }
              let (v0, ctx2) := ctx1.allocVar
              if let some (followI, _, ctx3) := parseSingleClause QuotedAbilityParsers.empty { ctx2 with lastPlayer? := some (.stepPlayers v0) } followStr then
                let dmgI : Instruction := .damage (.deal .this (.targetSlot slotIdx) dmgV {})
                let condI : Instruction := .ifCond (.playerPred (.stepPlayers v0) .any) followI .noop
                return some {
                  ctx := ctx3
                  steps := steps ++ #[(some v0, dmgI), (none, condI)]
                  idx := idx + 2
                }
  if let some (srcPart, restDeals) := sl.splitFirstLow? " deals " then
    if let some amtStr := dropSuffixCI? restDeals " damage to any target" then
      if isSelfObjectPhrase srcPart || lower (cleanClause srcPart) == "it" then
        if let some dmgV := parseCountVal? amtStr then
          if h2 : idx + 2 < sents.size then
            let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
            let s2Low := lower (cleanClause sents[idx + 2])
            if let some gainRest := (dropPrefixCI? s1Low "you gain ").orElse (fun _ => dropPrefixCI? s1Low "gain ") then
              if let some gainNumStr := dropSuffixCI? gainRest " life" then
                if let some gainV := parseCountVal? gainNumStr then
                  if let some discRest := (dropPrefixCI? s2Low "if a player is dealt damage this way, they discard ").orElse
                      (fun _ => dropPrefixCI? s2Low "if that player is a player, that player discards ") then
                    let cntStr := ((dropSuffixCI? discRest " cards").orElse fun _ => dropSuffixCI? discRest " card") |>.getD ""
                    if let some discV := parseCountVal? cntStr then
                      let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .anyTarget .any, count := .exact 1 }
                      let (v0, ctx2) := ctx1.allocVar
                      let dmgI : Instruction := .damage (.deal .this (.targetSlot slotIdx) dmgV {})
                      let gainI : Instruction := .life (.gain .you gainV)
                      let discI : Instruction := .ifCond (.playerPred (.stepPlayers v0) .any)
                        (.moveZone (.inZones (.handOf (.stepPlayers v0)) .anyObject) .graveyard .discard
                          { choice? := some { chooser := .player (.stepPlayers v0), count := .exact discV } })
                        .noop
                      return some {
                        ctx := ctx2
                        steps := steps ++ #[(some v0, dmgI), (none, gainI), (none, discI)]
                        idx := idx + 3
                      }

  -- 22. `Breaching Dragonstorm`: Exile cards from the top of your library until you exile a nonland card. You may cast it without paying its mana cost if that spell's mana value is N or less. If you don't, put that card into your hand.
  if sLow == "exile cards from the top of your library until you exile a nonland card" then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause sents[idx + 2])
      let mvCap? : Option Nat :=
        if let some rest1 := dropPrefixCI? s1Low "you may cast it without paying its mana cost if that spell's mana value is " then
          (dropSuffixCI? rest1 " or less").bind parseNatWord?
        else if let some rest1 := dropPrefixCI? s1Low "if that object's mana value is " then
          (splitFirstUnquotedCI? rest1 " or less, you may cast those cards now without paying their mana costs").bind fun (nStr, _) => parseNatWord? nStr
        else if let some rest1 := dropPrefixCI? s1Low "if those objects's mana value is " then
          (splitFirstUnquotedCI? rest1 " or less, you may cast those cards now without paying their mana costs").bind fun (nStr, _) => parseNatWord? nStr
        else none
      let isPutHand :=
        s2Low == "if you don't, put that card into your hand" ||
        s2Low == "if not (you do), put those cards into your hand"
      if let some n := mvCap? then
        if isPutHand then
          let (v0, c1) := ctx.allocVar
          let (v1, c2) := c1.allocVar
          let exI : Instruction := .player (.inspectLibrary {
            source := .revealUntil .you (.not (.hasType .land)) (.const 1) true
            action := .none
            rest := .leaveInPlace
          })
          let castI : Instruction := .ifCond (.cmp .le (.objectStat .manaValue (.stepObjects v0)) (.const (Int.ofNat n)))
            (.stack (.mayCastOrPlay (.stepObjects v0) {
              duration := .untilEndOfTurn
              landsAllowed := false
              freeCast := true
              castNow := true
            }))
            .noop
          let handI : Instruction := .ifCond (.not (.stepSucceeded v1))
            (.moveZone (.stepObjects v0) (.hand .controller) .put {})
            .noop
          return some {
            ctx := c2
            steps := steps ++ #[(some v0, exI), (some v1, castI), (none, handI)]
            idx := idx + 3
          }

  -- 23. `Hellkite Courser`: You may put a commander you own from the command zone onto the battlefield. It gains haste. Return it to the command zone at the beginning of the next end step.
  if sLow.startsWith "you may put a commander you own from the command zone onto the battlefield" ||
      sLow.startsWith "you may put a commander permanent card from the command zone onto the battlefield" ||
      sLow.startsWith "you may put one from commander in your command zone onto the battlefield" then
    let mkHellkite (cIn : DiscourseCtx) : Instruction × DiscourseCtx :=
      let (v, c1) := cIn.allocVar
      let cmdPool : ObjectExpr := .inZones { zones := #[.command], owner := .ofPlayer .you } .isCommander
      let putI : Instruction := .moveZone cmdPool (.battlefield .controller) .put
        { choice? := some { chooser := .controller, count := .exact (.const 1) }, enterKeywords := #[Keyword.haste] }
      let delI : Instruction := .installEffect (.createDelayedTrigger {
        pattern := .stepBegins .end (.player .any) false
        effect := { body := .moveZone (.stepObjects v) .command .put {} }
        duration := .indefinite
        oneShot := true
      })
      (.optional .you none (.bind v putI delI) .noop, c1)
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "it gains haste" && s2.contains "command zone" && s2.contains "next end step" then
        let (instr, ctx1) := mkHellkite ctx
        return some { ctx := ctx1, steps := steps.push (none, instr), idx := idx + 3 }
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if sLow.contains "haste" && s1.contains "command zone" && s1.contains "next end step" then
        let (instr, ctx1) := mkHellkite ctx
        return some { ctx := ctx1, steps := steps.push (none, instr), idx := idx + 2 }

  -- 24. `Opportunistic Dragon`: Choose target Human or artifact an opponent controls. For as long as this creature remains on the battlefield, gain control of that permanent, it loses all abilities, and it can't attack or block.
  let mkOpportunistic (cIn : DiscourseCtx) : Instruction × DiscourseCtx :=
    let (slotIdx, ctx1) := cIn.pushTargetSlot {
      domain := .object .battlefield (.all #[.any #[.hasSubtype (.literal .human), .hasType .artifact], .controlledBy .opponent])
    }
    let mod : ContinuousModification := .all #[
      .gainControl .you,
      .loseAllAbilities,
      .applyRule (.all #[.combat (.cantAttack .self), .combat (.cantBlock .self none)])
    ]
    (.installEffect (.applyContinuous (.whileInZone .this .battlefield) (.target slotIdx) mod), ctx1)
  if sLow == "choose target human or artifact an opponent controls" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.contains "remains on the battlefield" && s1.contains "gain control of that permanent" &&
          s1.contains "loses all abilities" && s1.contains "can't attack or block" then
        let (instr, ctx1) := mkOpportunistic ctx
        return some { ctx := ctx1, steps := steps.push (none, instr), idx := idx + 2 }
  if sLow.contains "target human or artifact an opponent controls" && sLow.contains "gain control of" &&
      sLow.contains "loses all abilities" && sLow.contains "can't attack or block" &&
      sLow.contains "remains on the battlefield" then
    let (instr, ctx1) := mkOpportunistic ctx
    return some { ctx := ctx1, steps := steps.push (none, instr), idx := idx + 1 }

  -- 25. `Territorial Hellkite`: Choose an opponent at random that this creature didn't attack during your last combat. This creature attacks that player this combat if able. If you can't choose an opponent this way, tap this creature.
  if sLow == "choose an opponent at random that this creature didn't attack during your last combat" ||
      sLow == "choose an opponent at random that this permanent didn't attack during your last combat" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1.contains "attacks that player" || s1.contains "attacks that opponent") &&
          s1.contains "if able" && (s2.contains "tap this creature" || s2.contains "tap this permanent") then
        let (v, ctx1) := ctx.allocVar
        let chooseI : Instruction := .player (.choose .you (.opponentAtRandom .notAttackedByThisLastCombat))
        let atkI : Instruction := .installEffect (.applyContinuous .untilEndOfCombat .this
          (.applyRule (.combat (.attacksEachCombatIfAble .self (some (.stepPlayers v)) none))))
        let tapI : Instruction := .permanent (.setTapped .this true none)
        return some {
          ctx := ctx1
          steps := steps.push (some v, chooseI) |>.push (none, .ifCond (.stepSucceeded v) atkI tapI)
          idx := idx + 3
        }

  -- 26. `Shiko and Narset, Unified`: Copy that spell if it targets a permanent or player, and you may choose new targets for the copy. If you don't copy a spell this way, draw a card.
  let mkShiko : Instruction :=
    let cond : Condition := .any #[
      .exists (.filter .triggerSubject (.targets (.object (.inZones .battlefield .anyObject)))),
      .exists (.filter .triggerSubject (.targets (.player (.matching .anyPlayer .any))))
    ]
    .ifCond cond
      (.stack (.copyStackObject .triggerSubject (.const 1) true))
      (.player (.drawCards .you (.const 1)))
  if sLow == "copy that spell if it targets a permanent or player, and you may choose new targets for the copy" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you don't copy a spell this way, draw a card" ||
          s1 == "otherwise, draw a card" || s1 == "otherwise, draw 1 card" then
        return some { ctx, steps := steps.push (none, mkShiko), idx := idx + 2 }
  if sLow == "if it targets a permanent or player, copy that spell" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "you may choose new targets for the copy" &&
          (s2 == "otherwise, draw a card" || s2 == "otherwise, draw 1 card") then
        return some { ctx, steps := steps.push (none, mkShiko), idx := idx + 3 }

  -- 27. `Myr Battlesphere`: You may tap X untapped Myr you control. If you do, this creature gets +X/+0 until end of turn and deals X damage to the player or planeswalker it's attacking.
  if sLow == "you may tap x untapped myr you control" || sLow == "you may tap any number of untapped myr you control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.startsWith "if you do, " && s1.contains "player or planeswalker" &&
          (s1.contains "gets +x/+0" || s1.contains "gets +the number of those exiled cards/+0") then
        let tapCost := CostSpec.ofItem (.tapObjects .anyNumber (ObjectPred.andAll (rankObjectPreds #[.hasSubtype (.literal .myr), .tapped false, .controlledBy .you])))
        let cnt : ValueExpr := .aggregate .count .one .costPaidObjects
        let body : Instruction := .seq #[
          .installEffect (.applyContinuous .untilEndOfTurn .this (.modifyPT cnt (.const 0))),
          .damage (.deal .this (.defendingTargetOf .this) cnt {})
        ]
        return some { ctx, steps := steps.push (none, .optional .you (some tapCost) body .noop), idx := idx + 2 }

  -- 27b. `Urge to Feed`: You may tap any number of untapped <pred> you control. If you do, put <ctr> on each of those <pred>.
  if let some tapRest := sl.dropPrefixLow? "you may tap any number of untapped " then
    if let some predStr := dropSuffixCI? tapRest " you control" then
      if h1 : idx + 1 < sents.size then
        let s1 := cleanClause sents[idx + 1]
        if let some afterDo := (LowerSlice.of s1).dropPrefixLow? "if you do, put " then
          if let some (ctrStr, onRest) := splitFirstUnquotedCI? afterDo " on each of those " then
            let _ := onRest
            match parseNounPhrase predStr, parseCounterSpec? ctrStr with
            | some np, some (k, amt) =>
              let flat := match np.filter.pred with | .all ps => ps | p => #[p]
              let tapPred := ObjectPred.andAll (rankObjectPreds (flat ++ #[.tapped false, .controlledBy .you]))
              let tapCost := CostSpec.ofItem (.tapObjects .anyNumber tapPred)
              let body : Instruction := .permanent (.modifyCounters (.put k amt) .costPaidObjects none)
              return some { ctx, steps := steps.push (none, .optional .you (some tapCost) body .noop), idx := idx + 2 }
            | _, _ => pure ()

  -- 27c. `Gorex, the Tombshell` & `Omenpath Journey`: Choose a card at random exiled with <self> and put that card into its owner's hand / onto the battlefield tapped.
  let sNormGorex := lower (cleanClause (replaceCardNameOutsideQuotes sent cardName "this permanent"))
  if sNormGorex == "choose a card at random exiled with this permanent and put that card into its owner's hand" ||
      sNormGorex == "choose a card at random exiled with this creature and put that card into its owner's hand" then
    return some {
      ctx
      steps := steps.push (none, .moveZone (.linkedExile .this) (.hand .owner) .put
        { choice? := some { chooser := .controller, count := .exact (.const 1), atRandom := true } })
      idx := idx + 1
    }
  if sNormGorex == "choose a card at random exiled with this permanent and put it onto the battlefield tapped" ||
      sNormGorex == "choose a card at random exiled with this enchantment and put it onto the battlefield tapped" ||
      sNormGorex == "choose a card at random exiled with this permanent and put that card onto the battlefield tapped" ||
      sNormGorex == "choose a card at random exiled with this enchantment and put that card onto the battlefield tapped" ||
      sNormGorex == "choose a card at random exiled with this permanent and put that card onto the battlefield under your control tapped" ||
      sNormGorex == "choose a card at random exiled with this enchantment and put that card onto the battlefield under your control tapped" then
    return some {
      ctx
      steps := steps.push (none, .moveZone (.linkedExile .this) (.battlefield .controller) .put
        { tapped := true, choice? := some { chooser := .controller, count := .exact (.const 1), atRandom := true } })
      idx := idx + 1
    }

  -- 27d. `Memory Vessel`: Each player exiles the top N cards of their library. Until your next turn, players may play cards they exiled this way[, and they can't play cards from their hand].
  if let some topRest := sl.dropPrefixLow? "each player exiles the top " then
    let nVal? : Option ValueExpr :=
      if lower topRest == "card of their library" then some (.const 1)
      else match dropSuffixCI? topRest " cards of their library" with
        | some nStr => parseValueWithCtx ctx nStr
        | none => none
    if let some nVal := nVal? then
      if h1 : idx + 1 < sents.size then
        let s1Low := lower (cleanClause sents[idx + 1])
        let withCantPlay := s1Low == "until your next turn, players may play cards they exiled this way, and they can't play cards from their hand"
        let playOnly := s1Low == "until your next turn, players may play cards they exiled this way"
        if withCantPlay || playOnly then
          let (v0, ctx1) := ctx.allocLoopVar
          let exileLoop : Instruction := .forEach (.eachPlayer .any false) v0
            (.moveZone (.topOfLibrary (.stepPlayers v0) nVal) .exile .exile
              { grantPlayPerm? := some { duration := .untilNextTurnOf .you, landsAllowed := true, beneficiary? := some (.stepPlayers v0) } })
          let steps1 := steps.push (none, exileLoop)
          let steps2 :=
            if withCantPlay then
              steps1.push (none, .installEffect (.applyRule (.untilNextTurnOf .you) (.player (.cantPlayFromZone .any .hand))))
            else steps1
          return some { ctx := ctx1, steps := steps2, idx := idx + 2 }

  -- 28. `Curse of Opulence`: Create a Gold token. Each opponent attacking that player does the same.
  if sLow == "create a gold token" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "each opponent attacking that player does the same" ||
          (s1.contains "controls a creature attacking defending player" && s1.contains "creates a gold token") then
        let (v, ctx1) := ctx.allocLoopVar
        let atkOppFilter : PlayerFilter := {
          relation := .opponent
          pred := .controls { zones := .battlefield, pred := .all #[.hasType .creature, .combatRole (.attackingPlayer (.triggerPlayer .defendingPlayer))] } (.const 1)
        }
        let body : Instruction := .forEach (.eachPlayer atkOppFilter false) v
          (.create (.tokens (.stepPlayers v) (.const 1) (.predefined .gold #[]) {}))
        return some {
          ctx := ctx1
          steps := steps.push (none, .create (.tokens .you (.const 1) (.predefined .gold #[]) {})) |>.push (none, body)
          idx := idx + 2
        }

  -- 29. `Will of the Abzan` (mode 1): Any number of target opponents each sacrifice a creature with the greatest power among creatures that player controls and lose 3 life.
  if sLow == "any number of target opponents each sacrifice a creature with the greatest power among creatures that player controls and lose 3 life" ||
      (sLow.startsWith "for each any number of target opponents, " && sLow.contains "greatest power" && sLow.contains "loses 3 life") then
    let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent, count := .anyNumber }
    let (v, ctx2) := ctx1.allocLoopVar
    let pool : ObjectExpr := .inZones .battlefield (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v) }])
    let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := .exact (.const 1), filter? := some (.hasType .creature), extremeMetric? := some (true, .stat .power) }
    let body : Instruction := .seq #[
      .moveZone pool .graveyard .sacrifice { choice? := some ch },
      .life (.lose (.stepPlayers v) (.const 3))
    ]
    let instr : Instruction := .forEach (.eachPlayer { relation := .anyPlayer, pred := .matchesExpr (.target slotIdx) } false) v body
    return some { ctx := ctx2, steps := steps.push (none, instr), idx := idx + 1 }

  -- 30. `Transforming Flourish`: Destroy target artifact or creature you don't control. If that permanent is destroyed this way, its controller exiles cards from the top of their library until they exile a nonland card, then they may cast that card without paying its mana cost.
  if sLow == "destroy target artifact or creature you don't control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if (s1.startsWith "if that permanent is destroyed this way, its controller exiles cards from the top of their library until they exile a nonland card" ||
          s1.startsWith "if you do, exile cards from the top of its controller's library until you exile a nonland card") &&
          s1.contains "without paying" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.any #[.hasType .artifact, .hasType .creature], .not (.controlledBy .you)])
        }
        let (v0, ctx2) := ctx1.allocVar
        let (v1, ctx3) := ctx2.allocVar
        let tgt : ObjectExpr := .target slotIdx
        let ctrl : PlayerExpr := .controllerOf tgt
        let destrI : Instruction := .moveZone tgt .graveyard .destroy {}
        let exI : Instruction := .player (.inspectLibrary {
          source := .revealUntil ctrl (.not (.hasType .land)) (.const 1) true
          action := .none
          rest := .leaveInPlace
        })
        let castI : Instruction := .stack (.mayCastOrPlay (.filter (.stepObjects v1) (.not (.hasType .land))) {
          duration := .untilEndOfTurn
          landsAllowed := false
          freeCast := true
          castNow := true
          beneficiary? := some ctrl
        })
        return some {
          ctx := ctx3
          steps := steps.push (some v0, destrI) |>.push (none, .ifCond (.stepSucceeded v0) (.bind v1 exI castI) .noop)
          idx := idx + 2
        }

  return none

/-- INR multi-sentence idioms covering both official Gatherer Oracle text and canonical `ToOracle`
round-trip renderings (`Emrakul, the Promised End`, `Liliana of the Veil`, `Vexing Devil`,
`Cultivator Colossus`, `Delver of Secrets`, `Distended Mindbender`, `Duel for Dominance`). -/
@[noinline] private def tryParseInrMultiSentenceIdiom?
    (sents : Array String) (_sent : String) (sl : LowerSlice)
    (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 1. `Emrakul, the Promised End`: `"You [gain] control [of] <who> during that player's/their next turn. After that turn, that player takes an extra turn."`
  if let some rest := (sl.dropPrefixLow? "you gain control of ").orElse (fun _ => sl.dropPrefixLow? "you control ") then
    if let some whoStr := (dropSuffixCI? rest " during that player's next turn").orElse
        (fun _ => dropSuffixCI? rest " during their next turn") then
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause sents[idx + 1])
        if s1 == "after that turn, that player takes an extra turn" then
          if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
            let rule : RuleModification := .player (.controlPlayer { relation := .anyPlayer, pred := .matchesExpr who } false true)
            return some {
              ctx := { ctx1 with lastPlayer? := some who }
              steps := steps.push (none, .installEffect (.applyRule (.untilNextTurnOf who) rule))
              idx := idx + 2
            }

  -- 2. `Liliana of the Veil` −6: `"Separate all permanents <who> controls into two piles. That player sacrifices all permanents in the pile of their choice."`
  if let some sepRest := sl.dropPrefixLow? "separate all permanents " then
    if let some whoStr := dropSuffixCI? sepRest " controls into two piles" then
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause sents[idx + 1])
        if s1 == "that player sacrifices all permanents in the pile of their choice" then
          if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
            return some {
              ctx := { ctx1 with lastPlayer? := some who }
              steps := steps.push (none, .player (.separatePermanentsAndSacrificePile who .you))
              idx := idx + 2
            }

  -- 3. `Vexing Devil`: `"Any opponent may have <src> deal <amt> damage to them. If a player does, sacrifice <self>."`
  if let some vdRest := sl.dropPrefixLow? "any opponent may have " then
    if let some (srcStr, dmgTail) := splitFirstUnquotedCI? vdRest " deal " then
      if let some amtStr := dropSuffixCI? dmgTail " damage to them" then
        if h1 : idx + 1 < sents.size then
          let s1 := lower (cleanClause sents[idx + 1])
          if s1.startsWith "if a player does, sacrifice " || s1.startsWith "if you do, sacrifice " then
            match parseObjWithCtx ctx srcStr, parseValueWithCtx ctx amtStr with
            | some (srcObj, ctx1), some amtV =>
              let (vDmg, ctx2) := ctx1.allocVar
              let dmgI : Instruction := .player (.anyOpponentMayTakeDamage srcObj amtV)
              let sacI : Instruction := .ifCond (.stepSucceeded vDmg) (Instruction.sacrifice .this) .noop
              return some {
                ctx := ctx2
                steps := steps.push (some vDmg, dmgI) |>.push (none, sacI)
                idx := idx + 2
              }
            | _, _ => pure ()

  -- 4. `Cultivator Colossus`: `"You may put a land card from your hand onto the battlefield tapped. If you do, draw a card and repeat this process."`
  -- (plus canonical round-trip `"You may put a land card from your hand onto the battlefield tapped; if you do, draw a card. If you do, repeat this process."`)
  if sLow == "you may put a land card from your hand onto the battlefield tapped" ||
      sLow == "you may put a land card from your hand onto the battlefield tapped; if you do, draw a card" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you do, draw a card and repeat this process" || s1 == "if you do, repeat this process" then
        let (vLoop, ctx1) := ctx.allocLoopVar
        let putLandI : Instruction :=
          .optional .you none
            (.moveZone (.inZones .yourHand (.all #[.hasType .land, .isKind .card])) (.battlefield .controller) .put
              { tapped := true, choice? := some { chooser := .controller, count := .exact (.const 1) } })
            .noop
        let stepBody : Instruction :=
          .bind vLoop putLandI (.ifCond (.stepSucceeded vLoop) (.player (.drawCards .you (.const 1))) .noop)
        return some {
          ctx := ctx1
          steps := steps.push (none, .repeatWhile (.stepSucceeded vLoop) vLoop stepBody false)
          idx := idx + 2
        }

  -- 5. `Delver of Secrets`: `"Look at the top card of your library. You may reveal that card. If an instant or sorcery card is revealed this way, transform this creature."`
  -- and `Fisher's Talent` Level 1: `"Look at the top card of your library. You may reveal it if it's a land card. Create a <tok> if you revealed it this way."`
  if sLow == "look at the top card of your library" then
    if h2 : idx + 2 < sents.size then
      let s1Orig := cleanClause (sents[idx + 1]'(by omega))
      let s1 := lower s1Orig
      let s2Orig := cleanClause sents[idx + 2]
      let s2 := lower s2Orig
      let fishRevealTokStr? : Option String :=
        if s1 == "you may reveal it if it's a land card" || s1 == "you may reveal it if it is a land card" then
          (dropPrefixCI? s2Orig "create ").bind (fun c => dropSuffixCI? c " if you revealed it this way")
        else if s1 == "if there is those objects matching land, you may reveal those cards" ||
            s1 == "if there is those objects matching land, you may reveal those objects" then
          dropPrefixCI? s2Orig "if you do, create "
        else none
      if let some tokStr0 := fishRevealTokStr? then
        let tokStr := ((dropPrefixCI? tokStr0 "an ").orElse fun _ => dropPrefixCI? tokStr0 "a ") |>.getD tokStr0
        if let some (tokSpec, mods, ctxTok) := parseTokenDesc? QuotedAbilityParsers.empty ctx tokStr parseObjWithCtx then
          let (vLook, ctx1) := ctxTok.allocVar
          let lookI : Instruction := .player (.inspectLibrary {
            source := .topCards .you (.const 1) false
            action := .none
            rest := .leaveInPlace
          })
          let revAndCreate : Instruction :=
            .seq #[.player (.reveal .you (.stepObjects vLook) none), .create (.tokens .you (.const 1) tokSpec mods)]
          let optRev : Instruction :=
            .ifCond (.exists (.filter (.stepObjects vLook) (.hasType .land))) (.optional .you none revAndCreate .noop) .noop
          return some {
            ctx := ctx1
            steps := steps.push (some vLook, lookI) |>.push (none, optRev)
            idx := idx + 3
          }
      if (s1 == "you may reveal that card" || s1 == "you may reveal those cards") &&
          (s2 == "if an instant or sorcery card is revealed this way, transform this creature" ||
           s2 == "if an instant or sorcery card is revealed this way, transform this permanent") then
        let (vLook, ctx1) := ctx.allocVar
        let (vRev, ctx2) := ctx1.allocVar
        let lookI : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const 1) false
          action := .none
          rest := .leaveInPlace
        })
        let revAndXform : Instruction :=
          .bind vRev (.player (.reveal .you (.stepObjects vLook) none))
            (.ifCond (.all #[.exists (.stepObjects vRev), .forAll (.stepObjects vRev) (.any #[.hasType .instant, .hasType .sorcery])])
              (.permanent (.transform .this)) .noop)
        let optRev : Instruction :=
          .ifCond (.exists (.stepObjects vLook)) (.optional .you none revAndXform .noop) .noop
        return some {
          ctx := ctx2
          steps := steps.push (some vLook, lookI) |>.push (none, optRev)
          idx := idx + 3
        }

  -- 6. `Distended Mindbender`: `"<who> reveals their hand. You choose from it a nonland card with mana value 3 or less and a card with mana value 4 or greater. That player discards those cards."`
  if let some whoStr := sl.dropSuffixLow? " reveals their hand" then
    if h2 : idx + 2 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      let s2 := lower (cleanClause sents[idx + 2])
      if (lower s1).startsWith "you choose from it " &&
          (s2 == "that player discards those cards" || s2 == "that opponent discards those cards") then
        if let some afterCh := dropPrefixCI? s1 "you choose from it " then
          if let some (p1Str, p2Str) := splitFirstUnquotedCI? afterCh " and " then
            match parsePlayerWithCtx ctx whoStr, parseNounPhrase p1Str, parseNounPhrase p2Str with
            | some (who, ctx1), some np1, some np2 =>
              let (v1, ctx2) := ctx1.allocVar
              let (v2, ctx3) := ctx2.allocVar
              let stripCard (p : ObjectPred) : ObjectPred :=
                match p with
                | .isKind .card => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
                | other => other
              let revI : Instruction := .player (.reveal who (.inZones (.handOf who) .anyObject) none)
              let ch1 : Instruction := .player (.chooseObjects .you (.inZones (.handOf who) (stripCard np1.filter.pred)) (.exact (.const 1)) false)
              let ch2 : Instruction := .player (.chooseObjects .you (.inZones (.handOf who) (stripCard np2.filter.pred)) (.exact (.const 1)) false)
              let discI : Instruction := .moveZone (.union #[.stepObjects v1, .stepObjects v2]) .graveyard .discard {}
              return some {
                ctx := { ctx3 with lastPlayer? := some who }
                steps := steps.push (none, revI) |>.push (some v1, ch1) |>.push (some v2, ch2) |>.push (none, discI)
                idx := idx + 3
              }
            | _, _, _ => pure ()

  -- 7. `Duel for Dominance`: `"Choose target creature you control and target creature you don't control. If you control three or more creatures with different powers, put a +1/+1 counter on the chosen creature you control. Then the chosen creatures fight each other."`
  if sLow == "choose target creature you control and target creature you don't control" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "if the creature you control entered this turn, put a +1/+1 counter on it" &&
          (s2 == "then those creatures fight each other" || s2 == "then the chosen creatures fight each other") then
        let (slot0, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you])
        }
        let (slot1, ctx2) := ctx1.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)])
        }
        let etbCond : Condition := .exists (.filter (.target slot0) (.history .enteredThisTurn))
        let ctrI : Instruction :=
          .ifCond etbCond (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) (.target slot0))) .noop
        let fightI : Instruction := .damage (.fight (.target slot0) (.target slot1))
        return some {
          ctx := ctx2
          steps := steps.push (none, ctrI) |>.push (none, fightI)
          idx := idx + 3
        }
      if s1 == "if you control three or more creatures with different powers, put a +1/+1 counter on the chosen creature you control" &&
          s2 == "then the chosen creatures fight each other" then
        let (slot0, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you])
        }
        let (slot1, ctx2) := ctx1.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)])
        }
        let covenCond : Condition :=
          .cmp .ge (.aggregate .countDistinct (.stat .power)
            (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))) (.const 3)
        let ctrI : Instruction :=
          .ifCond covenCond (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) (.target slot0))) .noop
        let fightI : Instruction := .damage (.fight (.target slot0) (.target slot1))
        return some {
          ctx := ctx2
          steps := steps.push (none, ctrI) |>.push (none, fightI)
          idx := idx + 3
        }

  return none

/-- FDC multi-sentence idioms covering both official Gatherer Oracle text and canonical `ToOracle`
round-trip renderings (`Emeria Shepherd`, `Ezuri's Predation`, `Hit the Mother Lode`,
`Ram Through`). -/
@[noinline] private def tryParseFdcMultiSentenceIdiom? (qp : QuotedAbilityParsers)
    (sents : Array String) (_sent : String) (sl : LowerSlice)
    (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 1. `Emeria Shepherd`: `"you may return target nonland permanent card from your graveyard to your hand. If that land is a Plains, you may return that nonland permanent card to the battlefield instead."`
  if sLow == "you may return target nonland permanent card from your graveyard to your hand" ||
      sLow == "you may return target nonland permanent card in your graveyard to your hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if that land is a plains, you may return that nonland permanent card to the battlefield instead" then
        let slot : TargetSlot :=
          (parseTargetSlot "target nonland permanent card from your graveyard").getD
            { domain := .object .yourGraveyard (.all #[.not (.hasType .land), .isKind .permanentCard]) }
        let (tIdx, ctx1) := ctx.pushTargetSlot slot
        let (v0, ctx2) := ctx1.allocVar
        let toBf : Instruction := .optional .you none (.moveZone (.target tIdx) (.battlefield .controller) .put {}) .noop
        let toHand : Instruction := .optional .you none (.moveZone (.target tIdx) (.hand .controller) .returnToHand {}) .noop
        let plainsBranch : Instruction := .bind v0 toBf (.ifCond (.not (.stepSucceeded v0)) toHand .noop)
        let body : Instruction := .ifCond (.exists (.filter .triggerSubject (.hasSubtype (.literal .plains)))) plainsBranch toHand
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 2 }

  -- 2. `Ezuri's Predation`: `"For each creature your opponents control, create a 4/4 green Phyrexian Beast creature token. Each of those tokens fights a different one of those creatures."`
  if let some feRest := sl.dropPrefixLow? "for each " then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "each of those tokens fights a different one of those creatures" then
        if let some (poolStr, createStr) := splitFirstUnquotedCI? feRest ", create " then
          if let some poolNp := parseNounPhrase poolStr then
            if let some (.create (.tokens .you _ tok mods), _, ctx1) := parseSingleClause qp ctx ("create " ++ createStr) then
              let (vTok, ctx2) := ctx1.allocVar
              let pool := poolNp.filter.toExpr
              let createI : Instruction := .create (.tokens .you (.aggregate .count .one pool) tok mods)
              let fightI : Instruction := .damage (.pairFights (.stepObjects vTok) pool)
              return some {
                ctx := ctx2
                steps := steps.push (some vTok, createI) |>.push (none, fightI)
                idx := idx + 2
              }

  -- 3. `Hit the Mother Lode`: `"Discover N. If the discovered card's mana value is less than N, create a number of tapped Treasure tokens equal to the difference."`
  if let some discRest := sl.dropPrefixLow? "discover " then
    if h1 : idx + 1 < sents.size then
      if let some n := parseNatWord? discRest then
        let s1 := lower (cleanClause sents[idx + 1])
        if s1 == s!"if the discovered card's mana value is less than {n}, create a number of tapped treasure tokens equal to the difference" then
          let (vDisc, ctx1) := ctx.allocVar
          let nVal : ValueExpr := .const (Int.ofNat n)
          let discI : Instruction := .player (.discover .you nVal)
          let cond : Condition := .all #[.exists (.stepObjects vDisc), .cmp .lt (.objectStat .manaValue (.stepObjects vDisc)) nVal]
          let diffV : ValueExpr := .binary .sub nVal (.objectStat .manaValue (.stepObjects vDisc))
          let mkTreas : Instruction := .create (.tokens .you diffV (.predefined .treasure #[]) { tapped := true })
          return some {
            ctx := ctx1
            steps := steps.push (some vDisc, discI) |>.push (none, .ifCond cond mkTreas .noop)
            idx := idx + 2
          }

  -- 4. `Ram Through`: `"Target creature you control deals damage equal to its power to target creature you don't control. If the creature you control has trample, excess damage is dealt to that creature's controller instead."`
  if sLow == "target creature you control deals damage equal to its power to target creature you don't control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if the creature you control has trample, excess damage is dealt to that creature's controller instead" then
        let (slot0, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you])
        }
        let (slot1, ctx2) := ctx1.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)])
        }
        let dealExcess : Instruction := .damage (.deal (.target slot0) (.objects (.target slot1)) (.objectStat .power (.target slot0)) { excessToController := true })
        let dealNormal : Instruction := .damage (.deal (.target slot0) (.objects (.target slot1)) (.objectStat .power (.target slot0)) {})
        let body : Instruction := .ifCond (.exists (.filter (.target slot0) (.hasKeyword (.simple .trample)))) dealExcess dealNormal
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 2 }

  return none

/-- Mystery Booster 2 (MB2) regular-card multi-sentence idioms (both Gatherer and canonical rendered forms). -/
@[noinline] private def tryParseMb2RegMultiSentenceIdiom? (opts : EffectParseOpts)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low
  let normSelf := lower (cleanClause (replaceCardNameOutsideQuotes sent opts.cardName "this permanent"))

  -- 1. `Karn, the Great Creator` (-2): outside the game OR face-up artifact in exile -> hand
  if sLow == "you may reveal an artifact card you own from outside the game or choose a face-up artifact card you own in exile" then
    if h1 : idx + 1 < sents.size then
      if lower (cleanClause sents[idx + 1]) == "put that card into your hand" then
        let outsideMode : Effect := {
          targets := .none
          body := .player (.inspectLibrary {
            source := .outsideTheGame .you 1
            action := .takeMatching (.hasType .artifact) (.exact (.const 1)) (.hand .controller) {}
            rest := .leaveInPlace
          })
        }
        let exileMode : Effect := {
          targets := .none
          body := .moveZone (.inZones .exile (.all #[.isFaceDown false, .hasType .artifact, .isKind .card, .ownedBy .you]))
            (.hand .controller) .put { choice? := some { chooser := .controller, count := .exact (.const 1) } }
        }
        let modalI : Instruction := .chooseModes {
          minModes := .const 0, maxModes := .const 1, optional := true, modes := #[outsideMode, exileMode]
        }
        return some { st with steps := steps.push (none, modalI), idx := idx + 2 }
  if sLow == "choose 1 card(s) from outside the game" then
    if h1 : idx + 1 < sents.size then
      if lower (cleanClause sents[idx + 1]) == "put a artifact card(s) from among them into your hand" then
        let inspI : Instruction := .player (.inspectLibrary {
          source := .outsideTheGame .you 1
          action := .takeMatching (.hasType .artifact) (.exact (.const 1)) (.hand .controller) {}
          rest := .leaveInPlace
        })
        return some { st with steps := steps.push (none, inspI), idx := idx + 2 }
  if sLow == "put a face-up artifact card you own from exile into your hand" then
    let exI : Instruction := .moveZone (.inZones .exile (.all #[.isFaceDown false, .hasType .artifact, .isKind .card, .ownedBy .you]))
      (.hand .controller) .put { choice? := some { chooser := .controller, count := .exact (.const 1) } }
    return some { st with steps := steps.push (none, exI), idx := idx + 1 }

  -- 2. `Temporary Truce` (Gatherer & canonical rendered)
  if sLow == "each player may draw up to two cards" then
    if h1 : idx + 1 < sents.size then
      if lower (cleanClause sents[idx + 1]) == "for each card less than two a player draws this way, that player gains 2 life" then
        let body : Instruction := .forEach (.eachPlayer .any) ⟨0⟩
          (.bind ⟨1⟩ (.player (.drawCards (.stepPlayers ⟨0⟩) (.const 2) true))
            (.life (.gain (.stepPlayers ⟨0⟩) (.binary .mul (.const 2) (.binary .sub (.const 2) (.stepMetric .movedCount ⟨1⟩))))))
        return some { st with steps := steps.push (none, body), idx := idx + 2 }
  if sLow == "for each a player, that player draws up to 2 cards" then
    if h1 : idx + 1 < sents.size then
      if (lower (cleanClause sents[idx + 1])).contains "twice 2 minus the number of cards moved this way" then
        let body : Instruction := .forEach (.eachPlayer .any) ⟨0⟩
          (.bind ⟨1⟩ (.player (.drawCards (.stepPlayers ⟨0⟩) (.const 2) true))
            (.life (.gain (.stepPlayers ⟨0⟩) (.binary .mul (.const 2) (.binary .sub (.const 2) (.stepMetric .movedCount ⟨1⟩))))))
        return some { st with steps := steps.push (none, body), idx := idx + 2 }

  -- 3. `Dead Ringers` (Gatherer & canonical rendered)
  if sLow == "destroy two target nonblack creatures unless either one is a color the other isn't" then
    if h1 : idx + 1 < sents.size then
      if lower (cleanClause sents[idx + 1]) == "they can't be regenerated" then
        let (_, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.not (.hasColor (.literal .black)), .hasType .creature])
          count := .exact 2
        }
        let body : Instruction := .ifCond (.sameColorSet .allTargets)
          (.moveZone .allTargets .graveyard .destroy { cantBeRegenerated := true }) .noop
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }
  if sLow == "if each target are the exact same colors, destroy two target nonblack creatures" then
    let consumed :=
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause sents[idx + 1])
        if s1 == "they can't be regenerated" || s1 == "it can't be regenerated" then 2 else 1
      else 1
    let (_, ctx1) := ctx.pushTargetSlot {
      domain := .object .battlefield (.all #[.not (.hasColor (.literal .black)), .hasType .creature])
      count := .exact 2
    }
    let body : Instruction := .ifCond (.sameColorSet .allTargets)
      (.moveZone .allTargets .graveyard .destroy { cantBeRegenerated := true }) .noop
    return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + consumed }

  -- 4. `Chain Lightning` (Gatherer & canonical rendered)
  if normSelf == "this permanent deals 3 damage to any target" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "then that player or that permanent's controller may pay {r}{r}" &&
          s2 == "if the player does, they may copy this spell and may choose a new target for that copy" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .anyTarget .any }
        let dmgI : Instruction := .damage (.deal .this (.targetSlot slotIdx) (.const 3) {})
        let copyI : Instruction := .optional (.targetOrController slotIdx) none
          (.stack (.copyStackObject .this (.const 1) true (some (.targetOrController slotIdx)))) .noop
        let payI : Instruction := .optional (.targetOrController slotIdx) (some (CostSpec.ofMana { symbols := #[.colored .red, .colored .red] })) copyI .noop
        return some { ctx := ctx1, steps := steps.push (none, dmgI) |>.push (none, payI), idx := idx + 3 }
  if sLow == "that player or that planeswalker's controller may pay {r}{r}" then
    if h1 : idx + 1 < sents.size then
      if (lower (cleanClause sents[idx + 1])).contains "copy " then
        let slotIdx := ctx.lastTargetSlot?.getD 0
        let copyI : Instruction := .optional (.targetOrController slotIdx) none
          (.stack (.copyStackObject .this (.const 1) true (some (.targetOrController slotIdx)))) .noop
        let payI : Instruction := .optional (.targetOrController slotIdx) (some (CostSpec.ofMana { symbols := #[.colored .red, .colored .red] })) copyI .noop
        return some { st with steps := steps.push (none, payI), idx := idx + 2 }

  -- 5. `Goblin Guide` (Gatherer & canonical rendered)
  if sLow == "defending player reveals the top card of their library" ||
      sLow == "reveal the top card of defending player's library" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if it's a land card, that player puts it into their hand" ||
          s1 == "put a land card from among them into its owner's hand" ||
          s1 == "put a land card(s) from among them into its owner's hand" ||
          s1 == "put one land card from among them into its owner's hand" then
        let inspI : Instruction := .player (.inspectLibrary {
          source := .topCards .defendingPlayer (.const 1) true
          chooser := .defendingPlayer
          action := .takeMatching (.hasType .land) (.exact (.const 1)) (.hand .owner) {}
          rest := .leaveInPlace
        })
        return some { st with steps := steps.push (none, inspI), idx := idx + 2 }

  -- 6. `Wish` (Gatherer & canonical rendered)
  if sLow == "you may play a card you own from outside the game this turn" then
    let wishI : Instruction := .optional .you none (.player (.inspectLibrary {
      source := .outsideTheGame .you 1
      action := .takeMatching .anyObject (.exact (.const 1)) .exile { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } }
      rest := .leaveInPlace
    })) .noop
    return some { st with steps := steps.push (none, wishI), idx := idx + 1 }
  if sLow == "you may choose one card(s) from outside the game" ||
      sLow == "you may choose 1 card(s) from outside the game" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1.contains "into exile" && s2.contains "you may play those cards until end of turn" then
        let wishI : Instruction := .optional .you none (.player (.inspectLibrary {
          source := .outsideTheGame .you 1
          action := .takeMatching .anyObject (.exact (.const 1)) .exile { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } }
          rest := .leaveInPlace
        })) .noop
        return some { st with steps := steps.push (none, wishI), idx := idx + 3 }

  -- 7. `Summoner's Pact` / `Pact of Negation` (Gatherer & canonical rendered)
  if let some payPart := sl.dropPrefixLow? "at the beginning of your next upkeep, pay " then
    if h1 : idx + 1 < sents.size then
      if lower (cleanClause sents[idx + 1]) == "if you don't, you lose the game" then
        if let some cost := parseCostSpec payPart then
          let dt : DelayedTriggerSpec := {
            pattern := .stepYourUpkeep
            duration := .indefinite
            oneShot := true
            effect := { targets := .none, body := .unlessPays .you cost (.player (.setStatus .you .loseGame)) }
          }
          return some { st with steps := steps.push (none, .installEffect (.createDelayedTrigger dt)), idx := idx + 2 }
  if let some upkRest := sl.dropPrefixLow? "at the beginning of your next upkeep, you lose the game unless you pay " then
    if let some cost := parseCostSpec upkRest then
      let dt : DelayedTriggerSpec := {
        pattern := .stepYourUpkeep
        duration := .indefinite
        oneShot := true
        effect := { targets := .none, body := .unlessPays .you cost (.player (.setStatus .you .loseGame)) }
      }
      return some { st with steps := steps.push (none, .installEffect (.createDelayedTrigger dt)), idx := idx + 1 }

  -- 8. `Comet, Stellar Pup` (Gatherer & canonical rendered single-line reparse)
  if sLow == "roll a six-sided die" then
    if h1 : idx + 1 < sents.size then
      let restJoin := lower (String.intercalate " " ((sents.extract (idx + 1) sents.size).toList))
      if restJoin.contains "squirrel" && restJoin.contains "a creature or player" && restJoin.contains "loyalty abilit" then
        let sqSpec : TokenSpec := .custom {
          types := #[.creature], subtypes := #[.squirrel], colors := ColorSet.singleton .green
          power? := some (.const 1), toughness? := some (.const 1)
        }
        let m12 : Instruction := .seq #[
          .permanent (.modifyCounters (.put .loyalty (.const 2)) .this),
          .create (.tokens .you (.const 2) sqSpec { grantKeywordsUntilEot := #[.simple .haste] })
        ]
        let m3 : Instruction := .seq #[
          .permanent (.modifyCounters (.remove (some .loyalty) (.exact (.const 1))) .this),
          .moveZone (.inZones .yourGraveyard (.all #[.isKind .card, .stat .manaValue .le (.const 2) false]))
            (.hand .controller) .returnToHand { choice? := some { chooser := .controller, count := .exact (.const 1) } }
        ]
        let m45 : Instruction := .seq #[
          .damage (.deal .this .chosenCreatureOrPlayer (.counterCount (some .loyalty) .this) {}),
          .permanent (.modifyCounters (.remove (some .loyalty) (.exact (.const 2))) .this)
        ]
        let m6 : Instruction := .seq #[
          .permanent (.modifyCounters (.put .loyalty (.const 1)) .this),
          .installEffect (.applyRule .untilEndOfTurn (.player (.extraAbilityActivation .loyalty { zones := .battlefield, pred := .sameAs .this } 2)))
        ]
        let body : Instruction := .bind ⟨0⟩ (.player (.rollDie .you 6 (.const 1)))
          (.ifCond (.cmp .le (.stepMetric .dieResult ⟨0⟩) (.const 2)) m12
            (.ifCond (.cmp .eq (.stepMetric .dieResult ⟨0⟩) (.const 3)) m3
              (.ifCond (.cmp .le (.stepMetric .dieResult ⟨0⟩) (.const 5)) m45 m6)))
        return some { st with steps := steps.push (none, body), idx := sents.size }

  -- 9. `Lim-Dûl's Vault` (3 sentences, identical in Gatherer & canonical rendered)
  if sLow == "look at the top five cards of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1.startsWith "as many times as you choose, you may pay 1 life" &&
          s2 == "then shuffle and put the last cards you looked at this way on top in any order" then
        return some { st with steps := steps.push (none, .player (.limDulsVault .you 5 1)), idx := idx + 3 }

  -- 10. `Minsc & Boo, Timeless Heroes` (-2) (Gatherer & canonical rendered)
  if sLow == "sacrifice a creature" || sLow == "you sacrifice a creature" || sLow == "you sacrifice a creature you control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.startsWith "when you do, " && s1.contains "damage" && s1.contains "any target" then
        let restJoin := lower (String.intercalate " " ((sents.extract (idx + 1) sents.size).toList))
        if restJoin.contains "hamster" then
          if let some hamSub := CardSubtype.ofOracle? "Hamster" then
            let sacI : Instruction := .moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))
              .graveyard .sacrifice { choice? := some { chooser := .player .you, count := .exact (.const 1) } }
            let reflEff : Effect := {
              targets := .anyTarget
              body := .seq #[
                .damage (.deal .this (.targetSlot 0) (.objectStat .power (.stepObjects ⟨0⟩)) {}),
                .ifCond (.exists (.filter (.stepObjects ⟨0⟩) (.hasSubtype (.literal hamSub))))
                  (.player (.drawCards .you (.objectStat .power (.stepObjects ⟨0⟩)))) .noop
              ]
            }
            let fullI : Instruction := .bind ⟨0⟩ sacI (.ifCond (.stepSucceeded ⟨0⟩) (mkReflexiveWhenYouDo reflEff) .noop)
            return some { st with steps := steps.push (none, fullI), idx := sents.size }

  -- 10b. `Nomads en-Kor` canonical 2-sentence rendered form
  if let some tgtRest := sl.dropPrefixLow? "choose " then
    if (lower tgtRest).contains "target " then
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause sents[idx + 1])
        if let some afterNext := dropPrefixCI? s1 "the next " then
          if let some (amtStr, dmgTail) := splitFirstUnquotedCI? afterNext " damage that would be dealt to " then
            if let some (fromStr0, toTail) := splitFirstUnquotedCI? dmgTail " is dealt to " then
              if toTail == "it instead until end of turn" || toTail == "it instead" then
                if let some amt := parseValueExpr amtStr then
                  if let some slot := parseTargetSlot tgtRest then
                    let fromStr := (dropSuffixCI? fromStr0 " this turn").getD fromStr0
                    let fromRec? : Option RecipientFilter :=
                      if DiscourseCtx.isSelfPhrase fromStr || lower fromStr == "permanent that is this permanent" then
                        some (.object { zones := .battlefield, pred := .sameAs .this })
                      else if let some pf := parsePlayerFilter? fromStr then some (.player pf)
                      else (parseNounPhrase fromStr).map fun np => .object np.filter
                    if let some fromRec := fromRec? then
                      let (slotIdx, ctx1) := ctx.pushTargetSlot slot
                      return some { ctx := ctx1, steps := steps.push (none, .installEffect (.applyReplacement .untilEndOfTurn (.redirectDamage fromRec (.target slotIdx) (some amt)))), idx := idx + 2 }

  -- 11. `Counterbalance` (Gatherer & canonical rendered)
  if sLow == "you may reveal the top card of your library" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you do, counter that spell if it has the same mana value as the revealed card" ||
          s1 == "if you do, if that object's mana value is those objects's mana value, counter that permanent" then
        let body : Instruction := .optional .you none
          (.bind ⟨0⟩ (.player (.reveal .you (.topOfLibrary .you (.const 1)) none false false))
            (.ifCond (.cmp .eq (.objectStat .manaValue .triggerSubject) (.objectStat .manaValue (.stepObjects ⟨0⟩)))
              (.stack (.counterStack .triggerSubject false false)) .noop)) .noop
        return some { st with steps := steps.push (none, body), idx := idx + 2 }
  if sLow.startsWith "you may reveal the top card of your library; if that object's mana value is equal to those objects's mana value, counter that object" then
    let body : Instruction := .optional .you none
      (.bind ⟨0⟩ (.player (.reveal .you (.topOfLibrary .you (.const 1)) none false false))
        (.ifCond (.cmp .eq (.objectStat .manaValue .triggerSubject) (.objectStat .manaValue (.stepObjects ⟨0⟩)))
          (.stack (.counterStack .triggerSubject false false)) .noop)) .noop
    return some { st with steps := steps.push (none, body), idx := idx + 1 }

  -- 12. `Pox` (Gatherer & canonical rendered)
  if sLow == "each player loses a third of their life, then discards a third of the cards in their hand, then sacrifices a third of the creatures they control of their choice, then sacrifices a third of the lands they control of their choice" then
    let consumed := if h1 : idx + 1 < sents.size then if lower (cleanClause sents[idx + 1]) == "round up each time" then 2 else 1 else 1
    let vP : VarId := ⟨0⟩
    let p := PlayerExpr.stepPlayers vP
    let loseI : Instruction := .forEach (.eachPlayer .any) vP (.life (.lose p (.binary .divCeil (.playerMetric .life p) (.const 3))))
    let discI : Instruction := .forEach (.eachPlayer .any) vP (.moveZone (.inZones (.handOf p) .anyObject) .graveyard .discard
      { choice? := some { chooser := .player p, count := .exact (.binary .divCeil (.playerMetric .handSize p) (.const 3)) } })
    let creaPool := ObjectExpr.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr p)])
    let sacCreaI : Instruction := .forEach (.eachPlayer .any) vP (.moveZone creaPool .graveyard .sacrifice
      { choice? := some { chooser := .player p, count := .exact (.binary .divCeil (.aggregate .count .one creaPool) (.const 3)) } })
    let landPool := ObjectExpr.inZones .battlefield (.all #[.hasType .land, .controlledBy (.ofExpr p)])
    let sacLandI : Instruction := .forEach (.eachPlayer .any) vP (.moveZone landPool .graveyard .sacrifice
      { choice? := some { chooser := .player p, count := .exact (.binary .divCeil (.aggregate .count .one landPool) (.const 3)) } })
    return some { st with steps := steps.push (none, loseI) |>.push (none, discI) |>.push (none, sacCreaI) |>.push (none, sacLandI), idx := idx + consumed }
  if sLow.startsWith "for each a player, that player loses life equal to that player's life total divided by 3, rounded up" ||
      sLow.startsWith "for each a player, that player loses a third of their life, rounded up" ||
      sLow.startsWith "for each player, that player loses that player's life total divided by 3, rounded up life" then
    if h3 : idx + 3 < sents.size then
      let vP : VarId := ⟨0⟩
      let p := PlayerExpr.stepPlayers vP
      let loseI : Instruction := .forEach (.eachPlayer .any) vP (.life (.lose p (.binary .divCeil (.playerMetric .life p) (.const 3))))
      let discI : Instruction := .forEach (.eachPlayer .any) vP (.moveZone (.inZones (.handOf p) .anyObject) .graveyard .discard
        { choice? := some { chooser := .player p, count := .exact (.binary .divCeil (.playerMetric .handSize p) (.const 3)) } })
      let creaPool := ObjectExpr.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr p)])
      let sacCreaI : Instruction := .forEach (.eachPlayer .any) vP (.moveZone creaPool .graveyard .sacrifice
        { choice? := some { chooser := .player p, count := .exact (.binary .divCeil (.aggregate .count .one creaPool) (.const 3)) } })
      let landPool := ObjectExpr.inZones .battlefield (.all #[.hasType .land, .controlledBy (.ofExpr p)])
      let sacLandI : Instruction := .forEach (.eachPlayer .any) vP (.moveZone landPool .graveyard .sacrifice
        { choice? := some { chooser := .player p, count := .exact (.binary .divCeil (.aggregate .count .one landPool) (.const 3)) } })
      return some { st with steps := steps.push (none, loseI) |>.push (none, discI) |>.push (none, sacCreaI) |>.push (none, sacLandI), idx := idx + 4 }

  -- 13. `Final Fortune` (2 sentences, identical in Gatherer & canonical rendered)
  if sLow == "take an extra turn after this one" then
    if h1 : idx + 1 < sents.size then
      if lower (cleanClause sents[idx + 1]) == "at the beginning of that turn's end step, you lose the game" then
        return some { st with steps := steps.push (none, .turn (.extraTurn .you none true)), idx := idx + 2 }

  -- 14. `Manabond` (Gatherer & canonical rendered)
  if sLow == "you may reveal your hand and put all land cards from it onto the battlefield" ||
      sLow == "you may reveal card in your hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you do, discard your hand" ||
          s1 == "if you do, return land card in your hand onto the battlefield under your control; discard card in your hand" then
        let body : Instruction := .optional .you none (.seq #[
          .player (.reveal .you (.inZones .yourHand .anyObject) none false false),
          .moveZone (.inZones .yourHand (.hasType .land)) (.battlefield .controller) .put {},
          .moveZone (.inZones .yourHand .anyObject) .graveyard .discard {}
        ]) .noop
        return some { st with steps := steps.push (none, body), idx := idx + 2 }

  -- 15. `Oath of Druids` (Gatherer & canonical rendered)
  if sLow == "that player chooses target player who controls more creatures than they do and is their opponent" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1.startsWith "the first player may reveal cards from the top of their library until they reveal a creature card" &&
          s2.contains "puts that card onto the battlefield" then
        let (_, ctx1) := ctx.pushTargetSlot {
          domain := .player { relation := .anyPlayer, pred := .all #[.controlsMoreThan .activePlayer (.hasType .creature), .isOpponentOf .activePlayer] }
          chooser? := some { relation := .anyPlayer, pred := .isActivePlayer }
        }
        let inspI : Instruction := .optional .activePlayer none (.player (.inspectLibrary {
          source := .revealUntil .activePlayer (.hasType .creature) (.const 1) false
          chooser := .activePlayer
          action := .takeMatching (.hasType .creature) (.exact (.const 1)) (.battlefield (.player .activePlayer)) {}
          rest := .graveyard
        })) .noop
        return some { ctx := ctx1, steps := steps.push (none, inspI), idx := idx + 3 }
  if sLow.startsWith "the active player may reveal cards from the top of the active player's library until you reveal a creature card" then
    if h2 : idx + 2 < sents.size then
      let (_, ctx1) := ctx.pushTargetSlot {
        domain := .player { relation := .anyPlayer, pred := .all #[.controlsMoreThan .activePlayer (.hasType .creature), .isOpponentOf .activePlayer] }
        chooser? := some { relation := .anyPlayer, pred := .isActivePlayer }
      }
      let inspI : Instruction := .optional .activePlayer none (.player (.inspectLibrary {
        source := .revealUntil .activePlayer (.hasType .creature) (.const 1) false
        chooser := .activePlayer
        action := .takeMatching (.hasType .creature) (.exact (.const 1)) (.battlefield (.player .activePlayer)) {}
        rest := .graveyard
      })) .noop
      return some { ctx := ctx1, steps := steps.push (none, inspI), idx := idx + 3 }

  -- 16. `Goblin Charbelcher` (Gatherer & canonical rendered)
  if sLow == "reveal cards from the top of your library until you reveal a land card" then
    let restJoin := lower (String.intercalate " " ((sents.extract (idx + 1) sents.size).toList))
    if restJoin.contains "mountain" && restJoin.contains "bottom of your library" then
      let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .anyTarget .any }
      let nonlandCnt : ValueExpr := .aggregate .count .one (.filter (.stepObjects ⟨0⟩) (.not (.hasType .land)))
      let body : Instruction := .bind ⟨0⟩
        (.player (.inspectLibrary { source := .revealUntil .you (.hasType .land) (.const 1) false, action := .none, rest := .bottomAnyOrder }))
        (.ifCond (.exists (.filter (.stepObjects ⟨0⟩) (.hasSubtype (.literal .mountain))))
          (.damage (.deal .this (.targetSlot slotIdx) (.binary .mul (.const 2) nonlandCnt) {}))
          (.damage (.deal .this (.targetSlot slotIdx) nonlandCnt {})))
      return some { ctx := ctx1, steps := steps.push (none, body), idx := sents.size }

  -- 17. `Arena` (Gatherer & canonical rendered)
  if sLow == "tap target creature you control and target creature of an opponent's choice they control" ||
      sLow == "tap target creature you control and target creature an opponent controls" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "those creatures fight each other" || s1.contains "fights " then
        let (s0, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you]) }
        let (s1Idx, ctx2) := ctx1.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .opponent])
          chooser? := some .opponent
        }
        return some {
          ctx := ctx2
          steps := steps.push (none, .permanent (.setTapped .allTargets true)) |>.push (none, .damage (.fight (.target s0) (.target s1Idx)))
          idx := idx + 2
        }

  -- 18. `Gerrard, Weatherlight Hero` (Gatherer & canonical rendered)
  if sLow == "exile it and return to the battlefield all artifact and creature cards in your graveyard that were put there from the battlefield this turn" then
    let gyObj : ObjectExpr := .inZones .yourGraveyard (.all #[.any #[.hasType .artifact, .hasType .creature], .isKind .card, .history .putIntoGraveyardFromBattlefieldThisTurn])
    return some { st with steps := steps.push (none, .moveZone .this .exile .exile {}) |>.push (none, .moveZone gyObj (.battlefield .owner) .put {}), idx := idx + 1 }

  -- 19. `Tenacious Pup` one-time boon (Gatherer & canonical rendered)
  if sLow.startsWith "you get a one-time boon with \"when you cast a creature spell, that creature enters" &&
      sLow.contains "+1/+1 counter" && sLow.contains "trample counter" && sLow.contains "vigilance counter" then
    let dt : DelayedTriggerSpec := {
      pattern := .castSpell .you (.hasType .creature)
      duration := .indefinite
      oneShot := true
      effect := { targets := .none, body := .permanent (.spellEntersWithCounters .triggerSubject #[.plusOnePlusOne, .trample, .vigilance]) }
    }
    return some { st with steps := steps.push (none, .installEffect (.createDelayedTrigger dt)), idx := idx + 1 }
  if sLow == "when you cast a creature spell, that object enters with an additional a +1/+1 counter and a trample counter and a vigilance counter on it" ||
      sLow == "when you next cast a creature spell for the rest of the game, that permanent enters with an additional a +1/+1 counter and a trample counter and a vigilance counter on it" then
    let dt : DelayedTriggerSpec := {
      pattern := .castSpell .you (.hasType .creature)
      duration := .indefinite
      oneShot := true
      effect := { targets := .none, body := .permanent (.spellEntersWithCounters .triggerSubject #[.plusOnePlusOne, .trample, .vigilance]) }
    }
    return some { st with steps := steps.push (none, .installEffect (.createDelayedTrigger dt)), idx := idx + 1 }

  return none

/-- Mystery Booster 2 (MB2) playtest-card multi-sentence idioms (both Gatherer and canonical rendered forms). -/
@[noinline] private def tryParseMb2PtMultiSentenceIdiom? (opts : EffectParseOpts)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low
  let normSelf := lower (cleanClause (replaceCardNameOutsideQuotes sent opts.cardName "this permanent"))

  -- 1. `Blurry Visionary` (Gatherer 3 sentences & canonical rendered)
  if sLow == "look at the top two cards of your library and put them back-to-back in the same sleeve with either card in front" then
    if h2 : idx + 2 < sents.size then
      return some { st with steps := steps.push (none, .player (.mergeTopTwoIntoMdfcToHand .you)), idx := idx + 3 }
  if sLow == "look at the top two cards of your library, merge them into a modal double-faced card, and put it into your hand" then
    return some { st with steps := steps.push (none, .player (.mergeTopTwoIntoMdfcToHand .you)), idx := idx + 1 }

  -- 1b. `Kozilek, Compleated` sentence 2 (canonical rendered)
  if let some gtRest := sl.dropPrefixLow? "for each an opponent who has number of cards in hand greater than " then
    if let some (nStr, tail) := splitFirstUnquotedCI? gtRest ", that player discards the number of cards in that player's hand minus " then
      if let some n := parseNatWord? nStr then
        if (lower tail).endsWith " cards" then
          let (v, ctx2) := ctx.allocLoopVar
          let diffVal : ValueExpr := .binary .sub (.playerMetric .handSize (.stepPlayers v)) (.const (Int.ofNat n))
          let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := .exact diffVal }
          let body := Instruction.moveZone (.inZones (.handOf (.stepPlayers v)) .anyObject) .graveyard .discard { choice? := some ch }
          return some { ctx := ctx2, steps := steps.push (none, .forEach (.eachPlayer { relation := .opponent, pred := .metric .handSize .gt (.const (Int.ofNat n)) }) v body), idx := idx + 1 }

  -- 2. `Duelists' Convocation International` (Gatherer 2 sentences & canonical rendered)
  if sLow == "cross out one of those digits and draw a card" then
    if h1 : idx + 1 < sents.size then
      if lower (cleanClause sents[idx + 1]) == "then if all ten digits are crossed out, you win the game" then
        return some { st with steps := steps.push (none, .player (.crossOutDigitAndCheckWin .triggerSubject)), idx := idx + 2 }
  if sLow.startsWith "cross out an uncrossed digit on this permanent equal to that permanent's mana value, draw a card, and if all digits are crossed out, you win the game" then
    return some { st with steps := steps.push (none, .player (.crossOutDigitAndCheckWin .triggerSubject)), idx := idx + 1 }

  -- 2b. `Oddric, Lunar Marquis` sentence 2 (canonical rendered)
  if sLow == "if there is a creature you control with \"sacrifice this permanent: add {c}.\", creatures you control gain \"sacrifice this: add {c}.\" until end of turn" then
    let sacAb : ActivatedAbility := {
      cost := CostSpec.ofItem (.sacrifice (.exact 1) .self)
      effect := { targets := .none, body := .player (.addMana .you { spec := .fixed #[.colorless] }) }
    }
    let condSac : Condition := .exists (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .isKind .hasSacrificeAddColorless]))
    let toObjs : ObjectExpr := .inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])
    let grantI : Instruction := .ifCond condSac (.installEffect (.applyContinuous .untilEndOfTurn toObjs (.grantActivated #[sacAb]))) .noop
    return some { st with steps := steps.push (none, grantI), idx := idx + 1 }

  -- 3. `Your Wish Is My Command` (Gatherer & canonical rendered)
  if sLow == "you may cast an instant or sorcery spell from your sideboard" then
    let consumed := if h1 : idx + 1 < sents.size then if lower (cleanClause sents[idx + 1]) == "if you cast a modal spell this way, you may choose an additional mode" then 2 else 1 else 1
    let body : Instruction := .optional .you none (.player (.inspectLibrary {
      source := .outsideTheGame .you 1
      action := .takeMatching (.any #[.hasType .instant, .hasType .sorcery]) (.exact (.const 1)) .exile
        { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false, castNow := true, extraModalMode := true } }
      rest := .leaveInPlace
    })) .noop
    return some { st with steps := steps.push (none, body), idx := idx + consumed }
  if sLow == "you may choose one card(s) from outside the game" ||
      sLow == "you may choose 1 card(s) from outside the game" then
    let restJoin := lower (String.intercalate " " ((sents.extract (idx + 1) sents.size).toList))
    if restJoin.contains "choose an additional mode" then
      let body : Instruction := .optional .you none (.player (.inspectLibrary {
        source := .outsideTheGame .you 1
        action := .takeMatching (.any #[.hasType .instant, .hasType .sorcery]) (.exact (.const 1)) .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false, castNow := true, extraModalMode := true } }
        rest := .leaveInPlace
      })) .noop
      return some { st with steps := steps.push (none, body), idx := sents.size }

  -- 4. `Call from the Grave` (Gatherer & canonical rendered)
  if sLow == "put a random creature from a random graveyard into play under your control" ||
      (sLow.startsWith "put " && sLow.contains "creature card in a graveyard" && sLow.contains "at random") then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (replaceCardNameOutsideQuotes sents[idx + 1] opts.cardName "this permanent"))
      if s1.contains "deals " && (s1.contains "casting cost" || s1.contains "mana value") then
        let body : Instruction := .bind ⟨0⟩
          (.moveZone (.inZones .anyGraveyard (.all #[.hasType .creature, .isKind .card])) (.battlefield .controller) .put
            { choice? := some { chooser := .controller, count := .exact (.const 1), atRandom := true, randomOwnerZone := true } })
          (.damage (.deal .this (.players .you) (.objectStat .manaValue (.stepObjects ⟨0⟩)) {}))
        return some { st with steps := steps.push (none, body), idx := idx + 2 }

  -- 5. `Cleaver Blow` (Gatherer & canonical rendered)
  if sLow == "destroy target [nonblack] creature [with mana value 3 or less] [an opponent controls]" ||
      (sLow.startsWith "destroy target creature" && sLow.contains "[bracket 0 -") then
    if h2 : idx + 2 < sents.size then
      let (slotIdx, ctx1) := ctx.pushTargetSlot {
        domain := .object .battlefield (.all #[
          .hasType .creature,
          .unlessBracketRemoved 0 (.not (.hasColor (.literal .black))),
          .unlessBracketRemoved 1 (.stat .manaValue .le (.const 3) false),
          .unlessBracketRemoved 2 (.controlledBy .opponent)
        ])
      }
      let spiritSpec : TokenSpec := .custom {
        types := #[.creature], subtypes := #[.spirit], colors := ColorSet.singleton .white
        power? := some (.const 1), toughness? := some (.const 1), keywords := #[.simple .flying]
      }
      let stepsCleaver : Array Instruction := #[
        .moveZone (.target slotIdx) .graveyard .destroy {},
        .player (.drawCards .you (.const 1)),
        .ifCond (.not (.castPred (.cleaveBracketRemoved 4))) (.life (.lose .you (.const 2))) .noop,
        .ifCond (.not (.castPred (.cleaveBracketRemoved 3)))
          (.seq #[
            .player (.drawCards (.controllerOf (.target slotIdx)) (.const 1)),
            .ifCond (.not (.castPred (.cleaveBracketRemoved 4))) (.life (.lose (.controllerOf (.target slotIdx)) (.const 2))) .noop
          ]) .noop,
        .ifCond (.castPred (.cleaveBracketRemoved 5))
          (.create (.tokens .you (.const 1) spiritSpec {}))
          (.create (.tokens .you (.const 1) spiritSpec { tapped := true }))
      ]
      return some { ctx := ctx1, steps := steps ++ stepsCleaver.map (none, ·), idx := sents.size }

  -- 6. `You Compleat Me` sentence 1 (`If your life total is greater than N, it becomes N`)
  if let some lifeRest := sl.dropPrefixLow? "if your life total is greater than " then
    if let some (n1Str, rhsStr) := splitFirstUnquotedCI? lifeRest ", " then
      if let some n1 := parseNatWord? n1Str then
        let n2? :=
          (dropPrefixCI? rhsStr "it becomes ").bind parseNatWord?
          |>.orElse fun _ => (dropPrefixCI? rhsStr "your life total becomes ").bind parseNatWord?
        if let some n2 := n2? then
          let body : Instruction := .ifCond (.cmp .gt (.playerMetric .life .you) (.const (Int.ofNat n1)))
            (.life (.set .you (.const (Int.ofNat n2)))) .noop
          return some { st with steps := steps.push (none, body), idx := idx + 1 }

  -- 7. `Flanking Licid` (Gatherer & canonical rendered)
  if normSelf.startsWith "this permanent loses this ability and becomes a creature enchantment that reads \"enchanted creature gains flanking\"" then
    if h2 : idx + 2 < sents.size then
      let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.hasType .creature) }
      let mod : ContinuousModification := .all #[
        .loseAllAbilities,
        .modifyTypes { mode := .set, types := #[.enchantment], subtypes := #[.aura] },
        .grantStatic #[.continuous none ObjectFilter.enchantedCreature (.grantKeywords #[.simple (.mechanic .flanking)])]
      ]
      let eff1 : Instruction := .installEffect (.applyContinuous (.untilControllerPaysToEnd { symbols := #[.colored .red] }) .this mod)
      let eff2 : Instruction := .permanent (.attach .this (.target slotIdx))
      return some { ctx := ctx1, steps := steps.push (none, eff1) |>.push (none, eff2), idx := idx + 3 }
  if (normSelf.startsWith "this permanent loses all abilities and becomes aura enchantment" ||
      normSelf.startsWith "this permanent loses all abilities, becomes an aura enchantment") &&
      normSelf.contains "flanking" && normSelf.contains "until you pay {r} to end this effect" then
    if h1 : idx + 1 < sents.size then
      let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.hasType .creature) }
      let mod : ContinuousModification := .all #[
        .loseAllAbilities,
        .modifyTypes { mode := .set, types := #[.enchantment], subtypes := #[.aura] },
        .grantStatic #[.continuous none ObjectFilter.enchantedCreature (.grantKeywords #[.simple (.mechanic .flanking)])]
      ]
      let eff1 : Instruction := .installEffect (.applyContinuous (.untilControllerPaysToEnd { symbols := #[.colored .red] }) .this mod)
      let eff2 : Instruction := .permanent (.attach .this (.target slotIdx))
      return some { ctx := ctx1, steps := steps.push (none, eff1) |>.push (none, eff2), idx := idx + 2 }

  -- 8. `Wormhole Warp` (Gatherer & canonical rendered)
  if sLow == "exile target creature an opponent controls" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1.contains "reveals cards from their sideboard at random until they reveal a nonland" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .opponent]) }
        let exI : Instruction := .moveZone (.target slotIdx) .exile .exile {}
        let inspI : Instruction := .player (.inspectLibrary {
          source := .revealSideboardRandomUntil (.controllerOf (.target slotIdx)) (.not (.hasType .land))
          chooser := .controllerOf (.target slotIdx)
          action := .takeMatching (.not (.hasType .land)) (.exact (.const 1)) .exile
            { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true } }
          rest := .leaveInPlace
        })
        return some { ctx := ctx1, steps := steps.push (none, exI) |>.push (none, inspI), idx := sents.size }

  -- 9. `Anax and Cymede & Kynaios and Tiro` (Gatherer & canonical rendered)
  if sLow == "each player may put a land card from their hand onto the battlefield, then each opponent who didn't draws a card" then
    let vP : VarId := ⟨0⟩
    let vPut : VarId := ⟨1⟩
    let p := PlayerExpr.stepPlayers vP
    let putI : Instruction := .moveZone (.inZones (.handOf p) (.all #[.hasType .land, .isKind .card]))
      (.battlefield (.player p)) .put { choice? := some { chooser := .player p, count := .exact (.const 1) } }
    let body : Instruction := .forEach (.eachPlayer .any) vP
      (.bind vPut (.optional p none putI .noop)
        (.ifCond (.all #[.playerPred p (.isOpponentOf .you), .not (.stepSucceeded vPut)]) (.player (.drawCards p (.const 1))) .noop))
    return some { st with steps := steps.push (none, body), idx := idx + 1 }
  if sLow == "for each a player, that player may put that player chooses one from land card in that player's hand onto the battlefield under that player's control" then
    if h1 : idx + 1 < sents.size then
      if (lower (cleanClause sents[idx + 1])).startsWith "if that player is an opponent of you" then
        let vP : VarId := ⟨0⟩
        let vPut : VarId := ⟨1⟩
        let p := PlayerExpr.stepPlayers vP
        let putI : Instruction := .moveZone (.inZones (.handOf p) (.all #[.hasType .land, .isKind .card]))
          (.battlefield (.player p)) .put { choice? := some { chooser := .player p, count := .exact (.const 1) } }
        let body : Instruction := .forEach (.eachPlayer .any) vP
          (.bind vPut (.optional p none putI .noop)
            (.ifCond (.all #[.playerPred p (.isOpponentOf .you), .not (.stepSucceeded vPut)]) (.player (.drawCards p (.const 1))) .noop))
        return some { st with steps := steps.push (none, body), idx := idx + 2 }

  -- 10. `Jund 'Em Out` (canonical rendered reparse)
  if let some fromList := sl.dropPrefixLow? "choose one at random from among " then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "create a copy of the chosen card" && s2.startsWith "you may cast the copy" then
        let normList := fromList.replace ", and " ", " |>.replace " and " ", "
        let names := normList.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
        let cards := names.filterMap NamedCopyCard.ofOracle? |>.toArray
        if !cards.isEmpty && cards.size == names.length then
          let freeCast := s2.contains "without paying its mana cost"
          return some { st with steps := steps.push (none, .stack (.createNamedCopyAndMayCast cards true freeCast false)), idx := idx + 3 }

  -- 11. `The Heron Moon` (Gatherer & canonical rendered)
  if sLow.contains "sacrifice it and create a copy of " || sLow.contains "sacrifice this permanent; create a copy of " || sLow.startsWith "create a copy of " then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "cast it without paying its mana cost" || s1 == "cast the copy without paying its mana cost" then
        if let some (pre, nameStr) := sl.splitFirstLow? "create a copy of " then
          if let some card := NamedCopyCard.ofOracle? (cleanClause nameStr) then
            let copyI : Instruction := .stack (.createNamedCopyAndMayCast #[card] false true true)
            let preLow := lower (cleanClause pre)
            if preLow.startsWith "then if it has thirteen or more release counters on it" ||
                preLow.startsWith "if it has thirteen or more release counters on it" ||
                preLow.startsWith "if the number of release counters on this permanent is 13 or greater" then
              let cond : Condition := .cmp .ge (.counterCount (some .release) .this) (.const 13)
              let body : Instruction := .ifCond cond (.seq #[.moveZone .this .graveyard .sacrifice {}, copyI]) .noop
              return some { st with steps := steps.push (none, body), idx := idx + 2 }
            else
              return some { st with steps := steps.push (none, copyI), idx := idx + 2 }

  return none

/-- Multi-sentence idioms for Duskmourn Commander (`DSC`) regular cards and Archenemy schemes. -/
@[noinline] private def tryParseDscMultiSentenceIdiom?
    (sents : Array String) (_sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 1. `Aminatou's Augury`: exile top 8, may put a land onto battlefield, until EOT for each nonland card type cast one free
  if sLow == "exile the top eight cards of your library" || sLow == "exile the top 8 cards of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "you may put a land card from among them onto the battlefield" &&
          s2.startsWith "until end of turn, for each nonland card type, you may cast " &&
          s2.endsWith " without paying its mana cost" then
        let (vEx, ctx1) := ctx.allocVar
        let exI : Instruction := .moveZone (.topOfLibrary .you (.const 8)) .exile .exile {}
        let putLand : Instruction := .optional .you none
          (.moveZone (.filter (.stepObjects vEx) (.hasType .land)) (.battlefield .controller) .put
            { choice? := some { chooser := .controller, count := .exact (.const 1) } }) .noop 1
        let castI : Instruction := .stack (.mayCastOrPlay (.stepObjects vEx)
          { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, onePerNonlandCardType := true })
        return some { ctx := ctx1, steps := steps.push (none, .bind vEx exI (.seq #[putLand, castI])), idx := idx + 3 }

  -- 2. `Deadbridge Chant`: choose a card at random in your graveyard; if creature -> battlefield; otherwise -> hand
  if sLow == "choose a card at random in your graveyard" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "if it's a creature card, put it onto the battlefield" ||
          s1 == "if it is a creature card, put it onto the battlefield") &&
          s2 == "otherwise, put it into your hand" then
        let (vCh, ctx1) := ctx.allocVar
        let body : Instruction := .bind vCh
          (.player (.chooseObjects .you (.inZones (.graveyardOf .you) .anyObject) (.exact (.const 1)) false true none))
          (.ifCond (.exists (.filter (.stepObjects vCh) (.hasType .creature)))
            (.moveZone (.stepObjects vCh) (.battlefield .controller) .put {})
            (.moveZone (.stepObjects vCh) (.hand .controller) .put {}))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 3. `Disorienting Choice`
  if sLow == "for each opponent, choose up to one target artifact or enchantment that player controls" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "for each permanent chosen this way, its controller may exile it" &&
          s2.startsWith "then if one or more of the chosen permanents are still on the battlefield, you search your library for up to that many land cards" then
        let slot : TargetSlot := {
          domain := .object .battlefield (.all #[.any #[.hasType .artifact, .hasType .enchantment], .controlledBy .thatPlayer])
          count := .upTo 1
          forEach? := some .opponent
        }
        let (slotIdx, ctx1) := ctx.pushTargetSlot slot
        let (vO, ctx2) := ctx1.allocLoopVar
        let stillOnBf : ObjectExpr := .inZones .battlefield (.sameAs (.target slotIdx))
        let body : Instruction := .seq #[
          .forEach (.eachObject (.target slotIdx)) vO
            (.optional (.controllerOf (.stepObjects vO)) none (.moveZone (.stepObjects vO) .exile .exile {}) .noop 1),
          .ifCond (.exists stillOnBf)
            (.player (.searchLibrary {
              searcher := .you
              zones := .yourLibrary
              filter := .hasType .land
              count := .upTo (.aggregate .count .one stillOnBf)
              dest := .battlefield .controller
              mods := { tapped := true }
              shuffle := true
            }))
            .noop
        ]
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 3 }

  -- 4. `Rashmi, Eternities Crafter`
  if sLow == "reveal the top card of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1.startsWith "you may cast it without paying its mana cost if it's a spell with lesser mana value" &&
          s2 == "if you don't cast it, put it into your hand" then
        let (vRev, ctx1) := ctx.allocVar
        let (vCast, ctx2) := ctx1.allocVar
        let revI : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const 1) true
          action := .none
          rest := .leaveInPlace
        })
        let castI : Instruction := .stack (.mayCastOrPlay (.stepObjects vRev)
          { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true, lesserMvThanObj? := some .triggerSubject })
        let body : Instruction := .bind vRev revI
          (.bind vCast castI (.ifCond (.not (.stepSucceeded vCast)) (.moveZone (.stepObjects vRev) (.hand .controller) .put {}) .noop))
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 3 }

  -- 5. `Spirit-Sister's Call`
  if sLow == "choose target permanent card in your graveyard" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "you may sacrifice a permanent that shares a card type with the chosen card" &&
          s2.startsWith "if you do, return the chosen card from your graveyard to the battlefield and it gains" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .object (.graveyardOf .you) (.isKind .permanentCard) }
        let (vSac, ctx2) := ctx1.allocVar
        let sacI : Instruction := .optional .you none
          (.moveZone (.inZones .battlefield (.all #[.controlledBy .you, .shares .cardType (.target slotIdx)]))
            .graveyard .sacrifice { choice? := some { chooser := .controller, count := .exact (.const 1) } })
          .noop 1
        let retI : Instruction := .moveZone (.target slotIdx) (.battlefield .controller) .put { exileIfWouldLeaveBattlefield := true }
        let body : Instruction := .bind vSac sacI (.ifCond (.stepSucceeded vSac) retI .noop)
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 3 }

  -- 6. `A Premonition of Your Demise`
  if sLow == "reveal the top two cards of your library and put them into your hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "when you reveal one or more nonland cards this way, this scheme deals damage equal to their total mana value to any target" ||
          s1 == "when you reveal one or more nonland cards this way, this permanent deals damage equal to their total mana value to any target" then
        let (vRev, ctx1) := ctx.allocVar
        let revI : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const 2) true
          action := .moveAll (.hand .controller) {}
          rest := .leaveInPlace
        })
        let nonlands : ObjectExpr := .filter (.stepObjects vRev) (.not (.hasType .land))
        let refl : Instruction := mkReflexiveWhenYouDo {
          targets := { slots := #[{ domain := .anyTarget .any }] }
          body := .damage (.deal .this (.targetSlot 0) (.aggregate .sum (.stat .manaValue) nonlands))
        }
        let body : Instruction := .bind vRev revI (.ifCond (.exists nonlands) refl .noop)
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 7. `My Wealth Will Bury You`
  if sLow == "create a number of treasure tokens equal to the number of artifacts and enchantments your opponents control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if they control fewer than four artifacts and enchantments, create four treasure tokens instead" then
        let ae : ObjectExpr := .inZones .battlefield (.all #[.any #[.hasType .artifact, .hasType .enchantment], .controlledBy .opponent])
        let cnt : ValueExpr := .aggregate .count .one ae
        let body : Instruction := .ifCond (.cmp .lt cnt (.const 4))
          (.create (.tokens .you (.const 4) (.predefined .treasure #[]) {}))
          (.create (.tokens .you cnt (.predefined .treasure #[]) {}))
        return some { ctx, steps := steps.push (none, body), idx := idx + 2 }

  -- 8. `My Will Is Irresistible`
  if sLow == "choose up to three nonland permanents you don't control" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "target opponent chooses one of those permanents" && s2 == "you gain control of the rest" then
        let (v1, ctx1) := ctx.allocVar
        let (slotIdx, ctx2) := ctx1.pushTargetSlot { domain := .player .opponent }
        let (v2, ctx3) := ctx2.allocVar
        let pool : ObjectExpr := .inZones .battlefield (.all #[.not (.hasType .land), .not (.controlledBy .you)])
        let rest : ObjectExpr := .filter (.stepObjects v1) (.not (.sameAs (.stepVar v2)))
        let body : Instruction := .bind v1 (.player (.chooseObjects .you pool (.upTo (.const 3)) false false none))
          (.bind v2 (.player (.chooseObjects (.target slotIdx) (.stepObjects v1) (.exact (.const 1)) false false none))
            (.installEffect (.applyContinuous .indefinite rest (.gainControl .you))))
        return some { ctx := ctx3, steps := steps.push (none, body), idx := idx + 3 }

  -- 9. `No Secret Is Hidden from Me`
  if sLow == "exile cards from the top of your library until you exile a nonland card" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "you may cast that card without paying its mana cost" &&
          s2 == "then if you control six or more lands, repeat this process once" then
        let proc : Instruction := .player (.inspectLibrary {
          source := .revealUntil .you (.not (.hasType .land)) (.const 1) true
          action := .moveAll .exile { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true } }
          rest := .leaveInPlace
        })
        let landsCond : Condition := .cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .land, .controlledBy .you]))) (.const 6)
        return some { ctx, steps := steps.push (none, .seq #[proc, .ifCond landsCond proc .noop]), idx := idx + 3 }

  -- 10. `Your Nightmares Are Delicious`
  if sLow == "each opponent who has more than five cards in hand discards cards equal to the difference" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "then if fewer than three cards were discarded this way, you draw three cards" then
        let (vDisc, ctx1) := ctx.allocVar
        let (vP, ctx2) := ctx1.allocLoopVar
        let p := PlayerExpr.stepPlayers vP
        let pf : PlayerFilter := { relation := .opponent, pred := .metric .handSize .gt (.const 5) }
        let discI : Instruction := .forEach (.eachPlayer pf false) vP
          (.moveZone (.inZones (.handOf p) .anyObject) .graveyard .discard
            { choice? := some { chooser := .player p, count := .exact (.binary .sub (.playerMetric .handSize p) (.const 5)) } })
        let body : Instruction := .bind vDisc discI
          (.ifCond (.cmp .lt (.stepMetric .movedCount vDisc) (.const 3)) (.player (.drawCards .you (.const 3) false)) .noop)
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 2 }

  -- 11. `Your Own Face Mocks You`
  if sLow == "choose up to two target creatures your opponents control" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "for each one, create a token that's a copy of it" &&
          s2 == "if you created fewer than two tokens this way, create a number of 4/4 colorless scarecrow artifact creature tokens with vigilance equal to the difference" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .opponent])
          count := .upTo 2
        }
        let (vCr, ctx2) := ctx1.allocVar
        let (vO, ctx3) := ctx2.allocLoopVar
        let scarecrowTok : TokenSpec := .custom {
          name? := some "Scarecrow"
          types := #[.artifact, .creature]
          subtypes := #[CardSubtype.ofOracleD "Scarecrow"]
          power? := some (.const 4)
          toughness? := some (.const 4)
          keywords := #[.simple .vigilance]
          abilities := #[]
        }
        let copyLoop : Instruction := .forEach (.eachObject (.target slotIdx)) vO
          (.create (.tokens .you (.const 1) (.copyOf (.stepObjects vO) #[]) {}))
        let body : Instruction := .bind vCr copyLoop
          (.ifCond (.cmp .lt (.stepMetric .createdCount vCr) (.const 2))
            (.create (.tokens .you (.binary .sub (.const 2) (.stepMetric .createdCount vCr)) scarecrowTok {}))
            .noop)
        return some { ctx := ctx3, steps := steps.push (none, body), idx := idx + 3 }

  -- 12. `Your Plans Mean Nothing`
  if sLow == "any number of target players each discard their hands" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "each opponent draws cards equal to the number of cards that player discarded minus one" &&
          s2 == "then if you discarded a card this way, draw seven cards" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .player .any, count := .anyNumber }
        let (vAll, ctx2) := ctx1.allocVar
        let (vP, ctx3) := ctx2.allocLoopVar
        let (vD, ctx4) := ctx3.allocVar
        let p := PlayerExpr.stepPlayers vP
        let pf : PlayerFilter := { relation := .anyPlayer, pred := .matchesExpr (.target slotIdx) }
        let loopBody : Instruction := .bind vD
          (.moveZone (.inZones (.handOf p) .anyObject) .graveyard .discard {})
          (.ifCond (.playerPred p (.isOpponentOf .you))
            (.player (.drawCards p (.binary .sub (.stepMetric .movedCount vD) (.const 1)) false))
            .noop)
        let body : Instruction := .bind vAll (.forEach (.eachPlayer pf false) vP loopBody)
          (.ifCond (.exists (.filter (.stepObjects vAll) (.ownedBy .you)))
            (.player (.drawCards .you (.const 7) false))
            .noop)
        return some { ctx := ctx4, steps := steps.push (none, body), idx := idx + 3 }

  -- 13. `I Am Duskmourn`: `"you may cast a spell from your hand without paying its mana cost. If you do, abandon this scheme."`
  if sLow == "you may cast a spell from your hand without paying its mana cost" ||
      sLow == "you may cast up to 1 of card in your hand now without paying their mana costs" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you do, abandon this scheme" then
        let (vCast, ctx1) := ctx.allocVar
        let castI : Instruction := .stack (.mayCastOrPlay
          (.inZones (.handOf .you) .anyObject)
          { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true, maxCasts? := some 1 })
        let body : Instruction := .bind vCast castI
          (.ifCond (.stepSucceeded vCast) (.player (.schemeAction true)) .noop)
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  return none

@[noinline] private def tryParseBlbMultiSentenceIdiom? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let idx := st.idx
  let ctx := st.ctx
  let steps := st.steps
  let sLow := sl.low

  -- 1. `Fecund Greenshell`: Look at the top card of your library. If it's a land card, you may put it onto the battlefield tapped. Otherwise, put it into your hand.
  if sLow == "look at the top card of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      let s1Ok :=
        s1 == "if it's a land card, you may put it onto the battlefield tapped" ||
        s1 == "if it is a land card, you may put it onto the battlefield tapped" ||
        s1 == "if there is those objects matching land, you may put those cards onto the battlefield under your control tapped" ||
        s1 == "if there is those objects matching land, you may return those cards onto the battlefield under your control tapped"
      let s2Ok :=
        s2 == "otherwise, put it into your hand" ||
        s2 == "if not (you do), put those cards into your hand" ||
        s2 == "if you don't, put those cards into your hand"
      if s1Ok && s2Ok then
        let (v0, c1) := ctx.allocVar
        let (v1, c2) := c1.allocVar
        let lookI : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const 1) false
          action := .none
          rest := .leaveInPlace
        })
        let putBf : Instruction := .ifCond
          (.exists (.filter (.stepObjects v0) (.hasType .land)))
          (.optional .you none (.moveZone (.stepObjects v0) (.battlefield .controller) .put { tapped := true }) .noop)
          .noop
        let putHand : Instruction := .ifCond (.not (.stepSucceeded v1))
          (.moveZone (.stepObjects v0) (.hand .controller) .put {}) .noop
        let body : Instruction := .bind v0 lookI (.bind v1 putBf putHand)
        return some { ctx := c2, steps := steps.push (none, body), idx := idx + 3 }

  -- 2. `Osteomancer Adept`: Until end of turn, you may cast <pred> spells from your graveyard by <cost> in addition to paying their other costs. If you cast a spell this way, that creature/it enters with a finality counter on it.
  if let some castRest := sl.dropPrefixLow? "until end of turn, you may cast " then
    if h1 : idx + 1 < sents.size then
      let s1 := cleanClause sents[idx + 1]
      let s1Low := lower s1
      if s1Low.startsWith "if you cast a spell this way, " && s1Low.contains "enters with " && s1Low.contains "counter on it" then
        if let some (.ruleModifying none rule) := qp.parseStatic (s!"You may cast {castRest}. {s1}") opts.cardName then
          return some { ctx, steps := steps.push (none, .installEffect (.applyRule .untilEndOfTurn rule)), idx := idx + 2 }

  -- 3. `Portent of Calamity`: Reveal the top X cards of your library. For each card type, you may exile a card of that type from among them. Put the rest into your graveyard. You may cast a spell from among the exiled cards without paying its mana cost if you exiled four or more cards this way. Then put the rest of the exiled cards into your hand.
  if sLow == "reveal the top x cards of your library" then
    if h4 : idx + 4 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      let s4 := lower (cleanClause sents[idx + 4])
      let s1Ok :=
        s1 == "for each card type, you may exile a card of that type from among them" ||
        s1 == "for each card type, you may put a card of that type from among the revealed cards into exile"
      let s2Ok := s2 == "put the rest into your graveyard"
      let s3Ok :=
        s3 == "you may cast a spell from among the exiled cards without paying its mana cost if you exiled four or more cards this way" ||
        (s3.startsWith "if " && s3.contains "4 or greater" && s3.contains "without paying")
      let s4Ok :=
        s4 == "then put the rest of the exiled cards into your hand" ||
        s4 == "put the rest of the exiled cards into your hand" ||
        (s4.startsWith "put " && s4.contains "in exile" && s4.endsWith "into your hand")
      if s1Ok && s2Ok && s3Ok && s4Ok then
        let (vEx, c1) := ctx.allocVar
        let inspI : Instruction := .player (.inspectLibrary {
          source := .topCards .you .chosenX true
          action := .takeOnePerCardType .exile
          rest := .graveyard
        })
        let castI : Instruction := .ifCond
          (.cmp .ge (.aggregate .count .one (.stepObjects vEx)) (.const 4))
          (.stack (.mayCastOrPlay (.stepObjects vEx) {
            duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true, maxCasts? := some 1
          }))
          .noop
        let handI : Instruction := .moveZone (.inZones .exile (.sameAs (.stepVar vEx))) (.hand .controller) .put {}
        let body : Instruction := .bind vEx inspI (.seq #[castI, handI])
        return some { ctx := c1, steps := steps.push (none, body), idx := idx + 5 }

  -- 4. `Thought-Stalker Warlock`: Choose target opponent. If they lost life this turn, they reveal their hand, you choose a nonland card from it, and they discard that card. Otherwise, they discard a card.
  if sLow == "choose target opponent" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "if they lost life this turn, they reveal their hand, you choose a nonland card from it, and they discard that card" &&
          s2 == "otherwise, they discard a card" then
        let (slotIdx, c1) := ctx.pushTargetSlot { domain := .player .opponent }
        let opp : PlayerExpr := .target slotIdx
        let cond : Condition := .cmp .ge (.playerMetric .lifeLostThisTurn opp) (.const 1)
        let onYes : Instruction := .moveZone (.inZones (.handOf opp) (.all #[.not (.hasType .land), .isKind .card]))
          .graveyard .discard { choice? := some { chooser := .player .you, count := .exact (.const 1), revealFirst := true } }
        let onNo : Instruction := .moveZone (.inZones (.handOf opp) .anyObject)
          .graveyard .discard { choice? := some { chooser := .player opp, count := .exact (.const 1) } }
        return some {
          ctx := { c1 with lastPlayer? := some opp }
          steps := steps.push (none, .ifCond cond onYes onNo)
          idx := idx + 3
        }
  -- Rendered round-trip form for `Thought-Stalker Warlock`:
  -- `"If target opponent's life lost this turn is 1 or greater, target opponent reveals their hand, you choose a nonland card from it, and that player discards it. Otherwise, that player discards a card."`
  if let some ifRest := sl.dropPrefixLow? "if " then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if (ifRest.toLower.startsWith "target opponent's life lost this turn is 1 or greater, " ||
          ifRest.toLower.startsWith "the life lost this turn of target opponent is 1 or greater, ") &&
          ifRest.toLower.contains "nonland card" && ifRest.toLower.contains "discard" &&
          (s1 == "otherwise, that player discards a card" || s1 == "otherwise, they discard a card") then
        let (slotIdx, c1) := ctx.pushTargetSlot { domain := .player .opponent }
        let opp : PlayerExpr := .target slotIdx
        let cond : Condition := .cmp .ge (.playerMetric .lifeLostThisTurn opp) (.const 1)
        let onYes : Instruction := .moveZone (.inZones (.handOf opp) (.all #[.not (.hasType .land), .isKind .card]))
          .graveyard .discard { choice? := some { chooser := .player .you, count := .exact (.const 1), revealFirst := true } }
        let onNo : Instruction := .moveZone (.inZones (.handOf opp) .anyObject)
          .graveyard .discard { choice? := some { chooser := .player opp, count := .exact (.const 1) } }
        return some {
          ctx := { c1 with lastPlayer? := some opp }
          steps := steps.push (none, .ifCond cond onYes onNo)
          idx := idx + 2
        }

  -- 5. `Season of Gathering` mode 2: `"Choose artifact or enchantment. Destroy all permanents of the chosen type."`
  --    (and its rendered resolution-time choice form `"Destroy [all] artifacts or destroy [all] enchantments"`).
  let mkArtOrEnchDestroy : Instruction :=
    .chooseModes {
      minModes := .const 1
      maxModes := .const 1
      chooseAtResolution := true
      modes := #[
        { body := .moveZone (.inZones .battlefield (.hasType .artifact)) .graveyard .destroy {} },
        { body := .moveZone (.inZones .battlefield (.hasType .enchantment)) .graveyard .destroy {} }
      ]
    }
  if sLow == "choose artifact or enchantment" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "destroy all permanents of the chosen type" then
        return some { ctx, steps := steps.push (none, mkArtOrEnchDestroy), idx := idx + 2 }
  if sLow == "destroy all artifacts or destroy all enchantments" ||
      sLow == "destroy artifacts or destroy enchantments" then
    return some { ctx, steps := steps.push (none, mkArtOrEnchDestroy), idx := idx + 1 }

  -- 6. `Coiling Rebirth`: `"Return target creature card from your graveyard to the battlefield. Then if the gift was promised and that creature isn't legendary, create a token that's a copy of that creature, except it's 1/1."`
  --    Bind the returned permanent (`v0`) so replacement effects that prevent entry or enter-as-copy legendary checks evaluate accurately.
  if sLow == "return target creature card from your graveyard to the battlefield" ||
      sLow == "return target creature card from your graveyard onto the battlefield under your control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      let isCoilingFollow :=
        (s1.startsWith "then if the gift was promised" || s1.startsWith "if the gift was promised") &&
        s1.contains "legendary" && s1.contains "create a token that's a copy of " && s1.contains "1/1"
      if isCoilingFollow then
        let (slotIdx, c1) := ctx.pushTargetSlot {
          domain := .object { zones := #[.graveyard], owner := .matching .you } (.all #[.hasType .creature, .isKind .card])
        }
        let (v0, c2) := c1.allocVar
        let retI : Instruction := .moveZone (.target slotIdx) (.battlefield .controller) .put {}
        let cond : Condition := .all #[
          .castPred (.giftPromised .this),
          .exists (.filter (.stepObjects v0) (.not (.hasSupertype .legendary)))
        ]
        let copyI : Instruction := .create (.tokens .you (.const 1) (.copyOf (.stepObjects v0) #[.setBasePT 1 1]) {})
        let body : Instruction := .bind v0 retI (.ifCond cond copyI .noop)
        return some {
          ctx := { c2 with lastSubject? := some (.stepObjects v0) }
          steps := steps.push (none, body)
          idx := idx + 2
        }

  let _ := sent
  return none

/-- OTJ multi-sentence idioms (`Binding Negotiation`, `Breeches, the Blastmaker`,
`Calamity, Galloping Inferno`, `Fortune, Loyal Steed`, `Great Train Heist` mode 3,
`Hollow Marauder`, `Step Between Worlds`). -/
@[noinline] private def tryParseOtjMultiSentenceIdiom?
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 1. `Step Between Worlds`: `"Each player may shuffle their hand and graveyard into their library. Each player who does draws seven cards."`
  if sLow == "each player may shuffle their hand and graveyard into their library" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if let some cntRest := dropPrefixCI? s1 "each player who does draws " then
        if let some nStr := (dropSuffixCI? cntRest " cards").orElse (fun _ => dropSuffixCI? cntRest " card") then
          if let some n := parseNatWord? nStr then
            return some { st with steps := steps.push (none, .player (.eachMayShuffleHandGraveyardDraw n)), idx := idx + 2 }

  -- 2. `Hollow Marauder`: `"any number of target opponents each discard a card. For each of those opponents who didn't discard a card with mana value 4 or greater, draw a card."`
  if sLow == "any number of target opponents each discard a card" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if let some condRest := dropPrefixCI? s1 "for each of those opponents who didn't discard " then
        if let some predStr := dropSuffixCI? condRest ", draw a card" then
          let pred : ObjectPred :=
            if let some np := parseNounPhrase predStr then
              match np.filter.pred with
              | .isKind .card => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
              | other => other
            else .stat .manaValue .ge (.const 4)
          let (slotIdx, c1) := ctx.pushTargetSlot { domain := .player .opponent, count := .anyNumber }
          return some {
            ctx := { c1 with lastPlayer? := some (.target slotIdx) }
            steps := steps.push (none, .player (.eachDiscardThenDrawIfNot (.target slotIdx) pred))
            idx := idx + 2
          }

  -- 3. `Great Train Heist` mode 3: `"Choose target opponent. Whenever a creature you control deals combat damage to that player this turn, create a tapped Treasure token."`
  if sLow == "choose target opponent" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "whenever a creature you control deals combat damage to that player this turn, create a tapped treasure token" ||
          s1 == "until end of turn, whenever a creature you control deals combat damage to target player, create a tapped treasure token" then
        let (slotIdx, c1) := ctx.pushTargetSlot { domain := .player .opponent }
        let opp : PlayerExpr := .target slotIdx
        let dt : DelayedTriggerSpec := {
          pattern := .damageDealt (.all #[.hasType .creature, .controlledBy .you])
            (.player { relation := .anyPlayer, pred := .matchesExpr opp }) true
          effect := { body := .create (.tokens .you (.const 1) (.predefined .treasure #[]) { tapped := true }) }
          duration := .untilEndOfTurn
          oneShot := false
        }
        return some {
          ctx := { c1 with lastPlayer? := some opp }
          steps := steps.push (none, .installEffect (.createDelayedTrigger dt))
          idx := idx + 2
        }
  if sLow == "whenever a creature you control deals combat damage to target opponent this turn, create a tapped treasure token" then
    let (slotIdx, c1) := ctx.pushTargetSlot { domain := .player .opponent }
    let opp : PlayerExpr := .target slotIdx
    let dt : DelayedTriggerSpec := {
      pattern := .damageDealt (.all #[.hasType .creature, .controlledBy .you])
        (.player { relation := .anyPlayer, pred := .matchesExpr opp }) true
      effect := { body := .create (.tokens .you (.const 1) (.predefined .treasure #[]) { tapped := true }) }
      duration := .untilEndOfTurn
      oneShot := false
    }
    return some {
      ctx := { c1 with lastPlayer? := some opp }
      steps := steps.push (none, .installEffect (.createDelayedTrigger dt))
      idx := idx + 1
    }

  -- 4. `Calamity, Galloping Inferno`: `"choose a nonlegendary creature that saddled it this turn and create a tapped and attacking token that's a copy of it"`
  if (sLow == "choose a nonlegendary creature that saddled it this turn and create a tapped and attacking token that's a copy of it") ||
      (sLow.startsWith "choose a nonlegendary creature that saddled " && sLow.endsWith " this turn, then create a tapped and attacking token that's a copy of those cards") ||
      (sLow.startsWith "choose a nonlegendary creature that saddled " && sLow.endsWith " this turn and create a tapped and attacking token that's a copy of it") then
    let (vCh, c1) := ctx.allocVar
    let pool : ObjectExpr := .inZones .battlefield (.all #[.not (.hasSupertype .legendary), .hasType .creature, .history (.saddledThisTurn .this)])
    let chI : Instruction := .player (.chooseObjects .you pool (.exact (.const 1)))
    let tokI : Instruction := .create (.tokens .you (.const 1) (.copyOf (.stepObjects vCh) #[]) { tapped := true, attacking := true })
    return some {
      ctx := { c1 with lastSubject? := some (.stepObjects vCh) }
      steps := steps.push (none, .bind vCh chI tokI)
      idx := idx + 1
    }
  -- Rendered round-trip form for `Calamity, Galloping Inferno`
  if sLow == "choose a nonlegendary creature that saddled it this turn" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.startsWith "create a tapped and attacking token that's a copy of " then
        let (vCh, c1) := ctx.allocVar
        let pool : ObjectExpr := .inZones .battlefield (.all #[.not (.hasSupertype .legendary), .hasType .creature, .history (.saddledThisTurn .this)])
        let chI : Instruction := .player (.chooseObjects .you pool (.exact (.const 1)))
        let tokI : Instruction := .create (.tokens .you (.const 1) (.copyOf (.stepObjects vCh) #[]) { tapped := true, attacking := true })
        return some {
          ctx := { c1 with lastSubject? := some (.stepObjects vCh) }
          steps := steps.push (none, .bind vCh chI tokI)
          idx := idx + 2
        }

  -- 5. `Fortune, Loyal Steed`: `"at end of combat, exile it and up to one creature that saddled it this turn, then return those cards to the battlefield under their owner's control"`
  if (sLow == "at end of combat, exile it and up to one creature that saddled it this turn, then return those cards to the battlefield under their owner's control") ||
      ((sLow.startsWith "at the beginning of the end of combat step" || sLow.startsWith "when the beginning of each end of combat step") &&
        sLow.contains "that saddled " && sLow.contains "exile ") then
    let (vCh, c1) := ctx.allocVar
    let pool : ObjectExpr := .inZones .battlefield (.all #[.hasType .creature, .history (.saddledThisTurn .this)])
    let chI : Instruction := .player (.chooseObjects .you pool (.upTo (.const 1)))
    let targetsEx : ObjectExpr := .union #[.inZones .battlefield (.sameAs .this), .stepObjects vCh]
    let blinkI : Instruction := .moveZone targetsEx .exile .exile { delayedReturn? := some (.immediately false .owner false) }
    let dt : DelayedTriggerSpec := {
      pattern := .stepBegins .endOfCombat (.player .any)
      effect := { body := .bind vCh chI blinkI }
      duration := .untilEndOfTurn
      oneShot := true
    }
    return some { ctx := c1, steps := steps.push (none, .installEffect (.createDelayedTrigger dt)), idx := idx + 1 }

  -- 6. `Breeches, the Blastmaker`: `"you may sacrifice an artifact. If you do, flip a coin. When you win the flip, copy that spell. You may choose new targets for the copy. When you lose the flip, Breeches deals damage equal to that spell's mana value to any target."`
  let mkBreeches : DiscourseCtx → (Instruction × DiscourseCtx) := fun c0 =>
    let (vFlip, c1) := c0.allocVar
    let winRefl : Effect := { body := .stack (.copyStackObject .triggerSubject (.const 1) true none false false none none false) }
    let loseRefl : Effect := {
      targets := { slots := #[{ domain := .anyTarget, count := .exact 1 }] }
      body := .damage (.deal .this (.targetSlot 0) (.objectStat .manaValue .triggerSubject))
    }
    let winTrig := mkReflexiveWhenYouDo winRefl
    let loseTrig := mkReflexiveWhenYouDo loseRefl
    let onSac : Instruction := .bind vFlip (.player (.flipCoin .you (.const 1)))
      (.ifCond (.cmp .ge (.stepMetric .headsCount vFlip) (.const 1)) winTrig loseTrig)
    let sacCost : CostSpec := { items := #[.sacrifice (.count (.const 1)) (.filter (.hasType .artifact))], bindVar? := none }
    (.optional .you (some sacCost) onSac .noop 1, c1)
  if sLow == "you may sacrifice an artifact" then
    if h4 : idx + 4 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      let s4 := lower (cleanClause sents[idx + 4])
      if s1 == "if you do, flip a coin" &&
          s2 == "when you win the flip, copy that spell" &&
          s3 == "you may choose new targets for the copy" &&
          s4.startsWith "when you lose the flip, " && s4.contains "deals damage equal to that spell's mana value to any target" then
        let (bInstr, c1) := mkBreeches ctx
        return some { ctx := c1, steps := steps.push (none, bInstr), idx := idx + 5 }
    -- Rendered round-trip form for `Breeches, the Blastmaker`
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause sents[idx + 3])
      if s1 == "if you do, flip a coin; if the number of coins that came up heads is 1 or greater, when you do, copy that spell" &&
          s2 == "you may choose new targets for the copy" &&
          s3.startsWith "otherwise, when you do, " && s3.contains "mana value damage to any target" then
        let (bInstr, c1) := mkBreeches ctx
        return some { ctx := c1, steps := steps.push (none, bInstr), idx := idx + 4 }

  -- 7. `Binding Negotiation`: `"Target opponent reveals their hand. You may choose a nonland card from it. If you do, they discard it. Otherwise, you may put a face-up exiled card they own into their graveyard."`
  if sLow == "target opponent reveals their hand" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause sents[idx + 3])
      let isGatherer :=
        s1 == "you may choose a nonland card from it" &&
        s2 == "if you do, they discard it" &&
        s3 == "otherwise, you may put a face-up exiled card they own into their graveyard"
      let isRendered :=
        (s1 == "you may choose a nonland card" || s1 == "you may choose a nonland card in target player's hand") &&
        s2 == "if there is those objects, discard those cards" &&
        s3.startsWith "otherwise, you may put " && s3.contains "face-up card " && s3.contains "in exile into its owner's graveyard"
      if isGatherer || isRendered then
        let (slotIdx, c1) := ctx.pushTargetSlot { domain := .player .opponent }
        let opp : PlayerExpr := .target slotIdx
        let (vCh, c2) := c1.allocVar
        let revI : Instruction := .player (.reveal opp (.inZones (.handOf opp) .anyObject))
        let chPool : ObjectExpr := .inZones (.handOf opp) (.all #[.not (.hasType .land), .isKind .card])
        let optCh : Instruction := .optional .you none (.player (.chooseObjects .you chPool (.exact (.const 1)))) .noop 1
        let exPool : ObjectExpr := .inZones .exile (.all #[.isKind .card, .ownedBy (.ofExpr opp), .isFaceDown false])
        let onElse : Instruction := .optional .you none
          (.moveZone exPool .graveyard .put { choice? := some { chooser := .player .you, count := .exact (.const 1) } }) .noop 1
        let body : Instruction := .seq #[revI, .bind vCh optCh (.ifCond (.exists (.stepObjects vCh)) (.moveZone (.stepObjects vCh) .graveyard .discard {}) onElse)]
        return some {
          ctx := { c2 with lastPlayer? := some opp }
          steps := steps.push (none, body)
          idx := idx + 4
        }

  -- 8. `Caustic Bronco`: `"reveal the top card of your library and put it into your hand. You lose life equal to that card's mana value if this creature isn't saddled. Otherwise, each opponent loses that much life."`
  let mkBronco : DiscourseCtx → (Instruction × DiscourseCtx) := fun c0 =>
    let (vCard, c1) := c0.allocVar
    let inspI : Instruction := .player (.inspectLibrary {
      source := .topCards .you (.const 1) true
      action := .moveAll (.hand .controller) {} .anyObject
      rest := .leaveInPlace
    })
    let mv : ValueExpr := .objectStat .manaValue (.stepObjects vCard)
    let cond : Condition := .not (Condition.thisMatches (.hasDesignation .saddled))
    let body : Instruction := .bind vCard inspI (.ifCond cond (.life (.lose .you mv)) (.life (.lose .opponents mv)))
    (body, c1)
  if sLow == "reveal the top card of your library and put it into your hand" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "you lose life equal to that card's mana value if this creature isn't saddled" ||
          s1 == "if this permanent isn't saddled, you lose life equal to those cards's mana value" ||
          s1 == "if this creature isn't saddled, you lose life equal to those cards's mana value") &&
          (s2 == "otherwise, each opponent loses that much life" ||
           s2 == "otherwise, each opponent loses life equal to those cards's mana value") then
        let (bInstr, c1) := mkBronco ctx
        return some { ctx := c1, steps := steps.push (none, bInstr), idx := idx + 3 }
  if sLow == "reveal the top card of your library" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause sents[idx + 3])
      if (s1 == "put it into your hand" || s1 == "put that card into your hand" || s1 == "put all cards revealed this way into your hand") &&
          s2.startsWith "if this permanent isn't saddled, you lose life equal to " &&
          s3.startsWith "otherwise, each opponent loses life equal to " then
        let (bInstr, c1) := mkBronco ctx
        return some { ctx := c1, steps := steps.push (none, bInstr), idx := idx + 4 }

  return none

@[noinline] private def tryParseOtpMultiSentenceIdiom? (sents : Array String) (sl : LowerSlice)
    (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let idx := st.idx
  let ctx := st.ctx
  let steps := st.steps
  let sLow := sl.low

  -- 1. `Back for More`: `"Return target creature card from your graveyard to the battlefield. When you do, it fights up to one target creature you don't control."`
  if sLow == "return target creature card from your graveyard to the battlefield" ||
      sLow == "return target creature card in your graveyard to the battlefield" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "when you do, it fights up to one target creature you don't control" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object (.graveyardOf .you) (.all #[.hasType .creature, .isKind .card])
        }
        let (vRet, ctx2) := ctx1.allocVar
        let reflEff : Effect := {
          targets := { slots := #[{
            domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)])
            count := .upTo 1
          }] }
          body := .damage (.fight (.stepObjects vRet) (.target 0) false)
        }
        let body : Instruction := .bind vRet
          (.moveZone (.target slotIdx) (.battlefield .controller) .put {})
          (.ifCond (.stepSucceeded vRet) (mkReflexiveWhenYouDo reflEff) .noop)
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 2 }

  -- 2. `Indomitable Creativity`: `"Destroy X target artifacts and/or creatures. For each permanent destroyed this way, its controller reveals cards from the top of their library until an artifact or creature card is revealed and exiles that card. Those players put the exiled cards onto the battlefield, then shuffle."`
  if sLow == "destroy x target artifacts and/or creatures" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "for each permanent destroyed this way, its controller reveals cards from the top of their library until an artifact or creature card is revealed and exiles that card" &&
          s2 == "those players put the exiled cards onto the battlefield, then shuffle" then
        let artOrCre : ObjectPred := .any #[.hasType .artifact, .hasType .creature]
        let (slotIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield artOrCre
          count := .exactX
        }
        let (vDest, ctx2) := ctx1.allocVar
        let (vEx, ctx3) := ctx2.allocVar
        let (vP1, ctx4) := ctx3.allocLoopVar
        let (vP2, ctx5) := ctx4.allocLoopVar
        let cntFor (vp : VarId) : ValueExpr :=
          .aggregate .count .one (.filter (.stepObjects vDest) (.controlledBy (.ofExpr (.stepPlayers vp))))
        let revealLoop : Instruction := .forEach (.eachPlayer .any false) vP1
          (.ifCond (.cmp .gt (cntFor vP1) (.const 0))
            (.player (.inspectLibrary {
              source := .revealUntil (.stepPlayers vP1) artOrCre (cntFor vP1) false
              action := .moveAll .exile {}
              rest := .leaveInPlace
            }))
            .noop)
        let putExiled : Instruction :=
          .moveZone (.inZones .exile (.sameAs (.stepVar vEx))) (.battlefield .owner) .put {}
        let shuffleLoop : Instruction := .forEach (.eachPlayer .any false) vP2
          (.ifCond (.cmp .gt (cntFor vP2) (.const 0))
            (.player (.shuffle (.stepPlayers vP2)))
            .noop)
        let body : Instruction := .bind vDest
          (.moveZone (.target slotIdx) .graveyard .destroy {})
          (.bind vEx revealLoop (.seq #[putExiled, shuffleLoop]))
        return some { ctx := ctx5, steps := steps.push (none, body), idx := idx + 3 }

  -- 3. `Surgical Extraction`: `"Choose target card in a graveyard other than a basic land card. Search its owner's graveyard, hand, and library for any number of cards with the same name as that card and exile them. Then that player shuffles."`
  if sLow == "choose target card in a graveyard other than a basic land card" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "search its owner's graveyard, hand, and library for any number of cards with the same name as that card and exile them" &&
          (s2 == "then that player shuffles" || s2 == "then that player shuffles their library") then
        let (slotIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object { zones := #[.graveyard], owner := .any }
            (.all #[.isKind .card, .not (.all #[.hasSupertype .basic, .hasType .land])])
        }
        let body : Instruction := .player (.searchLibrary {
          searcher := .you
          zones := { zones := #[.graveyard, .hand, .library], owner := .ofPlayer (.ownerOf (.target slotIdx)) }
          filter := .shares .name (.target slotIdx)
          count := .anyNumber
          reveal := false
          dest := .exile
          mods := {}
          shuffle := true
          mandatoryLibrary := true
        })
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  return none

/-- Multi-sentence and structured idioms for *Outlaws of Thunder Junction Commander* (`OTC`)
cards and their canonical `PrintOracle` round-trip forms. -/
@[noinline] private def tryParseOtcMultiSentenceIdiom? (sents : Array String) (sl : LowerSlice)
    (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let idx := st.idx
  let ctx := st.ctx
  let steps := st.steps
  let sLow := sl.low

  -- 1. `Arcane Heist`: cast target instant or sorcery card from an opponent's graveyard free + exile replacement
  if sLow == "you may cast target instant or sorcery card from an opponent's graveyard without paying its mana cost" ||
      sLow == "you may cast target instant or sorcery card in an opponent's graveyard now without paying their mana costs" ||
      sLow == "you may cast target instant or sorcery card from an opponent's graveyard now without paying their mana costs" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if that spell would be put into their graveyard, exile it instead" ||
          s1 == "if a spell cast this way would be put into a graveyard, exile it instead" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .opponentGraveyard
            (.all #[.any #[.hasType .instant, .hasType .sorcery], .isKind .card])
        }
        let body : Instruction := .stack (.mayCastOrPlay (.target slotIdx) {
          duration := .untilEndOfTurn, landsAllowed := false, freeCast := true,
          castNow := true, exileOnResolveInstead := true
        })
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 2. `Baleful Mastery`: `"If the {1}{B} cost was paid, an opponent draws a card."`
  if sLow == "if the {1}{b} cost was paid, an opponent draws a card" ||
      sLow == "if its alternative cost was paid, an opponent of your choice draws a card" ||
      sLow == "if its alternative cost was paid, an opponent draws a card" then
    let body : Instruction := .ifCond (.castPred (.selfAltCostPaid .this))
      (.player (.drawCards (.chosenBy .you (.exact 1) .opponent) (.const 1))) .noop
    return some { ctx, steps := steps.push (none, body), idx := idx + 1 }

  -- 3. `Bloodthirsty Adversary`: pay {2}{R} any number of times -> reflexive trigger counters + exile/copy/cast
  if sLow == "you may pay {2}{r} any number of times" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "when you pay this cost one or more times, put that many +1/+1 counters on this creature, then exile up to that many target instant and/or sorcery cards with mana value 3 or less from your graveyard and copy them" &&
          s2 == "you may cast any number of the copies without paying their mana costs" then
        let reflEff : Effect := {
          targets := { slots := #[{
            domain := .object .yourGraveyard
              (.all #[.any #[.hasType .instant, .hasType .sorcery], .stat .manaValue .le (.const 3), .isKind .card])
            count := .upToX
            xBound? := some .eventAmount
          }] }
          body := .seq #[
            .permanent (.modifyCounters (.put .plusOnePlusOne .eventAmount) .this),
            .bind ⟨0⟩ (.moveZone (.target 0) .exile .exile {})
              (.bind ⟨1⟩ (.stack (.copyStackObject (.stepObjects ⟨0⟩) (.const 1) false))
                (.stack (.mayCastOrPlay (.stepObjects ⟨1⟩)
                  { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true })))
          ]
        }
        let body : Instruction := .optional .you
          (some (CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .red)))
          (mkReflexiveWhenYouDo reflEff) .noop 0
        return some { ctx, steps := steps.push (none, body), idx := idx + 3 }
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.startsWith "when you do, put " && s1.contains "+1/+1 counters on this permanent" &&
          s1.contains "with mana value 3 or less" && s1.contains "without paying their mana costs" then
        let reflEff : Effect := {
          targets := { slots := #[{
            domain := .object .yourGraveyard
              (.all #[.any #[.hasType .instant, .hasType .sorcery], .stat .manaValue .le (.const 3), .isKind .card])
            count := .upToX
            xBound? := some .eventAmount
          }] }
          body := .seq #[
            .permanent (.modifyCounters (.put .plusOnePlusOne .eventAmount) .this),
            .bind ⟨0⟩ (.moveZone (.target 0) .exile .exile {})
              (.bind ⟨1⟩ (.stack (.copyStackObject (.stepObjects ⟨0⟩) (.const 1) false))
                (.stack (.mayCastOrPlay (.stepObjects ⟨1⟩)
                  { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true })))
          ]
        }
        let body : Instruction := .optional .you
          (some (CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .red)))
          (mkReflexiveWhenYouDo reflEff) .noop 0
        return some { ctx, steps := steps.push (none, body), idx := idx + 2 }

  -- 4. `Brainstealer Dragon`: exile top card of each opponent's library, play while exiled, spend mana as any color
  if sLow == "exile the top card of each opponent's library" then
    let body : Instruction := .moveZone (.topOfLibrary .opponents (.const 1)) .exile .exile {
      grantPlayPerm? := some {
        duration := .whileInZone .this .exile, landsAllowed := true, anyManaColor := true
      }
    }
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "you may play those cards for as long as they remain exiled" &&
          s2 == "if you cast a spell this way, you may spend mana as though it were mana of any color to cast it" then
        return some { ctx, steps := steps.push (none, body), idx := idx + 3 }
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "you may play those cards for as long as this permanent remains exiled, and mana of any type can be spent to cast them" then
        return some { ctx, steps := steps.push (none, body), idx := idx + 2 }

  -- 5. `Council's Judgment` / `Prime Minister's Cabinet Room`: Will of the council — vote for a nonland permanent / creature you don't control; exile most votes
  if sLow == "starting with you, each player votes for a nonland permanent you don't control" ||
      sLow == "starting with you, each player votes for a creature you don't control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "exile each permanent with the most votes or tied for most votes" ||
          s1 == "exile each creature with the most votes or tied for most votes" then
        let pred : ObjectPred :=
          if sLow.contains "creature" then .all #[.hasType .creature, .not (.controlledBy .you)]
          else .all #[.not (.hasType .land), .not (.controlledBy .you)]
        let body : Instruction := .player (.willOfTheCouncilExile pred)
        return some { ctx, steps := steps.push (none, body), idx := idx + 2 }

  -- 6. `Cunning Rhetoric`: exile top card of that player's library, play while exiled, spend mana as any color
  if sLow == "exile the top card of that player's library" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "you may play that card for as long as it remains exiled, and you may spend mana as though it were mana of any color to cast it" ||
          s1 == "you may play those cards for as long as this permanent remains exiled, and mana of any type can be spent to cast them" then
        let body : Instruction := .moveZone (.topOfLibrary (.triggerPlayer .actor) (.const 1)) .exile .exile {
          grantPlayPerm? := some {
            duration := .whileInZone .this .exile, landsAllowed := true, anyManaColor := true
          }
        }
        return some { ctx, steps := steps.push (none, body), idx := idx + 2 }

  -- 7. `Epic Experiment`: exile top X, cast instant/sorcery MV ≤ X free now, rest to graveyard
  if sLow == "exile the top x cards of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "you may cast instant and sorcery spells with mana value x or less from among them without paying their mana costs" ||
          (s1.startsWith "you may cast " && s1.contains "mana value x or less" && s1.contains "without paying their mana costs")) &&
          (s2 == "then put all cards exiled this way that weren't cast into your graveyard" ||
           s2 == "put those cards into its owner's graveyard" ||
           s2 == "return those cards into its owner's graveyard" ||
           s2 == "put those cards into their owners' graveyards") then
        let (vEx, ctx1) := ctx.allocVar
        let body : Instruction := .bind vEx
          (.moveZone (.topOfLibrary .you .chosenX) .exile .exile {})
          (.seq #[
            .stack (.mayCastOrPlay (.stepObjects vEx) {
              duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true,
              filter? := some (.all #[.any #[.hasType .instant, .hasType .sorcery], .stat .manaValue .le .chosenX])
            }),
            .moveZone (.stepObjects vEx) .graveyard .put {}
          ])
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 8. `Extract Brain`: target opponent chooses X cards from hand, look at them, cast 1 free now
  if sLow == "target opponent chooses x cards from their hand" ||
      sLow == "target opponent chooses x cards in that player's hand" ||
      sLow == "target opponent chooses x cards in their hand" ||
      sLow == "target opponent chooses x from among card in target opponent's hand" ||
      sLow == "target opponent chooses x from among permanent in target opponent's hand" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "look at those cards") &&
          (s2 == "you may cast a spell from among them without paying its mana cost" ||
           s2 == "you may cast up to 1 of those cards now without paying their mana costs") then
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
        let (vCh, ctx2) := ctx1.allocVar
        let body : Instruction := .bind vCh
          (.player (.chooseObjects (.target slotIdx) (.inZones (.handOf (.target slotIdx)) .anyObject) (.exact .chosenX)))
          (.seq #[
            .player (.reveal .you (.stepObjects vCh) none false true),
            .stack (.mayCastOrPlay (.stepObjects vCh) {
              duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true,
              maxCasts? := some 1
            })
          ])
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 3 }

  -- 9. `Finale of Promise`: up to 1 instant + up to 1 sorcery MV ≤ X from GY, cast free + exile repl, if X ≥ 10 copy twice
  if sLow == "you may cast up to one target instant card and/or up to one target sorcery card from your graveyard each with mana value x or less without paying their mana costs" ||
      (sLow.startsWith "you may cast " && sLow.contains "instant card" && sLow.contains "sorcery card" && sLow.contains "mana value x or less") then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "if a spell cast this way would be put into your graveyard, exile it instead" ||
          s1 == "if a spell cast this way would be put into a graveyard, exile it instead") &&
          (s2 == "if x is 10 or more, copy each of those spells twice" ||
           s2 == "if x is 10 or greater, copy those cards 2 times. you may choose new targets for the copies" ||
           s2.startsWith "if x is 10 or greater, copy those cards") then
        let (slot0, ctx1) := ctx.pushTargetSlot {
          domain := .object .yourGraveyard (.all #[.hasType .instant, .stat .manaValue .le .chosenX, .isKind .card])
          count := .upTo 1
        }
        let (_, ctx2) := ctx1.pushTargetSlot {
          domain := .object .yourGraveyard (.all #[.hasType .sorcery, .stat .manaValue .le .chosenX, .isKind .card])
          count := .upTo 1
        }
        let _ := slot0
        let (vCast, ctx3) := ctx2.allocVar
        let body : Instruction := .bind vCast
          (.stack (.mayCastOrPlay .allTargets {
            duration := .untilEndOfTurn, landsAllowed := false, freeCast := true,
            castNow := true, exileOnResolveInstead := true
          }))
          (.ifCond (.cmp .ge .chosenX (.const 10))
            (.stack (.copyStackObject (.stepObjects vCast) (.const 2) true))
            .noop)
        let extraConsume :=
          if h3 : idx + 3 < sents.size then
            let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
            if s3 == "you may choose new targets for the copies" ||
                s3 == "you may choose new targets for the copy" then 4 else 3
          else 3
        return some { ctx := ctx3, steps := steps.push (none, body), idx := idx + extraConsume }

  -- 10. `Marshal's Anthem`: return up to X target creature cards from your graveyard to BF, where X is times kicked
  if sLow == "return up to x target creature cards from your graveyard to the battlefield, where x is the number of times this enchantment was kicked" ||
      sLow == "return up to x target creature cards from your graveyard onto the battlefield under your control, where x is the number of times this permanent was kicked" ||
      sLow == "return up to x target creature cards from your graveyard to the battlefield, where x is the number of times this permanent was kicked" then
    let (slotIdx, ctx1) := ctx.pushTargetSlot {
      domain := .object .yourGraveyard (.all #[.hasType .creature, .isKind .card])
      count := .upToX
      xBound? := some (.castCount .kicked .this)
    }
    let body : Instruction := .moveZone (.target slotIdx) (.battlefield .controller) .put {}
    return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 1 }

  -- 11. `Nashi, Moon Sage's Scion`: exile top card of each player's library; until EOT play one paying life = MV
  if sLow == "exile the top card of each player's library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "until end of turn, you may play one of those cards" || s1 == "you may play up to 1 of those cards until end of turn") &&
          s2 == "if you cast a spell this way, pay life equal to its mana value rather than paying its mana cost" then
        let (vEx, ctx1) := ctx.allocVar
        let body : Instruction := .bind vEx
          (.moveZone (.topOfLibrary (.matching .anyPlayer .any) (.const 1)) .exile .exile {})
          (.stack (.mayCastOrPlay (.stepObjects vEx) {
            duration := .untilEndOfTurn, landsAllowed := true, payLifeInsteadOfMana := true,
            maxCasts? := some 1
          }))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.startsWith "you may play up to 1 of those cards until end of turn" &&
          (s1.contains "pay life equal to its mana value" ||
           s1.contains "paying life equal to their mana value") then
        let (vEx, ctx1) := ctx.allocVar
        let body : Instruction := .bind vEx
          (.moveZone (.topOfLibrary (.matching .anyPlayer .any) (.const 1)) .exile .exile {})
          (.stack (.mayCastOrPlay (.stepObjects vEx) {
            duration := .untilEndOfTurn, landsAllowed := true, payLifeInsteadOfMana := true,
            maxCasts? := some 1
          }))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 12. `Predators' Hour`: creatures you control gain menace and combat-damage face-down exile + play-while-exiled trigger
  if (sLow.startsWith "until end of turn, creatures you control gain menace and " ||
      sLow.startsWith "creatures you control gain menace and ") &&
      sLow.contains "combat damage to a player, exile the top card of that player's library face down" &&
      sLow.contains "as long as" && sLow.contains "exiled" then
    let trig : TriggeredAbility := {
      word := .whenever
      pattern := .damageDealt (.sameAs .this) (.player .any) (combatOnly := true)
      grouping := .perOccurrence
      effect := {
        body := .moveZone (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) .exile .exile {
          enterFaceDown := true
          controllerMayLookAt := true
          grantPlayPerm? := some {
            duration := .whileInZone .this .exile, landsAllowed := true, anyManaColor := true
          }
        }
      }
    }
    let body : Instruction := .installEffect (.applyContinuous .untilEndOfTurn
      (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))
      (.all #[.grantKeywords #[.simple .menace], .grantTriggered #[trig]]))
    return some { ctx, steps := steps.push (none, body), idx := idx + 1 }

  -- 13. `Seize the Spotlight`: each opponent chooses fame or fortune; fame -> steal/untap/haste; fortune -> draw + Treasure
  if sLow == "each opponent chooses fame or fortune" then
    let mkSeize (consumed : Nat) : EffectLoopState :=
      let (vVoter, ctx1) := ctx.allocLoopVar
      let (vSteal, ctx2) := ctx1.allocVar
      let onFame : Instruction := .bind vSteal
        (.player (.chooseObjects .you
          (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers vVoter))]))
          (.exact (.const 1))))
        (.seq #[
          .installEffect (.applyContinuous .untilEndOfTurn (.stepObjects vSteal) (.gainControl .you)),
          .permanent (.setTapped (.stepObjects vSteal) false),
          .installEffect (.applyContinuous .untilEndOfTurn (.stepObjects vSteal) (.grantKeywords #[.simple .haste]))
        ])
      let onFortune : Instruction := .seq #[
        .player (.drawCards .you (.const 1)),
        .create (.tokens .you (.const 1) (.predefined .treasure #[]) {})
      ]
      let body : Instruction := .councilsDilemma "fame" "fortune" vVoter onFame onFortune
        (batched := false) (voters := .opponent) (isVote := false)
      { ctx := ctx2, steps := steps.push (none, body), idx := idx + consumed }
    if h6 : idx + 6 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s5 := lower (cleanClause (sents[idx + 5]'(by omega)))
      let s6 := lower (cleanClause sents[idx + 6])
      if s1 == "for each player who chose fame, choose a creature that player controls" &&
          s5 == "for each player who chose fortune, draw a card" &&
          s6 == "create a treasure token" then
        return some (mkSeize 7)
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      let isGatherer :=
        s1 == "for each player who chose fame, gain control of a creature that player controls until end of turn" &&
        s2 == "untap those creatures and they gain haste until end of turn"
      let isCanonical :=
        s1.startsWith "for each player who chose fame, " && s2.startsWith "for each player who chose fortune, "
      if isGatherer || isCanonical then
        let consumed := if isGatherer && idx + 3 < sents.size then 4 else 3
        return some (mkSeize consumed)

  -- 14. `Winding Way`: choose creature or land; reveal top 4; matching -> hand, rest -> graveyard
  if sLow == "choose creature or land" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "reveal the top four cards of your library" || s1 == "reveal the top 4 cards of your library") &&
          (s2 == "put all cards of the chosen type revealed this way into your hand and the rest into your graveyard" ||
           (s2.contains "of the chosen type" && s2.contains "into your hand")) then
        let (vTy, ctx1) := ctx.allocVar
        let body : Instruction := .bind vTy
          (.player (.choose .you (.cardType #[.creature, .land])))
          (.player (.inspectLibrary {
            source := .topCards .you (.const 4) true
            action := .moveAll (.hand .controller) {} (.hasCardTypeFromStep vTy)
            rest := .graveyard
            chooser := .you
          }))
        let extra :=
          if h3 : idx + 3 < sents.size then
            let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
            if s3 == "put the rest into your graveyard" then 4 else 3
          else 3
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + extra }

  -- 14b. `Ral Zarek` (-7): `"Flip N coins. Take an extra turn after this one for each coin that comes up heads."`
  if let some flipRest := sl.dropPrefixLow? "flip " then
    if let some cntStr := (dropSuffixCI? flipRest " coins").orElse (fun _ => dropSuffixCI? flipRest " coin") then
      if let some cntV := parseValueWithCtx ctx cntStr then
        if h1 : idx + 1 < sents.size then
          let s1 := lower (cleanClause sents[idx + 1])
          if s1 == "take an extra turn after this one for each coin that comes up heads" then
            let (vFlip, ctx1) := ctx.allocVar
            let body : Instruction := .bind vFlip
              (.player (.flipCoin .you cntV true))
              (.turn (.extraTurn .you none false (.stepMetric .headsCount vFlip)))
            return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 14c. `Niv-Mizzet Reborn`: reveal top 10, take one per exact color pair to hand, rest bottom random
  if sLow == "reveal the top ten cards of your library" || sLow == "reveal the top 10 cards of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "for each color pair, choose a card that's exactly those colors from among them" then
        let mkNiv (consumed : Nat) : EffectLoopState :=
          let body : Instruction := .player (.inspectLibrary {
            source := .topCards .you (.const 10) true
            action := .takeOnePerExactColorPair (.hand .controller)
            rest := .bottomRandom
            chooser := .you
          })
          { ctx, steps := steps.push (none, body), idx := idx + consumed }
        if s2 == "put the chosen cards into your hand and the rest on the bottom of your library in a random order" then
          return some (mkNiv 3)
        if s2 == "put the chosen cards into your hand" then
          if h3 : idx + 3 < sents.size then
            let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
            if s3 == "put the rest on the bottom of your library in a random order" then
              return some (mkNiv 4)

  -- 14d. `Infernal Tutor`: Reveal + same-name search, or Hellbent unconditional search
  let mkInfernalTutor (c0 : DiscourseCtx) (consumed : Nat) : EffectLoopState :=
    let noHand : Condition := .cmp .eq (.playerMetric .handSize .you) (.const 0)
    let hellbentSearch : Instruction := .player (.searchLibrary {
      zones := .yourLibrary, filter := .anyObject, count := .exact (.const 1),
      dest := .hand .controller, reveal := false, shuffle := true
    })
    let (vRev, c1) := c0.allocVar
    let normalBranch : Instruction := .bind vRev
      (.player (.reveal .you (.inZones .yourHand .anyObject) (some (.exact (.const 1)))))
      (.player (.searchLibrary {
        zones := .yourLibrary, filter := .shares .name (.stepObjects vRev), count := .upTo (.const 1),
        dest := .hand .controller, reveal := true, shuffle := true
      }))
    { ctx := c1, steps := steps.push (none, .ifCond noHand hellbentSearch normalBranch), idx := idx + consumed }
  if sLow == "reveal a card from your hand" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "search your library for a card with the same name as that card, reveal it, put it into your hand, then shuffle" &&
          s2 == "if you have no cards in hand, instead search your library for a card, put it into your hand, then shuffle" then
        return some (mkInfernalTutor ctx 3)
  if (sLow.startsWith "if you have no cards in hand, search your library for " ||
      sLow.startsWith "if the number of cards in your hand is 0, search your library for ") &&
      sLow.contains "into your hand, then shuffle" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.startsWith "otherwise, reveal " && s1.contains "same name" && s1.contains "search your library" then
        return some (mkInfernalTutor ctx 2)

  -- 14e. `Turnabout`: Choose artifact, creature, or land; tap all untapped or untap all tapped of chosen type target player controls
  if sLow == "choose artifact, creature, or land" || sLow == "choose artifact or creature or land" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.startsWith "tap " && s1.contains " or untap " &&
          (s1.contains "of the chosen type" || s1.contains "of that type") then
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .player .any }
        let (vTy, ctx2) := ctx1.allocVar
        let tapBody : Instruction := Instruction.tap (.inZones .battlefield
          (.all #[.tapped false, .hasCardTypeFromStep vTy, .controlledBy (.ofExpr (.target slotIdx))]))
        let untapBody : Instruction := Instruction.untap (.inZones .battlefield
          (.all #[.tapped true, .hasCardTypeFromStep vTy, .controlledBy (.ofExpr (.target slotIdx))]))
        let body : Instruction := .bind vTy
          (.player (.choose .you (.cardType #[.artifact, .creature, .land])))
          (.chooseModes {
            minModes := .const 1
            maxModes := .const 1
            chooseAtResolution := true
            modes := #[{ body := tapBody }, { body := untapBody }]
          })
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 2 }

  -- 14f. `Woebringer Demon`: `"that player sacrifices a creature of their choice. If the player can't, sacrifice this creature."`
  if sLow == "that player sacrifices a creature of their choice" ||
      sLow == "that player sacrifices a creature that player controls" ||
      (sLow.startsWith "that player chooses one among " && sLow.contains "creature" && sLow.contains "sacrifices") ||
      (sLow.startsWith "sacrifice " && sLow.contains "that player" && sLow.contains "creature") then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (replaceCardNameOutsideQuotes sents[idx + 1] ctx.cardName "this permanent"))
      if s1 == "if the player can't, sacrifice this creature" ||
          s1 == "if the player can't, sacrifice this permanent" ||
          s1 == "if that player can't, sacrifice this creature" ||
          s1 == "if that player can't, sacrifice this permanent" then
        let (vSac, ctx1) := ctx.allocVar
        let pool : ObjectExpr := .inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.triggerPlayer .actor))])
        let sacI : Instruction := .moveZone pool .graveyard .sacrifice
          { choice? := some { chooser := .player (.triggerPlayer .actor), count := .exact (.const 1) } }
        let body : Instruction := .bind vSac sacI (.ifCond (.not (.stepSucceeded vSac)) (Instruction.sacrifice .this) .noop)
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 15. `Misfortune Teller`: independent creature/land checks + `Otherwise` only when NEITHER (ruling 10936)
  if sLow == "if it was a creature card, create a 2/2 black rogue creature token" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "if it was a land card, create a treasure token" &&
          (s2 == "otherwise, you gain 3 life" || s2 == "otherwise, gain 3 life") then
        let obj := ctx.lastSubject?.getD (.target (ctx.lastTargetSlot?.getD 0))
        let cCre : Condition := .exists (.filter obj (.all #[.hasType .creature, .isKind .card]))
        let cLand : Condition := .exists (.filter obj (.all #[.hasType .land, .isKind .card]))
        let rogueTok : TokenSpec := .custom {
          types := #[.creature], subtypes := #[.rogue], colors := ColorSet.singleton .black,
          power? := some (.const 2), toughness? := some (.const 2)
        }
        let body : Instruction := .seq #[
          .ifCond cCre (.create (.tokens .you (.const 1) rogueTok {})) .noop,
          .ifCond cLand (.create (.tokens .you (.const 1) (.predefined .treasure #[]) {})) .noop,
          .ifCond (.not (.any #[cCre, cLand])) (.life (.gain .you (.const 3))) .noop
        ]
        return some { ctx, steps := steps.push (none, body), idx := idx + 3 }

  -- 16. `Silent-Blade Oni`: look at damaged player's hand, may cast a spell from among those cards free now
  if sLow == "look at that player's hand" ||
      sLow == "look at card in that player's hand" ||
      sLow == "look at permanent in that player's hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "you may cast a spell from among those cards without paying its mana cost" ||
          s1 == "you may cast up to 1 of those cards now without paying their mana costs" then
        let (vHand, ctx1) := ctx.allocVar
        let body : Instruction := .bind vHand
          (.player (.reveal .you (.inZones (.handOf (.triggerPlayer .damagedPlayer)) .anyObject) none false true))
          (.stack (.mayCastOrPlay (.stepObjects vHand) {
            duration := .untilEndOfTurn, landsAllowed := false, freeCast := true,
            castNow := true, maxCasts? := some 1
          }))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 17. `Heartless Conscription`: exile all creatures, play each while exiled with any mana type (no duplicate forEach!)
  if sLow == "exile all creatures" || sLow == "exile creature" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "for each card exiled this way, you may play that card for as long as it remains exiled, and mana of any type can be spent to cast that spell" ||
          s1 == "you may play those cards for as long as this permanent remains exiled, and mana of any type can be spent to cast them" then
        let (vEx, ctx1) := ctx.allocVar
        let body : Instruction := .bind vEx
          (.moveZone (.inZones .battlefield (.hasType .creature)) .exile .exile {})
          (.stack (.mayCastOrPlay (.stepObjects vEx) {
            duration := .whileInZone .this .exile, landsAllowed := true, anyManaColor := true
          }))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 18. `Nantuko Cultivator`: discard any number of land cards -> put that many +1/+1 counters and draw that many cards
  if sLow == "you may discard any number of land cards" || sLow == "discard any number of land cards" then
    let mkNantuko (consumed : Nat) : EffectLoopState :=
      let (vDisc, ctx1) := ctx.allocVar
      let body : Instruction := .bind vDisc
        (.moveZone (.inZones (.handOf .you) (.hasType .land)) .graveyard .discard {
          choice? := some { chooser := .player .you, count := .anyNumber, filter? := some (.hasType .land) }
        })
        (.seq #[
          .permanent (.modifyCounters (.put .plusOnePlusOne (.stepMetric .movedCount vDisc)) .this),
          .player (.drawCards .you (.stepMetric .movedCount vDisc))
        ])
      { ctx := ctx1, steps := steps.push (none, body), idx := idx + consumed }
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1.contains "+1/+1 counters on this" && s1.contains "moved this way" &&
          s2 == "draw the number of cards moved this way cards" then
        return some (mkNantuko 3)
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "put that many +1/+1 counters on this creature and draw that many cards" ||
          s1 == "put that many +1/+1 counters on this permanent and draw that many cards" then
        return some (mkNantuko 2)

  -- 19. `Pyretic Charge`: discard hand (bind vDisc), draw 4, creatures you control get +vDisc/+0 until EOT
  if sLow == "discard your hand, then draw four cards" || sLow == "discard your hand" then
    let mkPyretic (consumed : Nat) : EffectLoopState :=
      let (vDisc, ctx1) := ctx.allocVar
      let body : Instruction := .bind vDisc
        (.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard {})
        (.seq #[
          .player (.drawCards .you (.const 4)),
          .installEffect (.applyContinuous .untilEndOfTurn
            (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))
            (.modifyPT (.stepMetric .movedCount vDisc) (.const 0)))
        ])
      { ctx := ctx1, steps := steps.push (none, body), idx := idx + consumed }
    if sLow == "discard your hand, then draw four cards" then
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause sents[idx + 1])
        if s1 == "for each card discarded this way, creatures you control get +1/+0 until end of turn" then
          return some (mkPyretic 2)
    else if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "draw 4 cards" || s1 == "draw four cards") &&
          s2.startsWith "creatures you control get +x/+0 until end of turn, where x is the number of cards moved this way" then
        return some (mkPyretic 3)

  return none

/-- Fallout (`PIP`) multi-sentence and card-specific idioms (with canonical round-trip forms). -/
@[noinline] private def tryParsePipMultiSentenceIdiom?
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let idx := st.idx
  let ctx := st.ctx
  let steps := st.steps
  let sLow := sl.low

  -- 1. `Behemoth of Vault 0`: `"you may pay an amount of {E} equal to target nonland permanent's mana value. When you do, destroy that permanent."`
  if sLow == "you may pay an amount of {e} equal to target nonland permanent's mana value" ||
      sLow == "you may pay an amount of {e} equal to target's mana value" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "when you do, destroy that permanent" || s1 == "when you do, destroy target nonland permanent" ||
          s1 == "when you do, destroy target permanent" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.not (.hasType .land))
          count := .exact 1
        }
        let payCost : CostSpec := CostSpec.ofItem (.payPlayerCounters (.count (.objectStat .manaValue (.target slotIdx))) .energy)
        let refl : Instruction := mkReflexiveWhenYouDo { body := .moveZone (.target slotIdx) .graveyard .destroy {} }
        return some {
          ctx := { ctx1 with lastSubject? := some (.target slotIdx) }
          steps := steps.push (none, .optional .you (some payCost) refl .noop)
          idx := idx + 2
        }

  -- 2. `Cait, Cage Brawler`: `"you and defending player each draw a card, then discard a card. Put two +1/+1 counters on this permanent if you discarded the card with the greatest mana value among those cards or tied for greatest."`
  if sLow == "you and defending player each draw a card, then discard a card" ||
      sLow == "you and the defending player each draw a card, then discard a card" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if (s1.contains "put two +1/+1 counters on this" && s1.contains "greatest mana value") ||
          s1 == "if you do, put 2 +1/+1 counters on this permanent" ||
          s1 == "if you do, put two +1/+1 counters on this permanent" then
        let (v, ctx1) := ctx.allocVar
        let body : Instruction := .bind v (.player (.drawThenDiscardCompareMv .defendingPlayer))
          (.ifCond (.stepSucceeded v) (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 2)) .this)) .noop)
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 3. `Desdemona, Freedom's Edge`: target artifact or MV<=3 creature card in GY gains escape until EOT
  if sLow.startsWith "target creature card in your graveyard that's an artifact or that has mana value 3 or less gains escape until end of turn" ||
      sLow.startsWith "target creature card that's an artifact or that has mana value 3 or less from your graveyard gains escape until end of turn" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.startsWith "the escape cost is equal to its mana cost plus exile two other cards from your graveyard" ||
          s1.startsWith "the escape cost is equal to its mana cost plus exile 2 other cards from your graveyard" then
        let pred : ObjectPred := .all #[.hasType .creature, .isKind .card,
          .any #[.hasType .artifact, .stat .manaValue .le (.const 3) false]]
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .object .yourGraveyard pred, count := .exact 1 }
        let extraCost : CostSpec := CostSpec.ofItem (.exile (.exact 2) .yourGraveyard (.filter (.otherThan .this)))
        let body : Instruction := .installEffect (.applyContinuous .untilEndOfTurn (.target slotIdx) (.grantEscapeEqualManaCost extraCost))
        return some { ctx := { ctx1 with lastSubject? := some (.target slotIdx) }, steps := steps.push (none, body), idx := idx + 2 }

  -- 4. `Expert-Level Safe`: secretly choose 1, 2, or 3 -> match: sac & return exiled; else: exile top face down
  if sLow == "you and target opponent each secretly choose 1, 2, or 3" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause sents[idx + 3])
      if s1 == "then those choices are revealed" &&
          (s2.startsWith "if they match, sacrifice this " || s2.startsWith "if you do, sacrifice this ") &&
          (s3 == "otherwise, exile the top card of your library face down" ||
           s3 == "otherwise, exile the top card of your library face down linked to this permanent") then
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent, count := .exact 1 }
        let (v, ctx2) := ctx1.allocVar
        let onMatch : Instruction := .seq #[
          .moveZone .this .graveyard .sacrifice {},
          .moveZone (.linkedExile .this) (.hand .owner) .put {}
        ]
        let onMiss : Instruction := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile { enterFaceDown := true, linkToSource := true }
        let body : Instruction := .bind v (.player (.secretNumberMatch (.target slotIdx) 1 3)) (.ifCond (.stepSucceeded v) onMatch onMiss)
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 4 }

  -- 5. `Harold and Bob, First Numens`: return as Aura enchanting Forest you control with tap mana + 2 rad counters, loses all other abilities
  if (sLow == "return it to the battlefield" || sLow == "return this permanent to the battlefield" ||
      sLow.startsWith "return this permanent onto the battlefield under your control as an aura enchantment with enchant forest you control" ||
      sLow.startsWith "return this permanent onto the battlefield under your control as aura enchantment with enchant forest you control") then
    let mkHarold (consumed : Nat) : EffectLoopState :=
      let forestSlot : TargetSlot := {
        domain := .object .battlefield (.all #[.hasSubtype (.literal .forest), .controlledBy .you])
        count := .exact 1
      }
      let manaAb : ActivatedAbility := {
        cost := CostSpec.tapOnly
        effect := { body := .seq #[
          .player (.addMana .you { spec := .oneOf .anyColor (.const 3) }),
          .player (.giveCounters .you .rad (.const 2))
        ] }
      }
      let grantStaticAb : StaticAbility :=
        .continuous none ObjectFilter.enchantedPermanent (.grantActivated #[manaAb])
      let (vRet, ctx1) := ctx.allocVar
      let mods : MoveMods := {
        enterTypeMod? := some { mode := .set, types := #[.enchantment], subtypes := #[.aura] }
        enterAsEnchant? := some forestSlot
        enterLoseAllAbilities := true
      }
      let body : Instruction := .bind vRet (.moveZone .this (.battlefield .controller) .put mods)
        (.ifCond (.stepSucceeded vRet)
          (.installEffect (.applyContinuous .indefinite (.stepObjects vRet) (.grantStatic #[grantStaticAb])))
          .noop)
      { ctx := ctx1, steps := steps.push (none, body), idx := idx + consumed }
    if sLow.startsWith "return this permanent onto the battlefield under your control as an aura enchantment with enchant forest you control" ||
        sLow.startsWith "return this permanent onto the battlefield under your control as aura enchantment with enchant forest you control" then
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause sents[idx + 1])
        if s1.startsWith "if you do," && s1.contains "add three mana of any one color" && s1.contains "rad counters" then
          return some (mkHarold 2)
    else if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1.startsWith "it's an aura enchantment with enchant forest you control" &&
          s1.contains "add three mana of any one color" && s1.contains "rad counters" &&
          (s2.contains "loses all other abilities") then
        return some (mkHarold 3)
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.startsWith "it's an aura enchantment with enchant forest you control" &&
          s1.contains "add three mana of any one color" && s1.contains "rad counters" &&
          s1.contains "loses all other abilities" then
        return some (mkHarold 2)

  -- 6. `Ian the Reckless`: `"you may have it deal damage equal to its power to you and any target"`
  if sLow == "you may have it deal damage equal to its power to you and any target" ||
      sLow == "you may have this permanent deal damage equal to its power to you and any target" ||
      sLow == "you may this permanent deals this permanent's power damage to you; this permanent deals this permanent's power damage to any target" then
    let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .anyTarget .any, count := .exact 1 }
    let body : Instruction := .optional .you none (.seq #[
      .damage (.deal .this (.players .you) (.objectStat .power .this)),
      .damage (.deal .this (.targetSlot slotIdx) (.objectStat .power .this))
    ]) .noop
    return some { ctx := { ctx1 with lastSubject? := some (.target slotIdx) }, steps := steps.push (none, body), idx := idx + 1 }
  if sLow == "you may have this permanent deal damage equal to its power to you" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you do, this permanent deals damage equal to its power to any target" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .anyTarget .any, count := .exact 1 }
        let body : Instruction := .optional .you none (.seq #[
          .damage (.deal .this (.players .you) (.objectStat .power .this)),
          .damage (.deal .this (.targetSlot slotIdx) (.objectStat .power .this))
        ]) .noop
        return some { ctx := { ctx1 with lastSubject? := some (.target slotIdx) }, steps := steps.push (none, body), idx := idx + 2 }

  -- 7. `Legate Lanius, Caesar's Ace`: each opponent sacrifices a tenth of their creatures, rounded up
  if sLow == "each opponent sacrifices a tenth of the creatures they control of their choice, rounded up" ||
      (sLow.startsWith "for each an opponent, that player sacrifices " &&
       (sLow.contains "/ 10" || sLow.contains "divided by 10, rounded up") &&
       sLow.contains "that player controls") then
    let (v, ctx1) := ctx.allocLoopVar
    let oppCreatures : ObjectExpr := .inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers v))])
    let cnt : ValueExpr := .binary .divCeil (.aggregate .count .one oppCreatures) (.const 10)
    let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := .exact cnt }
    let body : Instruction := .forEach (.eachPlayer .opponent) v (.moveZone oppCreatures .graveyard .sacrifice { choice? := some ch })
    return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 1 }

  -- 7b. `Luck Bobblehead`: roll X d6 (X = Bobbleheads you control), Treasure per even result, win if 6 rolled 7 times
  if sLow == "roll x six-sided dice, where x is the number of bobbleheads you control" ||
      sLow == "roll the number of bobblehead you control six-sided dice" ||
      sLow == "roll the number of bobbleheads you control six-sided dice" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "create a tapped treasure token for each even result" ||
          s1 == "create a number of tapped treasure tokens equal to the number of even results") &&
          (s2 == "if you rolled 6 exactly seven times, you win the game" ||
           s2 == "if the number of times you rolled 6 is 7, you win the game") then
        let bobSub := (CardSubtype.ofOracle? "Bobblehead").getD .clue
        let cnt : ValueExpr := .aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal bobSub), .controlledBy .you]))
        let (vRoll, ctx1) := ctx.allocVar
        let body : Instruction := .bind vRoll (.player (.rollDie .you 6 cnt))
          (.seq #[
            .create (.tokens .you (.stepMetric .evenCount vRoll) (.predefined .treasure #[]) { tapped := true }),
            .ifCond (.cmp .eq (.stepMetric .rolledSixCount vRoll) (.const 7)) (.player (.setStatus .you .winGame)) .noop
          ])
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 8. `Mr. House, President and CEO`: roll 4+ -> 3/3 Robot; if 6+, Robot + Treasure
  if sLow == "create a 3/3 colorless robot artifact creature token" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you rolled 6 or higher, instead create that token and a treasure token" then
        let robotSub := (CardSubtype.ofOracle? "Robot").getD .construct
        let robotTok : TokenSpec := .custom { power? := some (.const 3), toughness? := some (.const 3), types := #[.artifact, .creature], subtypes := #[robotSub], abilities := #[] }
        let body : Instruction := .ifCond (.cmp .ge .eventAmount (.const 6))
          (.seq #[.create (.tokens .you (.const 1) robotTok {}), .create (.tokens .you (.const 1) (.predefined .treasure #[]) {})])
          (.create (.tokens .you (.const 1) robotTok {}))
        return some { ctx, steps := steps.push (none, body), idx := idx + 2 }
  if sLow.startsWith "if that much is 6 or greater, create a 3/3 colorless robot artifact creature token; create a treasure token" ||
      sLow.startsWith "if that amount is 6 or greater, create a 3/3 colorless robot artifact creature token; create a treasure token" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "otherwise, create a 3/3 colorless robot artifact creature token" then
        let robotSub := (CardSubtype.ofOracle? "Robot").getD .construct
        let robotTok : TokenSpec := .custom { power? := some (.const 3), toughness? := some (.const 3), types := #[.artifact, .creature], subtypes := #[robotSub], abilities := #[] }
        let body : Instruction := .ifCond (.cmp .ge .eventAmount (.const 6))
          (.seq #[.create (.tokens .you (.const 1) robotTok {}), .create (.tokens .you (.const 1) (.predefined .treasure #[]) {})])
          (.create (.tokens .you (.const 1) robotTok {}))
        return some { ctx, steps := steps.push (none, body), idx := idx + 2 }
  if sLow == "if that much is 6 or greater, create a 3/3 colorless robot artifact creature token" ||
      sLow == "if that amount is 6 or greater, create a 3/3 colorless robot artifact creature token" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "create a treasure token" && s2 == "otherwise, create a 3/3 colorless robot artifact creature token" then
        let robotSub := (CardSubtype.ofOracle? "Robot").getD .construct
        let robotTok : TokenSpec := .custom { power? := some (.const 3), toughness? := some (.const 3), types := #[.artifact, .creature], subtypes := #[robotSub], abilities := #[] }
        let body : Instruction := .ifCond (.cmp .ge .eventAmount (.const 6))
          (.seq #[.create (.tokens .you (.const 1) robotTok {}), .create (.tokens .you (.const 1) (.predefined .treasure #[]) {})])
          (.create (.tokens .you (.const 1) robotTok {}))
        return some { ctx, steps := steps.push (none, body), idx := idx + 3 }

  -- 9. `Mysterious Stranger`: exile 1 instant/sorcery from each graveyard with one; if 2+, random copy & cast free
  if sLow == "for each graveyard with an instant or sorcery card in it, exile target instant or sorcery card from that graveyard" ||
      sLow == "for each player, exile target instant or sorcery card from that player's graveyard" ||
      sLow == "exile for each player, target instant or sorcery card in a graveyard" ||
      sLow == "exile for each player, target instant or sorcery card in that player's graveyard" then
    let mkStranger (consumed : Nat) : EffectLoopState :=
      let slot : TargetSlot := {
        domain := .object { zones := #[.graveyard], owner := .matching .thatPlayer }
          (.all #[.any #[.hasType .instant, .hasType .sorcery], .isKind .card])
        count := .exact 1
        forEach? := some .any
        forEachSkipEmpty := true
      }
      let (_, ctx1) := ctx.pushTargetSlot slot
      let (vEx, ctx2) := ctx1.allocVar
      let (vCh, ctx3) := ctx2.allocVar
      let castBody : Instruction := .bind vCh
        (.player (.chooseObjects .you (.stepObjects vEx) (.exact (.const 1)) false true))
        (.stack (.mayCastOrPlay (.stepObjects vCh) {
          duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, copyAndCast := true, castNow := true
        }))
      let body : Instruction := .bind vEx (.moveZone .allTargets .exile .exile {})
        (.ifCond (.cmp .ge (.stepMetric .movedCount vEx) (.const 2)) castBody .noop)
      { ctx := ctx3, steps := steps.push (none, body), idx := idx + consumed }
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "if two or more cards are exiled this way, choose one of them at random and copy it" &&
          s2 == "you may cast the copy without paying its mana cost") ||
          (s1.startsWith "if the number of cards moved this way is 2 or greater, choose a card exiled this way" &&
           s2.startsWith "you may cast the objects from step ") then
        return some (mkStranger 3)
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.startsWith "if the number of cards moved this way is 2 or greater," && s1.contains "copy" then
        return some (mkStranger 2)

  -- 10. `Nuka-Nuke Launcher`: until end of defending player's next turn, whenever they cast a spell they get 2 rad counters
  if sLow == "until the end of defending player's next turn, that player gets two rad counters whenever they cast a spell" ||
      sLow == "whenever the defending player casts a spell until the end of the defending player's next turn, the defending player gets 2 rad counters" ||
      sLow == "whenever defending player casts a spell until the end of defending player's next turn, defending player gets 2 rad counters" ||
      sLow == "whenever defending player casts a spell until the end of defending player's next turn, that player gets 2 rad counters" then
    let dp : PlayerExpr := .triggerPlayer .defendingPlayer
    let dt : DelayedTriggerSpec := {
      pattern := .castSpell (.ofExpr dp) .anyObject
      duration := .untilEndOfNextTurnOf dp
      oneShot := false
      effect := { body := .player (.giveCounters dp .rad (.const 2)) }
    }
    return some { ctx, steps := steps.push (none, .installEffect (.createDelayedTrigger dt)), idx := idx + 1 }

  -- 11. `Overencumbered`: enchanted opponent creates a Clue, a Food, and a Junk token; combat tax
  if sLow == "enchanted opponent creates a clue token, a food token, and a junk token" ||
      sLow == "enchanted player creates a clue token, a food token, and a junk token" then
    let body : Instruction := .seq #[
      .create (.tokens .enchantedPlayer (.const 1) (.predefined .clue #[]) {}),
      .create (.tokens .enchantedPlayer (.const 1) (.predefined .food #[]) {}),
      .create (.tokens .enchantedPlayer (.const 1) (.predefined .junk #[]) {})
    ]
    return some { ctx, steps := steps.push (none, body), idx := idx + 1 }
  if sLow == "that player may pay {1} for each artifact they control" ||
      sLow == "enchanted player may pay {the number of artifacts enchanted player controls}" ||
      sLow == "enchanted player may pay {1} for each the number of artifacts enchanted player controls" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if they don't, creatures can't attack this combat" ||
          s1 == "if enchanted player doesn't, creatures can't attack until end of combat" ||
          s1 == "otherwise, creatures can't attack until end of combat" ||
          s1 == "otherwise, creatures can't attack this combat" then
        let artCnt : ValueExpr := .aggregate .count .one (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy (.ofExpr .enchantedPlayer)]))
        let taxCost : CostSpec := CostSpec.ofItem (.payGenericValue artCnt)
        let cantAtk : Instruction := .installEffect (.applyRule .untilEndOfCombat (.combat (.cantAttack (.matching { zones := .battlefield, pred := .hasType .creature }))))
        let body : Instruction := .optional .enchantedPlayer (some taxCost) .noop cantAtk
        return some { ctx, steps := steps.push (none, body), idx := idx + 2 }

  -- 12. `The Motherlode, Excavator`: choose target opponent -> get {E} equal to nonbasic lands that player controls
  if sLow == "choose target opponent" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "you get an amount of {e} equal to the number of nonbasic lands that player controls" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent, count := .exact 1 }
        let cnt : ValueExpr := .aggregate .count .one (.inZones .battlefield (.all #[.not (.hasSupertype .basic), .hasType .land, .controlledBy (.ofExpr (.target slotIdx))]))
        let body : Instruction := .player (.giveCounters .you .energy cnt)
        return some { ctx := { ctx1 with lastPlayer? := some (.target slotIdx) }, steps := steps.push (none, body), idx := idx + 2 }
  if sLow == "you get the number of nonbasic lands target opponent controls energy counters" ||
      sLow == "you get the number of nonbasic land target opponent controls energy counters" then
    let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent, count := .exact 1 }
    let cnt : ValueExpr := .aggregate .count .one (.inZones .battlefield (.all #[.not (.hasSupertype .basic), .hasType .land, .controlledBy (.ofExpr (.target slotIdx))]))
    let body : Instruction := .player (.giveCounters .you .energy cnt)
    return some { ctx := { ctx1 with lastPlayer? := some (.target slotIdx) }, steps := steps.push (none, body), idx := idx + 1 }

  -- 13. `The Nipton Lottery`: choose a creature at random -> gain control + untap + haste until EOT -> destroy all other creatures
  if sLow == "choose a creature at random" || sLow == "choose a creature at random from creature" then
    if h4 : idx + 4 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      let s4 := lower (cleanClause sents[idx + 4])
      if s1.contains "gain control of" && s1.contains "until end of turn" &&
          s2.startsWith "untap " &&
          s3.contains "gains haste until end of turn" &&
          (s4 == "then destroy all other creatures" || s4 == "destroy all other creatures" || s4 == "destroy other creature" || s4 == "destroy another creature") then
        let (v, ctx1) := ctx.allocVar
        let body : Instruction := .bind v
          (.player (.chooseObjects .you (.inZones .battlefield (.hasType .creature)) (.exact (.const 1)) false true))
          (.seq #[
            .installEffect (.applyContinuous .untilEndOfTurn (.stepObjects v) (.gainControl .you)),
            .permanent (.setTapped (.stepObjects v) false),
            .installEffect (.applyContinuous .untilEndOfTurn (.stepObjects v) (.grantKeywords #[.simple .haste])),
            .moveZone (.inZones .battlefield (.all #[.hasType .creature, .otherThan (.stepVar v)])) .graveyard .destroy {}
          ])
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 5 }

  -- 14. `Three Dog, Galaxy News DJ`: pay {2} and sac an Aura attached to this -> for each other attacking creature you control, create token copy of that Aura attached to it
  if sLow == "you may pay {2} and sacrifice an aura attached to this permanent" ||
      sLow == "you may pay {2} and sacrifice an aura attached to this creature" ||
      sLow == "you may pay {2}, sacrifice an aura attached to this permanent" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if (s1.startsWith "when you sacrifice an aura this way, " || s1.startsWith "when you do, ") &&
          s1.contains "other attacking creature" && s1.contains "create a token that's a copy of" && s1.contains "attached to" then
        let sacCost : CostSpec := {
          items := #[.mana (ManaCost.ofGeneric 2),
                     .sacrifice (.exact 1) (.filter (.all #[.hasSubtype (.literal .aura), .attachedTo .this]))]
          bindVar? := some ⟨0⟩
        }
        let (vAtk, ctx1) := ctx.allocLoopVar
        let otherAtk : ObjectExpr := .inZones .battlefield (.all #[.otherThan .this, .combatRole .attacking, .hasType .creature, .controlledBy .you])
        let copyLoop : Instruction := .forEach (.eachObject otherAtk) vAtk
          (.create (.tokens .you (.const 1) (.copyOf .triggerSubject #[]) { attachTo? := some (.stepObjects vAtk) }))
        let body : Instruction := .optional .you (some sacCost) (mkReflexiveWhenYouDo { body := copyLoop }) .noop
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 15. `Vault 101: Birthday Party` Ch II, III: may put Aura or Equipment from hand or GY onto BF; if Equipment, may attach to a creature you control
  if sLow == "you may put an aura or equipment card from your hand or graveyard onto the battlefield" ||
      sLow == "you may put an aura or equipment card from your hand or graveyard onto the battlefield under your control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if (s1 == "if an equipment is put onto the battlefield this way, you may attach it to a creature you control" ||
          (s1.startsWith "if there is those cards matching equipment" && s1.contains "attach")) then
        let (vPut, ctx1) := ctx.allocVar
        let pool : ObjectExpr := .inZones { zones := #[.hand, .graveyard], owner := .matching .you }
          (.all #[.any #[.hasSubtype (.literal .aura), .hasSubtype (.literal .equipment)], .isKind .card])
        let putI : Instruction := .optional .you none
          (.moveZone pool (.battlefield .controller) .put { choice? := some { chooser := .controller, count := .exact (.const 1) } })
          .noop
        let attI : Instruction := .ifCond (.exists (.filter (.stepObjects vPut) (.hasSubtype (.literal .equipment))))
          (.optional .you none (.permanent (.attach (.stepObjects vPut) (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])) true)) .noop)
          .noop
        return some { ctx := ctx1, steps := steps.push (none, .bind vPut putI attI), idx := idx + 2 }

  -- 16. `Vault 112: Sadistic Simulation` Ch III: pay any amount of {E}, shuffle, exile that many from top, may play 1 free
  if sLow == "pay any amount of {e}" || sLow == "you may pay any amount of {e}" then
    let mkVault112 (consumed : Nat) : EffectLoopState :=
      let (vEx, ctx1) := ctx.allocVar
      let payCost : CostSpec := CostSpec.ofItem (.payPlayerCounters .anyNumber .energy)
      let onPaid : Instruction := .seq #[
        .player (.shuffle .you),
        .bind vEx (.moveZone (.topOfLibrary .you .eventAmount) .exile .exile {})
          (.stack (.mayCastOrPlay (.stepObjects vEx) {
            duration := .untilEndOfTurn, landsAllowed := true, freeCast := true, castNow := true, maxCasts? := some 1
          }))
      ]
      { ctx := ctx1, steps := steps.push (none, .optional .you (some payCost) onPaid .noop), idx := idx + consumed }
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "if you paid one or more {e} this way, shuffle your library, then exile that many cards from the top" &&
          s2 == "you may play one of those cards without paying its mana cost" then
        return some (mkVault112 3)
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.startsWith "if you do, shuffle your library" && s1.contains "exile the top" && s1.contains "without paying" then
        return some (mkVault112 2)

  -- 17. `Vault 11: Voter's Dilemma` Ch II, III: secret vote up to 1 creature; if none, each draws; else destroy most-voted
  if sLow == "each player secretly votes for up to one creature, then those votes are revealed" then
    let mkVault11 (consumed : Nat) : EffectLoopState :=
      let (v, ctx1) := ctx.allocVar
      let body : Instruction := .bind v (.player (.willOfTheCouncilExile (.hasType .creature) true true true))
        (.ifCond (.not (.stepSucceeded v)) (.player (.drawCards .eachPlayer (.const 1))) .noop)
      { ctx := ctx1, steps := steps.push (none, body), idx := idx + consumed }
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "if no creature got votes, each player draws a card" &&
          s2 == "otherwise, destroy each creature with the most votes or tied for most votes" then
        return some (mkVault11 3)
      if s1 == "destroy each creature with the most votes or tied for most votes" &&
          (s2 == "if not (you do), each player draws a card" || s2 == "if you don't, each player draws a card") then
        return some (mkVault11 3)

  -- 18. `Vault 13: Dweller's Journey` Ch III: return two cards exiled with this Saga under owners' control and rest on bottom
  if sLow == "return two cards exiled with this saga to the battlefield under their owners' control and put the rest on the bottom of their owners' libraries" ||
      sLow == "return two cards exiled with this permanent to the battlefield under their owners' control and put the rest on the bottom of their owners' libraries" then
    let body : Instruction := .seq #[
      .moveZone (.linkedExile .this) (.battlefield .owner) .put { choice? := some { chooser := .controller, count := .exact (.const 2) } },
      .moveZone (.linkedExile .this) (.library .owner .bottom) .put {}
    ]
    return some { ctx, steps := steps.push (none, body), idx := idx + 1 }
  if sLow == "put two cards from cards exiled with this permanent onto the battlefield under its owner's control" ||
      sLow == "put 2 from cards exiled with this permanent onto the battlefield under its owner's control" ||
      sLow == "put two from a card exiled with this permanent onto the battlefield under its owner's control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "put cards exiled with this permanent on the bottom of its owner's library" ||
          s1 == "put a card exiled with this permanent on the bottom of its owner's library" then
        let body : Instruction := .seq #[
          .moveZone (.linkedExile .this) (.battlefield .owner) .put { choice? := some { chooser := .controller, count := .exact (.const 2) } },
          .moveZone (.linkedExile .this) (.library .owner .bottom) .put {}
        ]
        return some { ctx, steps := steps.push (none, body), idx := idx + 2 }

  -- 19. `Vault 21: House Gambit` Ch III: reveal up to 5 nonland cards from hand -> Treasure for each matching MV
  if sLow == "reveal up to five nonland cards from your hand" ||
      sLow == "reveal up to 5 nonland cards from your hand" ||
      sLow == "reveal up to five of nonland card in your hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "for each of those cards that has the same mana value as another card revealed this way, create a treasure token" ||
          (s1.startsWith "create a number of treasure tokens equal to the number of cards revealed this way that share a mana value") then
        let (v, ctx1) := ctx.allocVar
        let revI : Instruction := .player (.reveal .you (.inZones (.handOf .you) (.not (.hasType .land))) (some (.upTo (.const 5))))
        let body : Instruction := .bind v revI (.create (.tokens .you (.stepMetric .matchingManaValueCount v) (.predefined .treasure #[]) {}))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 20. `Yes Man, Personal Securitron`: Target opponent gains control of this -> when they do, draw 2 + quest counter
  if sLow == "target opponent gains control of this permanent" ||
      sLow == "target opponent gains control of this creature" ||
      sLow == "target opponent gains control of this artifact" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if (s1 == "when they do, you draw two cards and put a quest counter on this permanent" ||
          s1 == "when they do, draw two cards and put a quest counter on this permanent" ||
          s1 == "if you do, when you do, draw 2 cards; put a quest counter on this permanent") then
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent, count := .exact 1 }
        let (v, ctx2) := ctx1.allocVar
        let reflEff : Effect := { body := .seq #[
          .player (.drawCards .you (.const 2)),
          .permanent (.modifyCounters (.put .quest (.const 1)) .this)
        ] }
        let body : Instruction := .bind v
          (.installEffect (.applyContinuous .indefinite .this (.gainControl (.target slotIdx))))
          (.ifCond (.stepSucceeded v) (mkReflexiveWhenYouDo reflEff) .noop)
        return some { ctx := { ctx2 with lastPlayer? := some (.target slotIdx) }, steps := steps.push (none, body), idx := idx + 2 }

  -- 21. `Mutational Advantage`: lock permanents with counters at resolution for both hexproof/indestructible AND prevent all damage
  if sLow == "permanents you control with counters on them gain hexproof and indestructible until end of turn" ||
      sLow == "permanents you control with a counter on them gain hexproof and indestructible until end of turn" ||
      sLow == "permanents you control with a counter on it gain hexproof and indestructible until end of turn" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "prevent all damage that would be dealt to those permanents this turn" ||
          s1 == "prevent all damage that would be dealt to permanent that is one of those objects until end of turn" ||
          s1 == "prevent all damage that would be dealt to permanents that are one of those objects until end of turn" ||
          s1 == "prevent all damage that would be dealt to permanents that are one of those objects this turn" then
        let (v, ctx1) := ctx.allocVar
        let filterExpr : ObjectExpr := .inZones .battlefield (.all #[.controlledBy .you, .counterCount none .ge (.const 1)])
        let grantI : Instruction := .installEffect (.applyContinuous .untilEndOfTurn filterExpr (.grantKeywords #[.hexproof none, .simple .indestructible]))
        let prevI : Instruction := .installEffect (.applyReplacement .untilEndOfTurn
          (.preventDamage (.matching { zones := .battlefield, pred := .sameAs (.stepVar v) }) none none false none none false true))
        return some { ctx := ctx1, steps := steps.push (none, .bind v grantI prevI), idx := idx + 2 }

  return none

/-- Multi-sentence idioms for *Murders at Karlov Manor* (`MKM`) and their canonical round-trip forms. -/
@[noinline] private def tryParseMkmMultiSentenceIdiom? (sents : Array String) (sl : LowerSlice)
    (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let idx := st.idx
  let ctx := st.ctx
  let steps := st.steps
  let sLow := sl.low

  -- 1. `Deadly Cover-Up`: conditional opponent-graveyard exile + Surgical Extraction + draw for each card exiled from hand
  if sLow == "if evidence was collected, exile a card from an opponent's graveyard" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "then search its owner's graveyard, hand, and library for any number of cards with that name and exile them" &&
          s2 == "that player shuffles, then draws a card for each card exiled from their hand this way" then
        let (vEx, ctx1) := ctx.allocVar
        let (vSrch, ctx2) := ctx1.allocVar
        let exOne : Instruction := .moveZone (.inZones .opponentGraveyard .anyObject) .exile .exile
          { choice? := some { chooser := .controller, count := .exact (.const 1) } }
        let ownerExpr : PlayerExpr := .ownerOf (.stepObjects vEx)
        let srchI : Instruction := .player (.searchLibrary {
          searcher := .you
          zones := { zones := #[.graveyard, .hand, .library], owner := .ofPlayer ownerExpr }
          filter := .shares .name (.stepObjects vEx)
          count := .anyNumber
          reveal := false
          dest := .exile
          mods := {}
          shuffle := true
          mandatoryLibrary := true
        })
        let drawI : Instruction := .player (.drawCards ownerExpr (.stepMetric .movedFromHandCount vSrch))
        let body : Instruction := .ifCond (.castPred (.additionalCostPaid .this))
          (.bind vEx exOne (.bind vSrch srchI drawI)) .noop
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 3 }
  if sLow == "if this spell's additional cost was paid, exile one from card in an opponent's graveyard; search those cards's owner's graveyard and/or hand and/or library for any number of cards with the same name as those objects, exile those cards, then shuffle; those cards's owner draws the number of cards exiled from their hand this way cards" then
    let (vEx, ctx1) := ctx.allocVar
    let (vSrch, ctx2) := ctx1.allocVar
    let exOne : Instruction := .moveZone (.inZones .opponentGraveyard .anyObject) .exile .exile
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
    let ownerExpr : PlayerExpr := .ownerOf (.stepObjects vEx)
    let srchI : Instruction := .player (.searchLibrary {
      searcher := .you
      zones := { zones := #[.graveyard, .hand, .library], owner := .ofPlayer ownerExpr }
      filter := .shares .name (.stepObjects vEx)
      count := .anyNumber
      reveal := false
      dest := .exile
      mods := {}
      shuffle := true
      mandatoryLibrary := true
    })
    let drawI : Instruction := .player (.drawCards ownerExpr (.stepMetric .movedFromHandCount vSrch))
    let body : Instruction := .ifCond (.castPred (.additionalCostPaid .this))
      (.bind vEx exOne (.bind vSrch srchI drawI)) .noop
    return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 1 }

  -- 2. `Flotsam // Jetsam`: each opponent mills 3 + cast 1 free spell from each opponent's graveyard with exile-instead-of-graveyard replacement
  if sLow == "each opponent mills three cards, then you may cast a spell from each opponent's graveyard without paying its mana cost" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if a spell cast this way would be put into a graveyard, exile it instead" then
        let (vOpp, ctx1) := ctx.allocLoopVar
        let millI : Instruction := .moveZone (.topOfLibrary .opponents (.const 3)) .graveyard .mill {}
        let castI : Instruction := .forEach (.eachPlayer .opponent) vOpp
          (.stack (.mayCastOrPlay (.inZones (.graveyardOf (.stepPlayers vOpp)) .anyObject) {
            landsAllowed := false
            freeCast := true
            castNow := true
            maxCasts? := some 1
            exileOnResolveInstead := true
          }))
        return some { ctx := ctx1, steps := steps.push (none, .seq #[millI, castI]), idx := idx + 2 }
  if sLow == "for each an opponent, you may cast up to 1 of card in that player's graveyard now without paying their mana costs" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if a spell cast this way would be put into a graveyard, exile it instead" then
        let (vOpp, ctx1) := ctx.allocLoopVar
        let castI : Instruction := .forEach (.eachPlayer .opponent) vOpp
          (.stack (.mayCastOrPlay (.inZones (.graveyardOf (.stepPlayers vOpp)) .anyObject) {
            landsAllowed := false
            freeCast := true
            castNow := true
            maxCasts? := some 1
            exileOnResolveInstead := true
          }))
        return some { ctx := ctx1, steps := steps.push (none, castI), idx := idx + 2 }

  -- 3. `Kaya, Spirits' Justice`: optional choose a creature card from among exiled cards + target token becomes a copy with flying
  if sLow == "you may choose a creature card from among them" ||
      sLow == "you may choose exactly 1 from among that permanent matching creature" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "until end of turn, target token you control becomes a copy of it, except it has flying" ||
          s1 == "target token you control becomes a copy of those cards, except it has flying until end of turn" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.isToken true, .controlledBy .you])
        }
        let (vCh, ctx2) := ctx1.allocVar
        let chI : Instruction := .optional .you none
          (.player (.chooseObjects .you (.filter .triggerSubject (.hasType .creature)) (.exact (.const 1)))) .noop
        let copyI : Instruction := .installEffect (.applyContinuous .untilEndOfTurn (.target slotIdx)
          (.becomeCopyOf (.stepObjects vCh) #[.addKeywords #[.simple .flying]]))
        return some { ctx := ctx2, steps := steps.push (none, .bind vCh chI copyI), idx := idx + 2 }

  -- 4. `Anzrag's Rampage`: optional put a creature card exiled this way onto the battlefield with haste + delayed return to hand
  if sLow == "you may put one from those cards matching creature onto the battlefield under your control with haste" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "return that creature into your hand at the beginning of the next end step" ||
          s1 == "return that creature to your hand at the beginning of the next end step" then
        if let some vEx := ctx.lastActionVar? then
          let putI : Instruction := .optional .you none
            (.moveZone (.filter (.stepObjects vEx) (.hasType .creature)) (.battlefield .controller) .put {
              choice? := some { chooser := .controller, count := .exact (.const 1) }
              enterKeywords := #[.simple .haste]
              delayedReturn? := some (.toZoneAtStep .end (.hand .controller))
            }) .noop
          return some { ctx, steps := steps.push (none, putI), idx := idx + 2 }
  if sLow == "you may put a creature card exiled this way onto the battlefield" ||
      sLow == "you may put one from those cards matching creature onto the battlefield under your control" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "it gains haste" || s1.endsWith " gains haste for the rest of the game") &&
          (s2 == "return it to your hand at the beginning of the next end step" ||
           s2.startsWith "at the beginning of the next end step, return ") then
        if let some vEx := ctx.lastActionVar? then
          let putI : Instruction := .optional .you none
            (.moveZone (.filter (.stepObjects vEx) (.hasType .creature)) (.battlefield .controller) .put {
              choice? := some { chooser := .controller, count := .exact (.const 1) }
              enterKeywords := #[.simple .haste]
              delayedReturn? := some (.toZoneAtStep .end (.hand .controller))
            }) .noop
          return some { ctx, steps := steps.push (none, putI), idx := idx + 3 }

  -- 5. `Intrude on the Mind`: split 5 into 2 piles (you split, opp chooses) + create 0/0 Thopter + counters equal to cards put into graveyard
  if sLow == "reveal the top five cards of your library and separate them into two piles" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause sents[idx + 3])
      if s1 == "an opponent chooses one of those piles" || s1 == "an opponent chooses one of the piles" then
        if s2 == "put that pile into your hand and the other into your graveyard" &&
            s3 == "create a 0/0 colorless thopter artifact creature token with flying, then put a +1/+1 counter on it for each card put into your graveyard this way" then
          let (vInsp, ctx1) := ctx.allocVar
          let (vTok, ctx2) := ctx1.allocVar
          let inspI : Instruction := .player (.inspectLibrary {
            source := .topCards .you (.const 5) true
            action := .splitIntoPiles .you .opponents 2 (.hand .controller) .graveyard false
            rest := .leaveInPlace
          })
          let thopSpec : TokenSpec := .custom {
            types := #[.artifact, .creature]
            subtypes := #[.thopter]
            colors := ColorSet.empty
            power? := some (.const 0)
            toughness? := some (.const 0)
            keywords := #[.simple .flying]
          }
          let tokI : Instruction := .create (.tokens .you (.const 1) thopSpec {})
          let ctrI : Instruction := .permanent (.modifyCounters (.put .plusOnePlusOne (.stepMetric .movedToGraveyardCount vInsp)) (.stepObjects vTok))
          let body : Instruction := .bind vInsp inspI (.bind vTok tokI ctrI)
          return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 4 }

  -- 6. `Etrata, Deadly Fugitive`: turn this creature face up; if you can't, exile this permanent and cast it free now
  if sLow == "turn this creature face up" || sLow == "turn this permanent face up" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you can't, exile it, then you may cast the exiled card without paying its mana cost" ||
          s1 == "if not (you do), exile this permanent" then
        let hasTrailingCast :=
          if s1 == "if not (you do), exile this permanent" then
            if h2 : idx + 2 < sents.size then
              let s2 := lower (cleanClause sents[idx + 2])
              s2 == "you may cast it now without paying its mana cost" ||
                s2 == "you may cast that card now without paying its mana cost" ||
                s2 == "you may cast those cards now without paying their mana costs"
            else false
          else false
        if s1 == "if you can't, exile it, then you may cast the exiled card without paying its mana cost" || hasTrailingCast then
          let (vTurn, ctx1) := ctx.allocVar
          let turnI : Instruction := .permanent (.turnFaceUp .this none)
          let exCastI : Instruction := .moveZone .this .exile .exile {
            grantPlayPerm? := some { landsAllowed := false, freeCast := true, castNow := true }
          }
          let body : Instruction := .bind vTurn turnI (.ifCond (.not (.stepSucceeded vTurn)) exCastI .noop)
          return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + (if hasTrailingCast then 3 else 2) }

  return none

/-- Multi-sentence idioms for MKC (Murders at Karlov Manor Commander): Agitator Ant,
Orzhov Advokist, Feather, Foreboding Steamboat, Gideon's Sacrifice, Havoc Eater,
Hot Pursuit, Immortal Obligation, Innocuous Researcher, Mission Briefing, Mob Verdict,
Necromancy, Prisoner's Dilemma, Spectacular Showdown, Stalking Leonin, Twilight Prophet,
and Unexplained Absence. -/
@[noinline] private def tryParseMkcMultiSentenceIdiom? (sents : Array String) (sl : LowerSlice)
    (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let idx := st.idx
  let ctx := st.ctx
  let steps := st.steps
  let sLow := sl.low

  -- 1. `Agitator Ant` & `Orzhov Advokist`: each player may put N <k> counters on a creature they control
  if let some afterPut := sl.dropPrefixLow? "each player may put " then
    if let some ctrStr := dropSuffixCI? afterPut " on a creature they control" then
      if let some (k, .const n) := parseCounterSpec? ctrStr then
        if n > 0 then
          if h1 : idx + 1 < sents.size then
            let s1 := lower (cleanClause sents[idx + 1])
            if s1 == "goad each creature that had counters put on it this way" then
              return some { ctx, steps := steps.push (none, .player (.eachPlayerMayPutCounters k (.const n) true false)), idx := idx + 2 }
            if s1 == "if a player does, creatures that player controls can't attack you or planeswalkers you control until your next turn" then
              return some { ctx, steps := steps.push (none, .player (.eachPlayerMayPutCounters k (.const n) false true)), idx := idx + 2 }

  -- 2. `Feather, Radiant Arbiter`: choose any number of other creatures that spell could target and pay {N} for each; copy that spell targeting each
  if let some afterMay := sl.dropPrefixLow? "you may choose any number of " then
    if let some (predStr, costTail) := splitFirstUnquotedCI? afterMay " that spell could target and " then
      if let some costStr := dropSuffixCI? costTail " for each of those creatures" then
        if h2 : idx + 2 < sents.size then
          let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
          let s2 := lower (cleanClause sents[idx + 2])
          if s1 == "if you do, for each of those creatures, copy that spell" &&
              s2 == "the copy targets that creature" then
            if let (some np, some cost) := (parseNounPhrase predStr, parseCostSpec costStr) then
              return some {
                ctx
                steps := steps.push (none, .stack (.copyForEachChosenTarget .triggerSubject np.filter.pred cost))
                idx := idx + 3
              }

  -- 3. `Foreboding Steamboat`: each player chooses N <pred> they control; exile them until this permanent leaves the battlefield
  if let some restCh := sl.dropPrefixLow? "each player chooses " then
    if let some pickRaw := dropSuffixCI? restCh " they control" then
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause sents[idx + 1])
        if s1 == "exile them until this vehicle leaves the battlefield" ||
            s1 == "exile them until this permanent leaves the battlefield" ||
            s1 == "exile them until this creature leaves the battlefield" then
          let ws := splitWordsRaw pickRaw
          if hws : ws.size >= 2 then
            if let some n := parseNatWord? ws[0] then
              let predRaw := String.intercalate " " (ws.extract 1 ws.size).toList |>.replace ", " " "
              if let some np := parseNounPhrase predRaw then
                return some {
                  ctx
                  steps := steps.push (none, .player (.eachPlayerChoosesThenExile np.filter.pred n false false true true true))
                  idx := idx + 2
                }

  -- 4. `Gideon's Sacrifice`: choose a creature or planeswalker you control; redirect all damage this turn to it
  if sLow == "choose a creature or planeswalker you control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "all damage that would be dealt this turn to you and permanents you control is dealt to the chosen permanent instead" ||
          s1 == "all damage that would be dealt this turn to you and permanents you control is dealt to the chosen permanent instead (if it's still on the battlefield)" ||
          s1 == "until end of turn, all damage that would be dealt to you and permanents you control is dealt to those objects instead" ||
          s1 == "until end of turn, if damage would be dealt to you or permanent you control, it's dealt to those cards instead" then
        let (vCh, ctx1) := ctx.allocVar
        let pool : ObjectExpr := .inZones .battlefield (.all #[.any #[.hasType .creature, .hasType .planeswalker], .controlledBy .you])
        let chI : Instruction := .player (.chooseObjects .you pool (.exact (.const 1)))
        let redirI : Instruction := .installEffect (.applyReplacement .untilEndOfTurn
          (.redirectDamage (.playerOrObject .you { zones := .battlefield, pred := .controlledBy .you }) (.stepObjects vCh)))
        return some {
          ctx := { ctx1 with lastSubject? := some (.stepObjects vCh) }
          steps := steps.push (some vCh, chI) |>.push (none, redirI)
          idx := idx + 2
        }

  -- 5. `Havoc Eater`: for each opponent, goad up to one target creature that opponent controls; put X +1/+1 counters on this creature
  if sLow == "for each opponent, goad up to one target creature that opponent controls" ||
      sLow == "for each opponent, goad up to one target creature that player controls" ||
      sLow == "goad up to one target creature that player controls for each opponent" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.contains "+1/+1 counters on this " &&
          (s1.contains "total power of creatures goaded this way" || s1.contains "total power of those objects") then
        let (_, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .thatPlayer])
          count := .upTo 1
          forEach? := some .opponent
        }
        let (vGoad, ctx2) := ctx1.allocVar
        let goadI : Instruction := .permanent (.setDesignation .allTargets .goaded true)
        let ctrI : Instruction := .permanent (.modifyCounters (.put .plusOnePlusOne (.aggregate .sum (.stat .power) (.stepObjects vGoad))) .this)
        return some {
          ctx := { ctx2 with lastSubject? := some .allTargets }
          steps := steps.push (some vGoad, goadI) |>.push (none, ctrI)
          idx := idx + 2
        }

  -- 6. `Hot Pursuit` line 1: suspect target creature an opponent controls; as long as this remains on BF, it is goaded
  if sLow == "suspect target creature an opponent controls" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "as long as this enchantment remains on the battlefield, that creature is also goaded" ||
          s1 == "as long as this permanent remains on the battlefield, that creature is also goaded" ||
          s1 == "it is goaded for as long as this permanent remains on the battlefield" ||
          s1 == "target is goaded for as long as this permanent remains on the battlefield" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .opponent])
        }
        let suspI : Instruction := .permanent (.setDesignation (.target slotIdx) .suspected true)
        let goadI : Instruction := .installEffect (.applyContinuous (.whileInZone .this .battlefield) (.target slotIdx) (.applyRule (.combat (.goaded .self))))
        return some {
          ctx := { ctx1 with lastSubject? := some (.target slotIdx) }
          steps := steps.push (none, suspI) |>.push (none, goadI)
          idx := idx + 2
        }

  -- 7. `Immortal Obligation`: return target creature card from opponent's GY with duty counter + continuous goad/cant-attack/cant-block
  if sLow == "return target creature card from an opponent's graveyard to the battlefield under their control with a duty counter on it" ||
      sLow == "return target creature card in an opponent's graveyard onto the battlefield under its owner's control with a duty counter on it" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.contains "duty counter on it" && s1.contains "goaded" && s1.contains "can't attack you" && s1.contains "can't block creatures you control" then
        let (slotIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .opponentGraveyard (.all #[.hasType .creature, .isKind .card])
        }
        let (vRet, ctx2) := ctx1.allocVar
        let retI : Instruction := .moveZone (.target slotIdx) (.battlefield .owner) .put
          { enterCounters := #[(.duty, .const 1)] }
        let contI : Instruction := .installEffect (.applyContinuous (.whileHasCounter (.stepObjects vRet) .duty) (.stepObjects vRet)
          (.all #[
            .applyRule (.combat (.goaded .self)),
            .applyRule (.combat (.cantAttackPlayer (.sameAs .this) .you (some (.controlledBy .you)) true)),
            .applyRule (.combat (.cantBlockMatching (.sameAs .this) (.all #[.hasType .creature, .controlledBy .you])))
          ]))
        return some {
          ctx := { ctx2 with lastSubject? := some (.stepObjects vRet) }
          steps := steps.push (some vRet, retI) |>.push (none, contI)
          idx := idx + 2
        }

  -- 8. `Innocuous Researcher`: Parley — investigate for each nonland card revealed, then each player draws a card
  if sLow == "each player reveals the top card of their library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "for each nonland card revealed this way, you investigate" &&
          (s2 == "then each player draws a card" || s2 == "each player draws a card") then
        return some {
          ctx
          steps := steps.push (none, .player (.parley .green 0 true true))
          idx := idx + 3
        }

  -- 9. `Mission Briefing`: surveil 2, choose instant/sorcery card in your GY, cast this turn, exile if it would go to GY
  if sLow == "surveil 2, then choose an instant or sorcery card in your graveyard" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "you may cast it this turn" &&
          (s2 == "if that spell would be put into your graveyard, exile it instead" ||
           s2 == "if that spell would be put into a graveyard, exile it instead") then
        let (vCh, ctx1) := ctx.allocVar
        let survI : Instruction := .player (.surveil .you (.const 2))
        let pool : ObjectExpr := .inZones .yourGraveyard (.all #[.any #[.hasType .instant, .hasType .sorcery], .isKind .card])
        let chI : Instruction := .player (.chooseObjects .you pool (.exact (.const 1)))
        let castI : Instruction := .stack (.mayCastOrPlay (.stepObjects vCh) {
          duration := .untilEndOfTurn, landsAllowed := false, exileOnResolveInstead := true
        })
        return some {
          ctx := { ctx1 with lastSubject? := some (.stepObjects vCh) }
          steps := steps.push (none, survI) |>.push (some vCh, chI) |>.push (none, castI)
          idx := idx + 3
        }
  if sLow == "choose an instant or sorcery card in your graveyard" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "you may cast those cards until end of turn" || s1 == "you may cast those objects until end of turn") &&
          (s2 == "if a spell cast this way would be put into a graveyard, exile it instead" ||
           s2 == "if that spell would be put into your graveyard, exile it instead" ||
           s2 == "if that spell would be put into a graveyard, exile it instead") then
        let (vCh, ctx1) := ctx.allocVar
        let pool : ObjectExpr := .inZones .yourGraveyard (.all #[.any #[.hasType .instant, .hasType .sorcery], .isKind .card])
        let chI : Instruction := .player (.chooseObjects .you pool (.exact (.const 1)))
        let castI : Instruction := .stack (.mayCastOrPlay (.stepObjects vCh) {
          duration := .untilEndOfTurn, landsAllowed := false, exileOnResolveInstead := true
        })
        return some {
          ctx := { ctx1 with lastSubject? := some (.stepObjects vCh) }
          steps := steps.push (some vCh, chI) |>.push (none, castI)
          idx := idx + 3
        }

  -- 10. `Mob Verdict`: each player secretly votes for another player; damage per opp vote, draw per your vote
  if sLow == "each player secretly votes for another player, then those votes are revealed" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1.startsWith "for each vote an opponent received, " && s1.contains " deals " && s1.contains " damage to that player and each creature that player controls" &&
          s2.startsWith "for each vote you received, draw " then
        let dmgN : Nat :=
          match splitFirstCI? s1 " deals " with
          | some (_, tail) => (parseNatWord? ((splitWords tail).getD 0 "")).getD 2
          | none => 2
        let drawN : Nat :=
          if s2.endsWith "a card" then 1
          else match splitFirstCI? s2 "draw " with
            | some (_, tail) => (parseNatWord? ((splitWords tail).getD 0 "")).getD 1
            | none => 1
        return some {
          ctx
          steps := steps.push (none, .player (.secretCouncilVoteOtherPlayer dmgN drawN))
          idx := idx + 3
        }

  -- 11. `Necromancy` ETB trigger body (Gatherer 3-sentence & canonical rendered form)
  if (sLow.startsWith "it becomes an aura with \"enchant creature put onto the battlefield with " ||
      sLow.startsWith "this permanent becomes aura in addition to its other types and gains \"enchant creature put onto the battlefield with " ||
      sLow.startsWith "this permanent becomes an aura in addition to its other types and gains \"enchant creature put onto the battlefield with ") then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      let isGatherer := s1.startsWith "put target creature card from a graveyard onto the battlefield under your control and attach " &&
        (s2.startsWith "when this enchantment leaves the battlefield, " || s2.startsWith "when this permanent leaves the battlefield, ")
      let isCanon := (s1.startsWith "return target creature card from a graveyard onto the battlefield under your control" ||
          s1.startsWith "put target creature card in a graveyard onto the battlefield under your control") &&
        (idx + 3 < sents.size && (s2.startsWith "attach this permanent to those cards" || s2.startsWith "attach this permanent to those objects"))
      if isGatherer || isCanon then
        let (slotIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .anyGraveyard (.all #[.hasType .creature, .isKind .card])
        }
        let (vPut, ctx2) := ctx1.allocVar
        let auraI : Instruction := .installEffect (.applyContinuous (.whileInZone .this .battlefield) .this
          (.all #[
            .modifyTypes { mode := .add, subtypes := #[.aura] },
            .setEnchantRestriction {
              domain := .object .battlefield (.all #[.hasType .creature, .sameAs .chosenObject])
              count := .exact 1
            }
          ]))
        let putI : Instruction := .moveZone (.target slotIdx) (.battlefield .controller) .put { linkToSource := true }
        let attI : Instruction := .permanent (.attach .this (.stepObjects vPut) false)
        let ltbTrig : Instruction := .installEffect (.createDelayedTrigger {
          pattern := TriggerPattern.permanentLeaves (.sameAs .this)
          duration := .indefinite
          oneShot := true
          effect := { targets := .none, body := .moveZone (.stepObjects vPut) .graveyard .sacrifice {} }
        })
        let consumed := if isCanon then 4 else 3
        return some {
          ctx := { ctx2 with lastSubject? := some (.stepObjects vPut) }
          steps := steps.push (none, auraI)
                        |>.push (some vPut, putI)
                        |>.push (none, attI)
                        |>.push (none, ltbTrig)
          idx := idx + consumed
        }

  -- 12. `Prisoner's Dilemma`: each opponent secretly chooses silence or snitch
  if let some afterCh := sl.dropPrefixLow? "each opponent secretly chooses " then
    if let some pairStr := dropSuffixCI? afterCh ", then the choices are revealed" then
      if let some (optA0, optB0) := splitFirstCI? pairStr " or " then
        if h3 : idx + 3 < sents.size then
          let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
          let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
          let s3 := lower (cleanClause sents[idx + 3])
          if s1.startsWith "if each opponent chose " && s2.startsWith "if each opponent chose " && s3.startsWith "otherwise, " then
            let extractDmg (s : String) (dflt : Nat) : Nat :=
              match splitFirstCI? s " deals " with
              | some (_, tail) => (parseNatWord? ((splitWords tail).getD 0 "")).getD dflt
              | none => dflt
            let dA := extractDmg s1 4
            let dB := extractDmg s2 8
            let dMix := extractDmg s3 12
            return some {
              ctx
              steps := steps.push (none, .player (.secretBinaryChoiceDamage (cleanClause optA0) (cleanClause optB0) dA dB dMix))
              idx := idx + 4
            }

  -- 13. `Spectacular Showdown`: put a double strike counter on target creature, then goad each creature that had one put on it this way
  if sLow == "put a double strike counter on target creature, then goad each creature that had a double strike counter put on it this way" then
    let (slotIdx, ctx1) := ctx.pushTargetSlot {
      domain := .object .battlefield (.hasType .creature)
    }
    let (vCtr, ctx2) := ctx1.allocVar
    let ctrI : Instruction := .permanent (.modifyCounters (.put .doubleStrike (.const 1)) (.target slotIdx))
    let goadI : Instruction := .permanent (.setDesignation (.stepObjects vCtr) .goaded true)
    return some {
      ctx := { ctx2 with lastSubject? := some (.stepObjects vCtr) }
      steps := steps.push (some vCtr, ctrI) |>.push (none, goadI)
      idx := idx + 1
    }

  -- 14. `Stalking Leonin`: exile target creature that's attacking you if it's controlled by the chosen player
  if sLow == "exile target creature that's attacking you if it's controlled by the chosen player" ||
      sLow == "if there is target matching permanent the chosen player controls, exile target creature attacking you" then
    let (slotIdx, ctx1) := ctx.pushTargetSlot {
      domain := .object .battlefield (.all #[.hasType .creature, .combatRole (.attackingPlayer .you)])
    }
    let cond : Condition := .exists (.filter (.target slotIdx) (.controlledBy { relation := .anyPlayer, pred := .isChosenPlayer }))
    let exI : Instruction := .ifCond cond (.moveZone (.target slotIdx) .exile .exile {}) .noop
    return some {
      ctx := { ctx1 with lastSubject? := some (.target slotIdx) }
      steps := steps.push (none, exI)
      idx := idx + 1
    }

  -- 15. `Twilight Prophet`: reveal top card of library and put into hand; each opp loses X life & you gain X life (X = MV)
  if sLow == "reveal the top card of your library and put it into your hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "each opponent loses x life and you gain x life, where x is that card's mana value" then
        let (vRev, ctx1) := ctx.allocVar
        let revI : Instruction := .player (.reveal .you (.topOfLibrary .you (.const 1)))
        let handI : Instruction := .moveZone (.stepObjects vRev) (.hand .controller) .put {}
        let mv : ValueExpr := .objectStat .manaValue (.stepObjects vRev)
        let loseI : Instruction := .life (.lose .opponents mv)
        let gainI : Instruction := .life (.gain .you mv)
        return some {
          ctx := { ctx1 with lastSubject? := some (.stepObjects vRev) }
          steps := steps.push (some vRev, revI)
                        |>.push (none, handI)
                        |>.push (none, loseI)
                        |>.push (none, gainI)
          idx := idx + 2
        }
  if sLow == "reveal the top card of your library" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause sents[idx + 3])
      if (s1 == "put those cards into your hand" || s1 == "put those objects into your hand") &&
          (s2 == "each opponent loses life equal to those objects's mana value" || s2 == "each opponent loses those objects's mana value life") &&
          (s3 == "you gain life equal to those objects's mana value" || s3 == "you gain those objects's mana value life") then
        let (vRev, ctx1) := ctx.allocVar
        let revI : Instruction := .player (.reveal .you (.topOfLibrary .you (.const 1)))
        let handI : Instruction := .moveZone (.stepObjects vRev) (.hand .controller) .put {}
        let mv : ValueExpr := .objectStat .manaValue (.stepObjects vRev)
        let loseI : Instruction := .life (.lose .opponents mv)
        let gainI : Instruction := .life (.gain .you mv)
        return some {
          ctx := { ctx1 with lastSubject? := some (.stepObjects vRev) }
          steps := steps.push (some vRev, revI)
                        |>.push (none, handI)
                        |>.push (none, loseI)
                        |>.push (none, gainI)
          idx := idx + 4
        }

  -- 16. `Unexplained Absence`: for each player, exile up to one target nonland permanent they control; controller cloaks top card
  if sLow == "for each player, exile up to one target nonland permanent that player controls" ||
      sLow == "exile up to one target nonland permanent that player controls for each player" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "for each permanent exiled this way, its controller cloaks the top card of their library" ||
          (s1.startsWith "for each " && s1.contains "cloak the top card of ") ||
          (s1.startsWith "for each " && s1.contains "onto the battlefield under ") then
        let (_, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.not (.hasType .land), .controlledBy .thatPlayer])
          count := .upTo 1
          forEach? := some .any
        }
        let (vEx, ctx2) := ctx1.allocVar
        let (vLoop, ctx3) := ctx2.allocLoopVar
        let exI : Instruction := .moveZone .allTargets .exile .exile {}
        let ctrlExpr : PlayerExpr := .controllerOf (.stepObjects vLoop)
        let cloakI : Instruction := .moveZone (.topOfLibrary ctrlExpr (.const 1)) (.battlefield (.player ctrlExpr)) .put { enterAsCloak := true }
        return some {
          ctx := { ctx3 with lastSubject? := some .allTargets }
          steps := steps.push (some vEx, exI) |>.push (none, .forEach (.eachObject (.stepObjects vEx)) vLoop cloakI)
          idx := idx + 2
        }

  return none

/-- LTC multi-sentence idioms covering both official Gatherer Oracle text and canonical `ToOracle`
round-trip renderings (`Call for Aid`, `Champions of Minas Tirith`, `Círdan the Shipwright`,
`Elrond of the White Council`, `Fell Beast's Shriek`, `Field-Tested Frying Pan`,
`Gandalf of the Secret Fire`, `Gandalf, Westward Voyager`, `Knollspine Dragon`,
`Mirkwood Trapper`, `Mists of Lórien`, `Model of Unity`, `Olórin's Searing Light`,
`Sail into the West`, `Sorcerous Squall`, `Trap the Trespassers`, `Travel Through Caradhras`,
`Well of Lost Dreams`). -/
@[noinline] private def tryParseLtcMultiSentenceIdiom?
    (cardName : String) (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low
  let normSent (raw : String) : String :=
    lower (cleanClause (replaceCardNameOutsideQuotes raw cardName "this permanent"))

  -- 1. `Call for Aid`
  if sLow == "gain control of all creatures target opponent controls until end of turn" ||
      sLow == "you gain control of all creatures target opponent controls until end of turn" ||
      sLow == "you gain control of creatures controlled by target opponent until end of turn" ||
      sLow == "gain control of creatures target player controls until end of turn" then
    if h4 : idx + 4 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let s3 := normSent (sents[idx + 3]'(by omega))
      let s4 := normSent (sents[idx + 4]'(by omega))
      if (s1 == "untap those creatures" || s1 == "untap those objects" || s1 == "untap those cards") &&
          (s2 == "they gain haste until end of turn" || s2 == "those objects gain haste until end of turn" ||
           s2 == "those cards gains haste until end of turn" || s2 == "those cards gain haste until end of turn") &&
          (s3 == "you can't attack that player this turn" || s3.contains "can't attack target" || s3.contains "can't attack that player") &&
          (s4 == "you can't sacrifice those creatures this turn" || s4.contains "can't sacrifice") then
        let (slot0, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
        let (vCtrl, ctx2) := ctx1.allocVar
        let ctrlPool : ObjectExpr := .inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.target slot0))])
        let i0 : Instruction := .installEffect (.applyContinuous .untilEndOfTurn ctrlPool (.gainControl .you))
        let i1 : Instruction := .permanent (.setTapped (.stepObjects vCtrl) false)
        let i2 : Instruction := .installEffect (.applyContinuous .untilEndOfTurn (.stepObjects vCtrl) (.grantKeywords #[.simple .haste]))
        let i3 : Instruction := .installEffect (.applyRule .untilEndOfTurn (.combat (.cantAttackPlayer (.all #[.hasType .creature, .controlledBy .you]) (.ofExpr (.target slot0)) none true)))
        let i4 : Instruction := .installEffect (.applyRule .untilEndOfTurn (.player (.cantSacrifice .you (.sameAs (.stepVar vCtrl)))))
        return some {
          ctx := ctx2
          steps := steps.push (some vCtrl, i0) |>.push (none, i1) |>.push (none, i2) |>.push (none, i3) |>.push (none, i4)
          idx := idx + 5
        }

  -- 2. `Champions of Minas Tirith`
  if sLow == "that opponent may pay {x}, where x is the number of cards in their hand" ||
      sLow == "that player may pay {1} for each the number of cards in that player's hand" ||
      (sLow.startsWith "that player may pay " && sLow.contains "hand") then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "if they don't, they can't attack you this combat" ||
          s1 == "if not, creatures that player controls can't attack you until end of combat" ||
          (s1.startsWith "if " && s1.contains "can't attack you") then
        let who : PlayerExpr := .triggerPlayer .actor
        let cost : CostSpec := CostSpec.ofItem (.payGenericValue (.playerMetric .handSize who))
        let onNo : Instruction := .installEffect (.applyRule .untilEndOfCombat
          (.combat (.cantAttackPlayer (.all #[.hasType .creature, .controlledBy (.ofExpr who)]) .you none true)))
        return some { ctx, steps := steps.push (none, .optional who (some cost) .noop onNo), idx := idx + 2 }

  -- 3. `Círdan the Shipwright`
  if sLow == "each player secretly votes for a player, then those votes are revealed" then
    if h2 : idx + 2 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      if s1 == "each player draws a card for each vote they received" &&
          s2 == "each player who received no votes may put a permanent card from their hand onto the battlefield" then
        return some { ctx, steps := steps.push (none, .player .secretCouncilVotePlayer), idx := idx + 3 }

  -- 4. `Elrond of the White Council`
  if sLow == "each player secretly votes for fellowship or aid, then those votes are revealed" then
    let mkElrond (ctx : DiscourseCtx) : DiscourseCtx × Instruction :=
      let (vVoter, ctx1) := ctx.allocLoopVar
      let (vCh, ctx2) := ctx1.allocVar
      let onFellowship : Instruction :=
        .bind vCh (.player (.eachOpponentChoosesPermanent (.hasType .creature) (.stepPlayers vVoter)))
          (.installEffect (.applyContinuous .indefinite (.stepObjects vCh)
            (.all #[.gainControl .you,
              .grantStatic #[.ruleModifying none (.combat (.cantAttackPlayer (.sameAs .this) (.ofExpr (.ownerOf .this)) none true))]])))
      let onAid : Instruction :=
        .permanent (.modifyCounters (.put .plusOnePlusOne (.stepMetric .chosenNumber vVoter))
          (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])))
      (ctx2, .councilsDilemma "fellowship" "aid" vVoter onFellowship onAid true .any true true)
    if h3 : idx + 3 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let s3 := normSent (sents[idx + 3]'(by omega))
      if s1.startsWith "for each fellowship vote, " &&
          s2.contains "gain control" && s2.contains "can't attack" &&
          (s3 == "then for each aid vote, put a +1/+1 counter on each creature you control" ||
           s3 == "for each aid vote, put a +1/+1 counter on each creature you control" ||
           s3 == "for each aid vote, put the chosen number +1/+1 counters on each creature you control") then
        let (ctx1, body) := mkElrond ctx
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 4 }
    if h2 : idx + 2 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      if s1.startsWith "for each fellowship vote, " && s2.startsWith "for each aid vote, " then
        let (ctx1, body) := mkElrond ctx
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 5. `Fell Beast's Shriek`
  if sLow == "each opponent chooses a creature they control" then
    let mkShriek (ctx : DiscourseCtx) : DiscourseCtx × Instruction :=
      let (vCh, ctx1) := ctx.allocVar
      let body : Instruction :=
        .bind vCh (.player (.eachOpponentChoosesPermanent (.hasType .creature)))
          (.seq #[
            .permanent (.setTapped (.stepObjects vCh) true),
            .permanent (.setDesignation (.stepObjects vCh) .goaded true)
          ])
      (ctx1, body)
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "tap and goad the chosen creatures" then
        let (ctx1, body) := mkShriek ctx
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }
      if h2 : idx + 2 < sents.size then
        let s2 := normSent (sents[idx + 2]'(by omega))
        if (s1 == "tap those objects" || s1 == "tap those creatures" || s1 == "tap those cards") &&
            (s2 == "goad those objects" || s2 == "goad those creatures" || s2 == "goad those cards") then
          let (ctx1, body) := mkShriek ctx
          return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 6. `Field-Tested Frying Pan`
  let mkFryingPan (ctx : DiscourseCtx) : DiscourseCtx × Instruction :=
    let (vTok, ctx1) := ctx.allocVar
    let halflingSpec : TokenSpec := .custom {
      colors := ColorSet.singleton .white
      types := #[.creature]
      subtypes := #[.halfling]
      power? := some (.const 1)
      toughness? := some (.const 1)
    }
    let body : Instruction := .seq #[
      .create (.tokens .you (.const 1) (.predefined .food #[]) {}),
      .bind vTok (.create (.tokens .you (.const 1) halflingSpec {}))
        (.permanent (.attach .this (.stepObjects vTok)))
    ]
    (ctx1, body)
  if sLow == "create a food token, then create a 1/1 white halfling creature token and attach this equipment to it" ||
      sLow == "create a food token, then create a 1/1 white halfling creature token and attach this permanent to it" then
    let (ctx1, body) := mkFryingPan ctx
    return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 1 }
  if sLow == "create a food token" then
    if h2 : idx + 2 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      if s1 == "create a 1/1 white halfling creature token" &&
          (s2 == "attach this permanent to those cards" || s2 == "attach this permanent to those objects" ||
           s2 == "attach this equipment to those cards" || s2 == "attach this equipment to it") then
        let (ctx1, body) := mkFryingPan ctx
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 7. `Gandalf of the Secret Fire`
  if sLow == "exile that card with three time counters on it instead of putting it into your graveyard as it resolves" ||
      sLow == "exile that object with three time counters on it instead of putting it into its owner's graveyard as it resolves" ||
      sLow == "exile that permanent with 3 time counters on it instead of putting it into its owner's graveyard as it resolves" ||
      sLow == "exile that object with 3 time counters on it instead of putting it into its owner's graveyard as it resolves" ||
      sLow == "until end of turn, exile that object with three time counters on it instead of putting it into its owner's graveyard as it resolves" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "then if the exiled card doesn't have suspend, it gains suspend" ||
          s1 == "then if the exiled card doesn't have suspend, it gains suspend until end of turn" then
        let repl : Instruction := .installEffect (.applyReplacement .untilEndOfTurn
          (.exileSpellOnResolve .triggerSubject (some .time) false 3 true))
        return some { ctx, steps := steps.push (none, repl), idx := idx + 2 }

  -- 8. `Gandalf, Westward Voyager`
  if sLow == "each opponent reveals the top card of their library" ||
      sLow == "for each opponent, that player reveals the top card of that player's library" ||
      sLow == "for each an opponent, that player reveals the top card of that player's library" then
    let mkGandalfWestward (ctx : DiscourseCtx) : DiscourseCtx × Instruction :=
      let (vRev, ctx1) := ctx.allocVar
      let (vP, ctx2) := ctx1.allocLoopVar
      let revI : Instruction :=
        .forEach (.eachPlayer .opponent) vP
          (.player (.reveal (.stepPlayers vP) (.topOfLibrary (.stepPlayers vP) (.const 1))))
      let cond : Condition := .exists (.filter (.stepObjects vRev) (.shares .cardType .triggerSubject))
      let onYes : Instruction := .seq #[
        .stack (.copyStackObject .triggerSubject (.const 1) true),
        .player (.drawCards .opponents (.const 1))
      ]
      let onNo : Instruction := .player (.drawCards .you (.const 1))
      (ctx2, .bind vRev revI (.ifCond cond onYes onNo))
    if h3 : idx + 3 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let s3 := normSent (sents[idx + 3]'(by omega))
      if s1.startsWith "if there is those objects matching " && s1.endsWith "copy that spell" &&
          s2 == "you may choose new targets for the copy; each opponent draws a card" &&
          (s3 == "otherwise, draw a card" || s3 == "otherwise, you draw a card") then
        let (ctx2, body) := mkGandalfWestward ctx
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 4 }
    if h2 : idx + 2 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let isGatherer :=
        s1 == "if any of those cards shares a card type with that spell, copy that spell, you may choose new targets for the copy, and each opponent draws a card" &&
        s2 == "otherwise, you draw a card"
      let isCanon :=
        s1.startsWith "if there is those objects matching " && s1.contains "copy that object" && s1.contains "draw a card" &&
        (s2 == "otherwise, draw a card" || s2 == "otherwise, you draw a card")
      if isGatherer || isCanon then
        let (ctx2, body) := mkGandalfWestward ctx
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 3 }

  -- 9. `Knollspine Dragon`
  let mkKnollspine (ctx : DiscourseCtx) : DiscourseCtx × Instruction :=
    let (slot0, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
    let body : Instruction := .optional .you none
      (.seq #[
        .moveZone (.inZones .yourHand .anyObject) .graveyard .discard {},
        .player (.drawCards .you (.playerMetric .damageDealtThisTurn (.target slot0)))
      ]) .noop
    (ctx1, body)
  if sLow == "you may discard your hand and draw cards equal to the damage dealt to target opponent this turn" ||
      (sLow.startsWith "you may discard " && sLow.contains "damage dealt to target opponent this turn") then
    let (ctx1, body) := mkKnollspine ctx
    return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 1 }
  if sLow == "you may discard card in your hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "if you do, draw the damage dealt to target player this turn cards" ||
          s1 == "if you do, draw the damage dealt to target opponent this turn cards" then
        let (ctx1, body) := mkKnollspine ctx
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 10. `Mirkwood Trapper`
  if sLow == "that player chooses an attacking creature" ||
      sLow == "the attacking player chooses an attacking creature" ||
      sLow == "that object's controller chooses an attacking creature" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "it gets +2/+0 until end of turn" || s1 == "those objects get +2/+0 until end of turn" ||
          s1 == "those cards get +2/+0 until end of turn" || s1 == "those cards gets +2/+0 until end of turn" then
        let (vCh, ctx1) := ctx.allocVar
        let pool : ObjectExpr := .inZones .battlefield (.all #[.hasType .creature, .combatRole .attacking])
        let body : Instruction :=
          .bind vCh (.player (.chooseObjects .attackingPlayer pool (.exact (.const 1))))
            (.installEffect (.applyContinuous .untilEndOfTurn (.stepObjects vCh) (.modifyPT (.const 2) (.const 0))))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 11. `Mists of Lórien`
  if sLow == "return target nonland permanent and each other nonland permanent with the same mana value as that permanent to their owners' hands" ||
      (sLow.startsWith "return target nonland permanent and " && sLow.contains "mana value" &&
       (sLow.endsWith "to their owners' hands" || sLow.endsWith "to its owner's hand")) then
    let (slot0, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.not (.hasType .land)) }
    let objs : ObjectExpr := .union #[
      .target slot0,
      .inZones .battlefield (.all #[.otherThan (.target slot0), .not (.hasType .land),
        .stat .manaValue .eq (.objectStat .manaValue (.target slot0))])
    ]
    return some { ctx := ctx1, steps := steps.push (none, .moveZone objs (.hand .owner) .returnToHand {}), idx := idx + 1 }

  -- 12. `Model of Unity`
  if sLow == "you and each opponent who voted for a choice you voted for may scry 2" then
    let (vP, ctx1) := ctx.allocLoopVar
    let body : Instruction := .seq #[
      .optional .you none (.player (.scry .you (.const 2))) .noop,
      .forEach (.eachPlayer { relation := .opponent, pred := .votedForYourChoice }) vP
        (.optional (.stepPlayers vP) none (.player (.scry (.stepPlayers vP) (.const 2))) .noop)
    ]
    return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 1 }
  if sLow == "you may scry 2" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1.startsWith "for each " && s1.contains "voted for a choice you voted for" && s1.contains "may scry 2" then
        let (vP, ctx1) := ctx.allocLoopVar
        let body : Instruction := .seq #[
          .optional .you none (.player (.scry .you (.const 2))) .noop,
          .forEach (.eachPlayer { relation := .opponent, pred := .votedForYourChoice }) vP
            (.optional (.stepPlayers vP) none (.player (.scry (.stepPlayers vP) (.const 2))) .noop)
        ]
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 13. `Olórin's Searing Light`
  if sLow == "each opponent exiles a creature with the greatest power among creatures that player controls" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if (s1.contains "instant" && s1.contains "sorcery" && s1.contains "graveyard" &&
          s1.contains "deals damage to each opponent equal to the power of the creature they exiled") then
        let smCond : Condition :=
          .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.any #[.hasType .instant, .hasType .sorcery]))) (.const 2)
        return some {
          ctx
          steps := steps.push (none, .player (.eachOpponentExilesGreatestPower (some smCond)))
          idx := idx + 2
        }

  -- 14. `Sail into the West`
  if sLow == "starting with you, each player votes for return or embark" then
    if h2 : idx + 2 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      if s1.startsWith "if return gets more votes, each player returns up to two cards from their graveyard to their hand" &&
          s1.contains "exile this permanent" &&
          (s2 == "if embark gets more votes or the vote is tied, each player may discard their hand and draw seven cards" ||
           s2 == "if embark gets more votes or the vote is tied, each player may discard their hand and draw 7 cards") then
        let onRet : Instruction := .seq #[
          .player (.eachPlayerReturnsFromGraveyard 2),
          .moveZone .this .exile .exile {}
        ]
        let onEmb : Instruction := .player (.eachMayDiscardHandAndDraw 7)
        return some {
          ctx
          steps := steps.push (none, .willOfTheCouncilChoice "return" "embark" onRet onEmb)
          idx := idx + 3
        }

  -- 15. `Sorcerous Squall`
  let mkSorcerousSquall (ctx : DiscourseCtx) : DiscourseCtx × Instruction :=
    let (slot0, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
    let body : Instruction := .seq #[
      .moveZone (.topOfLibrary (.target slot0) (.const 9)) .graveyard .mill {},
      .stack (.mayCastOrPlay (.inZones (.graveyardOf (.target slot0)) (.any #[.hasType .instant, .hasType .sorcery])) {
        duration := .untilEndOfTurn
        landsAllowed := false
        freeCast := true
        castNow := true
        exileOnResolveInstead := true
        maxCasts? := some 1
      })
    ]
    (ctx1, body)
  if sLow == "target opponent mills nine cards, then you may cast an instant or sorcery spell from that player's graveyard without paying its mana cost" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "if that spell would be put into a graveyard, exile it instead" then
        let (ctx1, body) := mkSorcerousSquall ctx
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }
  if sLow == "target opponent mills nine cards" || sLow == "target opponent mills 9 cards" then
    if h2 : idx + 2 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      if s1.startsWith "you may cast " && s1.contains "instant or sorcery" && s1.contains "without paying" &&
          s2.contains "would be put into a graveyard" && s2.contains "exile it instead" then
        let (ctx1, body) := mkSorcerousSquall ctx
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 16. `Trap the Trespassers`
  if sLow == "each player secretly votes for a creature you don't control, then those votes are revealed" ||
      sLow == "each player secretly votes for a creature you don't control permanent, then those votes are revealed" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if (s1 == "for each creature with one or more votes, put that many stun counters on it, then tap it" ||
          s1 == "for each permanent with one or more votes, put that many stun counters on it, then tap it") then
        let op : PlayerOp := .secretCouncilVotePermanentCounters (.all #[.hasType .creature, .not (.controlledBy .you)]) .stun true
        return some { ctx, steps := steps.push (none, .player op), idx := idx + 2 }

  -- 17. `Travel Through Caradhras`
  if sLow == "starting with you, each player votes for redhorn pass or mines of moria" then
    let mkCaradhras (ctx : DiscourseCtx) : DiscourseCtx × Instruction :=
      let (vVote, ctx1) := ctx.allocLoopVar
      let onRedhorn : Instruction := .player (.searchLibrary {
        searcher := .you
        zones := .libraryOf .you
        filter := .all #[.hasSupertype .basic, .hasType .land]
        count := .upTo (.const 1)
        dest := .battlefield .controller
        mods := { tapped := true }
        shuffle := true
      })
      let onMoria : Instruction :=
        .moveZone (.inZones .yourGraveyard .anyObject) (.hand .controller) .returnToHand
          { choice? := some { chooser := .controller, count := .exact (.const 1) } }
      (ctx1, .councilsDilemma "Redhorn Pass" "Mines of Moria" vVote onRedhorn onMoria)
    if h3 : idx + 3 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let s3 := normSent (sents[idx + 3]'(by omega))
      if s1 == "for each redhorn pass vote, search your library for a basic land card and put it onto the battlefield tapped" &&
          s2 == "if you search your library this way, shuffle" &&
          s3 == "for each mines of moria vote, return a card from your graveyard to your hand" then
        let (ctx1, body) := mkCaradhras ctx
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 4 }
    if h2 : idx + 2 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      if s1.startsWith "for each redhorn pass vote, search your library for " &&
          s2.startsWith "for each mines of moria vote, return " then
        let (ctx1, body) := mkCaradhras ctx
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 18. `Well of Lost Dreams`
  if sLow == "you may pay {x}, where x is less than or equal to the amount of life you gained" ||
      sLow == "you may pay {x}, where x is less than or equal to that amount" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "if you do, draw x cards" then
        let cost : CostSpec := CostSpec.ofItem (.manaBoundedX { symbols := #[.x] } .eventAmount)
        return some {
          ctx
          steps := steps.push (none, .optional .you (some cost) (.player (.drawCards .you .chosenX)) .noop)
          idx := idx + 2
        }

  -- 19. `Sylvan Offering`
  if sLow == "choose an opponent" then
    let mkSylvanOffering (ctx : DiscourseCtx) : DiscourseCtx × Array (Option VarId × Instruction) :=
      let (v0, ctx1) := ctx.allocVar
      let (v1, ctx2) := ctx1.allocVar
      let treefolk : TokenSpec := .custom {
        colors := ColorSet.singleton .green
        types := #[.creature]
        subtypes := #[.treefolk]
        power? := some .chosenX
        toughness? := some .chosenX
      }
      let elfWarrior : TokenSpec := .custom {
        colors := ColorSet.singleton .green
        types := #[.creature]
        subtypes := #[.elf, .warrior]
        power? := some (.const 1)
        toughness? := some (.const 1)
      }
      (ctx2, #[
        (some v0, .player (.choose .you .opponent)),
        (none, .create (.tokens .you (.const 1) treefolk {})),
        (none, .create (.tokens (.stepPlayers v0) (.const 1) treefolk {})),
        (some v1, .player (.choose .you .opponent)),
        (none, .create (.tokens .you .chosenX elfWarrior {})),
        (none, .create (.tokens (.stepPlayers v1) .chosenX elfWarrior {}))
      ])
    if h3 : idx + 3 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let s3 := normSent (sents[idx + 3]'(by omega))
      if s1 == "you and that player each create an x/x green treefolk creature token" &&
          s2 == "choose an opponent" &&
          s3 == "you and that player each create x 1/1 green elf warrior creature tokens" then
        let (ctx2, extra) := mkSylvanOffering ctx
        return some { ctx := ctx2, steps := steps ++ extra, idx := idx + 4 }
    if h5 : idx + 5 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let s3 := normSent (sents[idx + 3]'(by omega))
      let s4 := normSent (sents[idx + 4]'(by omega))
      let s5 := normSent (sents[idx + 5]'(by omega))
      if s1 == "create a x/x green treefolk creature token" &&
          s2 == "that player creates a x/x green treefolk creature token" &&
          s3 == "choose an opponent" &&
          s4 == "create x 1/1 green elf warrior creature tokens" &&
          s5 == "the player from step 1 creates x 1/1 green elf warrior creature tokens" then
        let (ctx2, extra) := mkSylvanOffering ctx
        return some { ctx := ctx2, steps := steps ++ extra, idx := idx + 6 }

  -- 20. `Monstrosity of the Lake`
  if sLow == "you may pay {5}" then
    let mkMonstrosity (ctx : DiscourseCtx) : DiscourseCtx × Instruction :=
      let oppCrea : ObjectExpr := .inZones .battlefield (.all #[.hasType .creature, .controlledBy .opponent])
      let body : Instruction := .optional .you (some (CostSpec.ofMana (ManaCost.ofGeneric 5)))
        (.seq #[
          .permanent (.setTapped oppCrea true),
          .permanent (.modifyCounters (.put .stun (.const 1)) oppCrea)
        ]) .noop
      (ctx, body)
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "if you do, tap all creatures your opponents control, then put a stun counter on each of those creatures" ||
          s1 == "if you do, tap creature an opponent controls; put a stun counter on creature an opponent controls" ||
          s1 == "if you do, tap creatures your opponents control; put a stun counter on creatures your opponents control" then
        let (ctx1, body) := mkMonstrosity ctx
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 21. `Lobelia, Defender of Bag End` (mode 1: play at most ONE card exiled with Lobelia)
  if sLow == "until end of turn, you may play a card exiled with this permanent without paying its mana cost" ||
      sLow == "you may play up to 1 of a card exiled with this permanent until end of turn without paying their mana costs" ||
      sLow == "you may play up to 1 of a card exiled with this permanent until end of turn without paying its mana cost" then
    let body : Instruction := .stack (.mayCastOrPlay (.linkedExile .this) {
      duration := .untilEndOfTurn
      landsAllowed := true
      freeCast := true
      castNow := false
      maxCasts? := some 1
    })
    return some { ctx, steps := steps.push (none, body), idx := idx + 1 }

  return none

/-- LTR multi-sentence idioms covering both official Gatherer Oracle text and canonical `ToOracle`
round-trip renderings (`Elven Farsight`, `Doors of Durin`, `Ent's Fury`, `Faramir, Prince of Ithilien`,
`Fear, Fire, Foes!`, `Galadriel of Lothlórien`, `Gimli, Mournful Avenger`, `Gollum, Scheming Guide`,
`Grishnákh, Brash Instigator`, `Hew the Entwood`, `Isildur's Fateful Strike`, `Long List of the Ents`,
`One Ring to Rule Them All`, `Rise of the Witch-king`, `Sauron's Ransom`). -/
@[noinline] private def tryParseLtrMultiSentenceIdiom?
    (cardName : String) (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low
  let normSent (raw : String) : String :=
    lower (cleanClause (replaceCardNameOutsideQuotes raw cardName "this permanent"))

  -- 1. `Elven Farsight`
  if sLow == "scry 3, then you may reveal the top card of your library" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "if a creature card is revealed this way, draw a card" then
        let (vRev, ctx1) := ctx.allocVar
        let body : Instruction := .seq #[
          .player (.scry .you (.const 3)),
          .optional .you none
            (.bind vRev (.player (.reveal .you (.topOfLibrary .you (.const 1))))
              (.ifCond (.exists (.filter (.stepObjects vRev) (.hasType .creature)))
                (.player (.drawCards .you (.const 1))) .noop))
            .noop
        ]
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }
  if sLow == "scry 3" then
    if h2 : idx + 2 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      if s1 == "you may reveal the top card of your library" &&
          s2 == "if you do, if there is those objects matching creature, draw a card" then
        let (vRev, ctx1) := ctx.allocVar
        let body : Instruction := .seq #[
          .player (.scry .you (.const 3)),
          .optional .you none
            (.bind vRev (.player (.reveal .you (.topOfLibrary .you (.const 1))))
              (.ifCond (.exists (.filter (.stepObjects vRev) (.hasType .creature)))
                (.player (.drawCards .you (.const 1))) .noop))
            .noop
        ]
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 1b. `Galadriel of Lothlórien`
  if sLow == "you may reveal the top card of your library" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "if a land card is revealed this way, put it onto the battlefield tapped" ||
          s1 == "if you do, if there is those objects matching land, return those cards onto the battlefield under your control tapped" then
        let (vRev, ctx1) := ctx.allocVar
        let body : Instruction :=
          .optional .you none
            (.bind vRev (.player (.reveal .you (.topOfLibrary .you (.const 1))))
              (.ifCond (.exists (.filter (.stepObjects vRev) (.hasType .land)))
                (.moveZone (.stepObjects vRev) (.battlefield .controller) .put { tapped := true }) .noop))
            .noop
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 2. `Doors of Durin`
  if sLow == "scry 2, then you may reveal the top card of your library" || sLow == "scry 2" then
    if h2 : idx + 2 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let isGatherer := sLow == "scry 2, then you may reveal the top card of your library" &&
          s1 == "if a creature card is revealed this way, put it onto the battlefield tapped and attacking" &&
          s2 == "until your next turn, it gains trample if you control a dwarf and hexproof if you control an elf"
      let isCanonical := sLow == "scry 2" &&
          s1 == "you may reveal the top card of your library" &&
          s2.startsWith "if you do, if there is those objects matching creature, return those cards onto the battlefield under your control tapped and attacking;" &&
          s2.contains "gains trample until your next turn" && s2.contains "gains hexproof until your next turn"
      if isGatherer || isCanonical then
        let (vRev, ctx1) := ctx.allocVar
        let (vPut, ctx2) := ctx1.allocVar
        let body : Instruction := .seq #[
          .player (.scry .you (.const 2)),
          .optional .you none
            (.bind vRev (.player (.reveal .you (.topOfLibrary .you (.const 1))))
              (.ifCond (.exists (.filter (.stepObjects vRev) (.hasType .creature)))
                (.bind vPut (.moveZone (.stepObjects vRev) (.battlefield .controller) .put { tapped := true, attacking := true })
                  (.seq #[
                    .ifCond (.exists (.inZones .battlefield (.all #[.hasSubtype (.literal .dwarf), .controlledBy .you])))
                      (.installEffect (.applyContinuous (.untilNextTurnOf .you) (.stepObjects vPut) (.grantKeywords #[.simple .trample]))) .noop,
                    .ifCond (.exists (.inZones .battlefield (.all #[.hasSubtype (.literal .elf), .controlledBy .you])))
                      (.installEffect (.applyContinuous (.untilNextTurnOf .you) (.stepObjects vPut) (.grantKeywords #[.hexproof none]))) .noop
                  ]))
                .noop))
            .noop
        ]
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 3 }

  -- 3. `Ent's Fury`
  if sLow == "put a +1/+1 counter on target creature you control if its power is 4 or greater" ||
      sLow == "if there is target creature you control matching permanent with power 4 or greater, put a +1/+1 counter on target" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "then that creature gets +1/+1 until end of turn and fights target creature you don't control" then
        let (slot0, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you])
        }
        let (slot1, ctx2) := ctx1.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)])
        }
        let i0 : Instruction :=
          .ifCond (.exists (.filter (.target slot0) (.stat .power .ge (.const 4))))
            (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) (.target slot0))) .noop
        let i1 : Instruction :=
          .installEffect (.applyContinuous .untilEndOfTurn (.target slot0) (.modifyPT (.const 1) (.const 1)))
        let i2 : Instruction := .damage (.fight (.target slot0) (.target slot1))
        return some { ctx := ctx2, steps := steps.push (none, i0) |>.push (none, i1) |>.push (none, i2), idx := idx + 2 }
      if h2 : idx + 2 < sents.size then
        let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
        if (s1 == "target gets +1/+1 until end of turn" || s1 == "that creature gets +1/+1 until end of turn") &&
            (s2 == "target fights target creature you don't control" || s2 == "that creature fights target creature you don't control") then
          let (slot0, ctx1) := ctx.pushTargetSlot {
            domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you])
          }
          let (slot1, ctx2) := ctx1.pushTargetSlot {
            domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)])
          }
          let i0 : Instruction :=
            .ifCond (.exists (.filter (.target slot0) (.stat .power .ge (.const 4))))
              (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) (.target slot0))) .noop
          let i1 : Instruction :=
            .installEffect (.applyContinuous .untilEndOfTurn (.target slot0) (.modifyPT (.const 1) (.const 1)))
          let i2 : Instruction := .damage (.fight (.target slot0) (.target slot1))
          return some { ctx := ctx2, steps := steps.push (none, i0) |>.push (none, i1) |>.push (none, i2), idx := idx + 3 }

  -- 4. `Faramir, Prince of Ithilien`
  if sLow == "choose an opponent" then
    if h2 : idx + 2 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      if ((s1 == "at the beginning of that player's next end step, you draw a card if they didn't attack you that turn") ||
          (s1.startsWith "at the beginning of that player's end step" && s1.contains "attacked you this turn" && s1.endsWith "draw a card") ||
          (s1.startsWith "at the beginning of each end step" && s1.contains "attacked you this turn" && s1.endsWith "draw a card")) &&
          s2 == "otherwise, create three 1/1 white human soldier creature tokens" then
        let (vOpp, ctx1) := ctx.allocVar
        let soldierSpec : TokenSpec := .custom {
          colors := ColorSet.singleton .white
          types := #[.creature]
          subtypes := #[.human, .soldier]
          power? := some (.const 1)
          toughness? := some (.const 1)
          abilities := #[]
        }
        let body : Instruction :=
          .bind vOpp (.player (.choose .you .opponent))
            (.installEffect (.createDelayedTrigger {
              pattern := .stepBegins .end (.player (.ofExpr (.stepPlayers vOpp)))
              duration := .indefinite
              oneShot := true
              effect := {
                body := .ifCond (.not (.playerPred (.stepPlayers vOpp) .attackedYouThisTurn))
                  (.player (.drawCards .you (.const 1)))
                  (.create (.tokens .you (.const 3) soldierSpec {}))
              }
            }))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 5. `Fear, Fire, Foes!`
  if sLow == "damage can't be prevented this turn" || sLow == "damage can't be prevented until end of turn" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      let mkFearFireFoes (ctx : DiscourseCtx) : DiscourseCtx × Array (Option VarId × Instruction) :=
        let (slot0, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.hasType .creature)
        }
        let i0 : Instruction := .installEffect (.applyRule .untilEndOfTurn (.game .damageCantBePrevented))
        let i1 : Instruction := .damage (.dealConditional .this #[
          (.all #[], .targetSlot slot0, .chosenX),
          (.all #[], .objects (.inZones .battlefield (.all #[.hasType .creature, .otherThan (.target slot0),
            .controlledBy (.ofExpr (.controllerOf (.target slot0)))])), .const 1)
        ])
        (ctx1, #[(none, i0), (none, i1)])
      let isFearSingleSent :=
        s1 == "this permanent deals x damage to target creature and 1 damage to each other creature with the same controller" ||
        s1 == "this spell deals x damage to target creature and 1 damage to each other creature with the same controller" ||
        ((s1.startsWith "this permanent deals x damage to target creature and 1 damage to each " ||
          s1.startsWith "this spell deals x damage to target creature and 1 damage to each ") &&
          s1.contains "controller")
      if isFearSingleSent then
        let (ctx1, newSteps) := mkFearFireFoes ctx
        return some { ctx := ctx1, steps := steps ++ newSteps, idx := idx + 2 }
      if h2 : idx + 2 < sents.size then
        let s2 := normSent (sents[idx + 2]'(by omega))
        if (s1 == "this permanent deals x damage to target creature" || s1 == "this spell deals x damage to target creature") &&
            s2.contains "deals 1 damage to " && s2.contains "controller" then
          let (ctx1, newSteps) := mkFearFireFoes ctx
          return some { ctx := ctx1, steps := steps ++ newSteps, idx := idx + 3 }

  -- 6. `Gimli, Mournful Avenger`
  if sLow == "put a +1/+1 counter on this permanent" || sLow == "put a +1/+1 counter on this creature" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "when this ability resolves for the third time this turn, this permanent fights up to one target creature you don't control" ||
          s1 == "when this ability resolves for the third time this turn, this creature fights up to one target creature you don't control" ||
          (s1.startsWith "if this is the third time this ability has resolved this turn, when you do, " && s1.contains "fights up to one target creature you don't control") then
        let i0 : Instruction := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this)
        let refl : Instruction := mkReflexiveWhenYouDo {
          targets := .single {
            domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)])
            count := .upTo 1
          }
          body := .damage (.fight .this (.target 0))
        }
        let i1 : Instruction := .ifCond (.turnHistory (.nthResolutionThisTurn 3)) refl .noop
        return some { ctx, steps := steps.push (none, i0) |>.push (none, i1), idx := idx + 2 }

  -- 7. `Gollum, Scheming Guide`
  if sLow == "look at the top two cards of your library, put them back in any order, then choose land or nonland" then
    if h4 : idx + 4 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let s3 := normSent (sents[idx + 3]'(by omega))
      let s4 := normSent (sents[idx + 4]'(by omega))
      if s1 == "an opponent guesses whether the top card of your library is the chosen kind" &&
          s2 == "reveal that card" &&
          (s3 == "if they guessed right, remove this permanent from combat" || s3 == "if they guessed right, remove this creature from combat") &&
          (s4 == "otherwise, you draw a card and this permanent can't be blocked this turn" ||
           s4 == "otherwise, you draw a card and this creature can't be blocked this turn") then
        let (vG, ctx1) := ctx.allocVar
        let i0 : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const 2) false
          action := .none
          rest := .topAnyOrder
        })
        let i1 : Instruction :=
          .bind vG (.player (.opponentGuessesTopCardKind .you))
            (.ifCond (.stepSucceeded vG)
              (.permanent (.removeFromCombat .this))
              (.seq #[
                .player (.drawCards .you (.const 1)),
                .installEffect (.applyContinuous .untilEndOfTurn .this (.applyRule (.combat (.cantBeBlocked .self))))
              ]))
        return some { ctx := ctx1, steps := steps.push (none, i0) |>.push (none, i1), idx := idx + 5 }
  if sLow == "look at the top two cards of your library" then
    if h6 : idx + 6 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let s3 := normSent (sents[idx + 3]'(by omega))
      let s4 := normSent (sents[idx + 4]'(by omega))
      let s5 := normSent (sents[idx + 5]'(by omega))
      let s6 := normSent (sents[idx + 6]'(by omega))
      if s1 == "put them back in any order" &&
          s2 == "choose land or nonland" &&
          s3 == "an opponent guesses whether the top card of your library is the chosen kind" &&
          s4 == "reveal that card" &&
          s5 == "if you do, remove this permanent from combat" &&
          s6 == "otherwise, draw a card; this permanent can't be blocked this turn" then
        let (vG, ctx1) := ctx.allocVar
        let i0 : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const 2) false
          action := .none
          rest := .topAnyOrder
        })
        let i1 : Instruction :=
          .bind vG (.player (.opponentGuessesTopCardKind .you))
            (.ifCond (.stepSucceeded vG)
              (.permanent (.removeFromCombat .this))
              (.seq #[
                .player (.drawCards .you (.const 1)),
                .installEffect (.applyContinuous .untilEndOfTurn .this (.applyRule (.combat (.cantBeBlocked .self))))
              ]))
        return some { ctx := ctx1, steps := steps.push (none, i0) |>.push (none, i1), idx := idx + 7 }

  -- 8. `Grishnákh, Brash Instigator`
  if sLow == "amass orcs 2" then
    if h3 : idx + 3 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let s3 := normSent (sents[idx + 3]'(by omega))
      if (s1 == "when you do, until end of turn, gain control of target nonlegendary creature an opponent controls with power less than or equal to the amassed army's power" ||
          (s1.startsWith "when you do, gain control of target nonlegendary creature an opponent controls with power less than or equal to " && s1.endsWith "until end of turn")) &&
          (s2 == "untap that creature" || s2 == "untap target") &&
          (s3 == "it gains haste until end of turn" || s3 == "target gains haste until end of turn") then
        let (vA, ctx1) := ctx.allocVar
        let refl : Instruction := mkReflexiveWhenYouDo {
          targets := .single {
            domain := .object .battlefield (.all #[
              .not (.hasSupertype .legendary),
              .hasType .creature,
              .controlledBy .opponent,
              .stat .power .le (.objectStat .power (.stepObjects vA))
            ])
          }
          body := .seq #[
            .installEffect (.applyContinuous .untilEndOfTurn (.target 0) (.gainControl .you)),
            .permanent (.setTapped (.target 0) false),
            .installEffect (.applyContinuous .untilEndOfTurn (.target 0) (.grantKeywords #[.simple .haste]))
          ]
        }
        return some {
          ctx := ctx1
          steps := steps.push (none, .bind vA (.player (.amass .you .orc (.const 2))) refl)
          idx := idx + 4
        }

  -- 9. `Hew the Entwood`
  if sLow == "sacrifice any number of lands" || sLow == "you sacrifice any number of land" ||
      sLow == "sacrifice any number of land you control" then
    if h3 : idx + 3 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let s3 := normSent (sents[idx + 3]'(by omega))
      let isGatherer :=
          s1 == "reveal the top x cards of your library, where x is the number of lands sacrificed this way" &&
          s2 == "choose any number of artifact and/or land cards revealed this way" &&
          s3 == "put all nonland cards chosen this way onto the battlefield, then put all land cards chosen this way onto the battlefield tapped, then put the rest on the bottom of your library in a random order"
      let isCanonical :=
          s1 == "reveal the top x cards of your library, where x is the number of cards moved this way" &&
          s2.startsWith "reveal any number of artifact or land card(s) from among them, put all nonland " &&
          s3 == "put the rest on the bottom of your library in a random order"
      if isGatherer || isCanonical then
        let (vSac, ctx1) := ctx.allocVar
        let sacI : Instruction :=
          .moveZone (.inZones .battlefield (.all #[.hasType .land, .controlledBy .you])) .graveyard .sacrifice {
            choice? := some { chooser := .player .you, count := .anyNumber, filter? := some (.hasType .land) }
          }
        let inspI : Instruction :=
          .player (.inspectLibrary {
            source := .topCards .you (.stepMetric .movedCount vSac) true
            action := .takeMatching (.any #[.hasType .artifact, .hasType .land]) .anyNumber
              (.battlefield .controller) { tapped := true }
              (splitDest? := some (.not (.hasType .land), .battlefield .controller, {}))
            rest := .bottomRandom
          })
        return some { ctx := ctx1, steps := steps.push (none, .bind vSac sacI inspI), idx := idx + 4 }

  -- 10. `Isildur's Fateful Strike`
  if sLow == "destroy target creature" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "if its controller has more than four cards in hand, they exile cards from their hand equal to the difference" ||
          (s1.startsWith "if the number of cards in target's controller's hand is greater than 4, " && s1.contains "exile") then
        let (slot0, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.hasType .creature)
        }
        let ctrl : PlayerExpr := .controllerOf (.target slot0)
        let diff : ValueExpr := .binary .sub (.playerMetric .handSize ctrl) (.const 4)
        let i0 : Instruction := .moveZone (.target slot0) .graveyard .destroy {}
        let i1 : Instruction :=
          .ifCond (.cmp .gt (.playerMetric .handSize ctrl) (.const 4))
            (.moveZone (.inZones (.handOf ctrl) .anyObject) .exile .exile {
              choice? := some { chooser := .player ctrl, count := .exact diff }
            })
            .noop
        return some { ctx := ctx1, steps := steps.push (none, i0) |>.push (none, i1), idx := idx + 2 }

  -- 11. `Long List of the Ents`
  if sLow == "note a creature type that hasn't been noted for this saga" ||
      sLow == "note a creature type that hasn't been noted for this permanent" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "when you next cast a creature spell of that type this turn, that creature enters with an additional +1/+1 counter on it" ||
          ((s1.startsWith "when you next cast " || s1.startsWith "when you cast ") && s1.contains "enters with an additional " && s1.contains "+1/+1 counter") then
        let (vT, ctx1) := ctx.allocVar
        let body : Instruction :=
          .bind vT (.player (.noteUnusedCreatureType .this))
            (.installEffect (.createDelayedTrigger {
              pattern := .castSpell .you (.all #[.hasType .creature, .hasSubtype (.fromStep vT)])
              duration := .untilEndOfTurn
              oneShot := true
              effect := { body := .permanent (.spellEntersWithCounters .triggerSubject #[.plusOnePlusOne]) }
            }))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 12. `One Ring to Rule Them All` (Chapter I)
  -- Evaluate your Ring-bearer's power once after Ring-bearer selection and mill every player
  -- that exact same number of cards in a single simultaneous mill batch (CR 701.13 / 608.2h).
  if sLow == "the ring tempts you, then each player mills cards equal to your ring-bearer's power" then
    let rbPow : ValueExpr := .objectStat .power (.inZones .battlefield (.all #[.controlledBy .you, .hasDesignation .ringBearer]))
    let body : Instruction := .seq #[
      .player (.temptWithRing .you),
      .moveZone (.topOfLibrary .eachPlayer rbPow) .graveyard .mill {}
    ]
    return some { ctx, steps := steps.push (none, body), idx := idx + 1 }

  -- 13. `Rise of the Witch-king`
  if sLow == "each player sacrifices a creature of their choice" ||
      sLow == "for each a player simultaneously, that player sacrifices a creature that player controls" then
    if h1 : idx + 1 < sents.size then
      let s1 := normSent sents[idx + 1]
      if s1 == "if you sacrificed a creature this way, you may return another permanent card from your graveyard to the battlefield" ||
          (s1.startsWith "if there is " && s1.contains "you may" && s1.contains "permanent card" &&
           s1.contains "graveyard" && s1.contains "onto the battlefield") then
        let (vSac, ctx1) := ctx.allocVar
        let (vP, ctx2) := ctx1.allocVar
        let sacI : Instruction :=
          .forEach (.eachPlayer .any true) vP
            (.moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers vP))]))
              .graveyard .sacrifice { choice? := some { chooser := .player (.stepPlayers vP), count := .exact (.const 1) } })
        let retI : Instruction :=
          .ifCond (.exists (.filter (.stepObjects vSac) (.controlledBy .you)))
            (.optional .you none
              (.moveZone (.inZones .yourGraveyard (.all #[.isKind .permanentCard, .otherThan (.stepVar vSac)]))
                (.battlefield .controller) .put { choice? := some { chooser := .player .you, count := .exact (.const 1) } })
              .noop)
            .noop
        return some { ctx := ctx2, steps := steps.push (none, .bind vSac sacI retI), idx := idx + 2 }

  -- 14b. `Atris, Oracle of Half-Truths`: `"target opponent looks at the top <N> cards of your library and separates them into a face-down pile and a face-up pile. Put one pile <d1> and the other <d2>."`
  if let some topRest := sl.dropPrefixLow? "target opponent looks at the top " then
    if let some (cntStr, _) := splitFirstCI? topRest " cards of your library and separates them into a face-down pile and a face-up pile" then
      if let some cntVal := parseCountVal? cntStr then
        if h1 : idx + 1 < sents.size then
          let s1 := normSent (sents[idx + 1]'(by omega))
          if let some pRest := dropPrefixCI? s1 "put one pile " then
            if let some (d1Str, d2Str) := splitFirstCI? pRest " and the other " then
              if let (some (d1, _, ctx1), some (d2, _, ctx2)) :=
                  (parseDestZoneWithMods? ctx d1Str, parseDestZoneWithMods? ctx d2Str) then
                let _ := ctx1
                let (oppSlot, ctx3) := ctx2.pushTargetSlot { domain := .player .opponent, count := .exact 1 }
                let body : Instruction :=
                  .player (.inspectLibrary {
                    source := .topCards .you cntVal false
                    action := .splitIntoPiles (.target oppSlot) .you 2 d1 d2 true
                    rest := .graveyard
                  })
                return some { ctx := ctx3, steps := steps.push (none, body), idx := idx + 2 }

  -- 14. `Sauron's Ransom`
  if sLow == "choose an opponent" then
    if h3 : idx + 3 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let s3 := normSent (sents[idx + 3]'(by omega))
      if s1 == "they look at the top four cards of your library and separate them into a face-down pile and a face-up pile" &&
          s2 == "put one pile into your hand and the other into your graveyard" &&
          s3 == "the ring tempts you" then
        let (vOpp, ctx1) := ctx.allocVar
        let body : Instruction :=
          .bind vOpp (.player (.choose .you .opponent))
            (.seq #[
              .player (.inspectLibrary {
                source := .topCards .you (.const 4) false
                action := .splitIntoPiles (.stepPlayers vOpp) .you 2 (.hand .controller) .graveyard true
                rest := .graveyard
              }),
              .player (.temptWithRing .you)
            ])
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 4 }
    if h5 : idx + 5 < sents.size then
      let s1 := normSent (sents[idx + 1]'(by omega))
      let s2 := normSent (sents[idx + 2]'(by omega))
      let s3 := normSent (sents[idx + 3]'(by omega))
      let s4 := normSent (sents[idx + 4]'(by omega))
      let s5 := normSent (sents[idx + 5]'(by omega))
      if s1 == "look at the top four cards of your library and separate them into a face-down pile and a face-up pile" &&
          s2.endsWith "chooses one of the piles" &&
          s3 == "put that pile into your hand and the other into your graveyard" &&
          s4 == "put the rest into your graveyard" &&
          s5 == "the ring tempts you" then
        let (vOpp, ctx1) := ctx.allocVar
        let body : Instruction :=
          .bind vOpp (.player (.choose .you .opponent))
            (.seq #[
              .player (.inspectLibrary {
                source := .topCards .you (.const 4) false
                action := .splitIntoPiles (.stepPlayers vOpp) .you 2 (.hand .controller) .graveyard true
                rest := .graveyard
              }),
              .player (.temptWithRing .you)
            ])
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 6 }

  return none

/-- LCI multi-sentence idioms covering both official Gatherer Oracle text and canonical `ToOracle`
round-trip renderings (`Bringer of the Last Gift`, `The Tomb of Aclazotz`, `Tishana's Tidebinder`,
`Unstable Glyphbridge`, `Malamet Battle Glyph`). -/
@[noinline] private def tryParseLciMultiSentenceIdiom?
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 1. `Bringer of the Last Gift`: each player simultaneously sacrifices all other creatures they control,
  -- then each player simultaneously returns all creature cards from their graveyard that weren't put there this way (CR 101.4)
  if sLow == "each player sacrifices all other creatures they control" ||
      sLow == "for each a player, that player sacrifices all other creatures that player controls" ||
      sLow.startsWith "for each a player, sacrifice another creature" ||
      sLow == "sacrifice another creature" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "then each player returns all creature cards from their graveyard that weren't put there this way to the battlefield" ||
          s1 == "each player returns all creature cards from their graveyard that weren't put there this way to the battlefield" ||
          s1.startsWith "for each a player, return all creature cards in that player's graveyard other than " ||
          s1.startsWith "for each a player, return creature card in that player's graveyard other than " then
        let (vSac, ctx1) := ctx.allocVar
        let sacI : Instruction :=
          .moveZone (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature]))
            .graveyard .sacrifice {}
        let retI : Instruction :=
          .moveZone (.diff (.inZones { zones := #[.graveyard], owner := .any } (.hasType .creature)) (.stepObjects vSac))
            (.battlefield .owner) .put {}
        return some {
          ctx := ctx1
          steps := steps.push (some vSac, sacI) |>.push (none, retI)
          idx := idx + 2
        }

  -- 2. `The Tomb of Aclazotz`: cast a creature spell from your graveyard this turn with finality counter + Vampire subtype
  if sLow == "you may cast a creature spell from your graveyard this turn" ||
      sLow == "until end of turn, once each turn, you may cast a creature spell from your graveyard" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you do, it enters with a finality counter on it and is a vampire in addition to its other types" then
        let rule : RuleModification := .play (.mayPlayFrom .you .graveyard (.hasType .creature)
          (landsAllowed := false) (onceEachTurn := true)
          (enterCounter? := some .finality) (enterAddSubtype? := some .vampire))
        return some {
          ctx
          steps := steps.push (none, .installEffect (.applyRule .untilEndOfTurn rule))
          idx := idx + 2
        }

  -- 3. `Tishana's Tidebinder`: counter up to one target activated or triggered ability; if artifact/creature/planeswalker, loses all abilities while this remains on battlefield
  if sLow == "counter up to one target activated or triggered ability" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if an ability of an artifact, creature, or planeswalker is countered this way, that permanent loses all abilities for as long as this creature remains on the battlefield" ||
          s1 == "if an ability of an artifact, creature, or planeswalker is countered this way, that permanent loses all abilities for as long as this permanent remains on the battlefield" ||
          (s1.startsWith "if you do and there is the source of target matching " && s1.contains "loses all abilities for as long as this permanent remains on the battlefield") then
        let (slotIdx, ctx1) := ctx.pushTargetSlot {
          domain := .stackAbility .any .anyObject .activatedOrTriggered
          count := .upTo 1
        }
        let (vCtr, ctx2) := ctx1.allocVar
        let ctrI : Instruction := .stack (.counterStack (.target slotIdx) false false)
        let srcExpr : ObjectExpr := .sourceOf (.target slotIdx)
        let cond : Condition := .all #[
          .stepSucceeded vCtr,
          .exists (.filter srcExpr (.any #[.hasType .artifact, .hasType .creature, .hasType .planeswalker]))
        ]
        let loseI : Instruction :=
          .ifCond cond (.installEffect (.applyContinuous (.whileInZone .this .battlefield) srcExpr .loseAllAbilities)) .noop
        return some {
          ctx := { ctx2 with lastSubject? := some (.target slotIdx) }
          steps := steps.push (some vCtr, ctrI) |>.push (none, loseI)
          idx := idx + 2
        }

  -- 4. `Unstable Glyphbridge`: for each player, choose a creature with power 2 or less that player controls; destroy all other creatures
  if sLow == "for each player, choose a creature with power 2 or less that player controls" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "then destroy all creatures except creatures chosen this way" ||
          s1 == "destroy all creatures except creatures chosen this way" ||
          s1 == "then destroy all other creatures" ||
          s1 == "destroy all other creatures" then
        let destI : Instruction :=
          .moveZone (.inZones .battlefield (.hasType .creature)) .graveyard .destroy {
            choice? := some {
              chooser := .controller
              count := .exact (.const 1)
              filter? := some (.stat .power .le (.const 2))
              invertSelection := true
              onePerPlayer := true
            }
          }
        return some {
          ctx
          steps := steps.push (none, destI)
          idx := idx + 2
        }

  -- 5. `Malamet Battle Glyph` round-trip: `"If target creature you control entered this turn, put a +1/+1 counter on it. Target creature you control fights target creature you don't control."`
  if sLow == "if target creature you control entered this turn, put a +1/+1 counter on it" ||
      sLow == "if there is target creature you control matching permanent that entered this turn, put a +1/+1 counter on target" ||
      sLow == "if there is target creature you control matching permanent that entered this turn, put a +1/+1 counter on it" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "it fights target creature you don't control" ||
          s1 == "target fights target creature you don't control" then
        let (slot0, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you])
        }
        let (slot1, ctx2) := ctx1.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)])
        }
        let etbCond : Condition := .exists (.filter (.target slot0) (.history .enteredThisTurn))
        let ctrI : Instruction :=
          .ifCond etbCond (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) (.target slot0))) .noop
        let fightI : Instruction := .damage (.fight (.target slot0) (.target slot1))
        return some {
          ctx := ctx2
          steps := steps.push (none, ctrI) |>.push (none, fightI)
          idx := idx + 2
        }

  return none

/-- Doctor Who (`WHO`) multi-sentence idioms (`Clockspinning`, `The Caves of Androzani`,
`The Face of Boe`, `The Seventh Doctor`, `The Toymaker's Trap`, `Amy's Home`,
`The Eleventh Doctor`, `The Wedding of River Song`, `The Second Doctor`,
`Caught in a Parallel Universe`, `Human–Time Lord Meta-Crisis`, `Amy Pond`,
`Ecstatic Beauty`, `The Parting of the Ways`, `The Day of the Doctor`,
`Last Night Together`, `Vislor Turlough`, `The Pandorica`,
`The Doctor's Childhood Barn`, `Midnight Crusader Shuttle`, `Ensnared by the Mara`,
`The Master, Gallifrey's End`, `Strax, Sontaran Nurse`, `Heaven Sent`,
`Hunted by The Family`). -/
@[noinline] private def tryParseWhoMultiSentenceIdiom? (cardName : String)
    (recParse : String → EffectParseOpts → Option Effect) (opts : EffectParseOpts)
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := lower (cleanClause (replaceCardNameOutsideQuotes sl.orig cardName "this permanent"))

  -- 1. `Clockspinning`: `"Choose a counter on target permanent or suspended card. Remove that counter from that permanent or card or put another of those counters on it."`
  if sLow == "choose a counter on target permanent or suspended card" ||
      sLow == "choose a counter on target permanent or suspended card in exile" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "remove that counter from that permanent or card or put another of those counters on it" then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .anyOf #[.object .battlefield .anyObject, .object .exile (.all #[.isKind .suspended, .isKind .card])]
        }
        return some { ctx := ctx1, steps := steps.push (none, .permanent (.chooseCounterModify (.target tIdx) true true false)), idx := idx + 2 }

  -- 2. `The Caves of Androzani` Ch II–III: `"For each non-Saga permanent, choose a counter on it. You may put an additional counter of that kind on that permanent."`
  if sLow == "for each non-saga permanent, choose a counter on it" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "you may put an additional counter of that kind on that permanent" ||
          s1 == "you may put an additional counter of that kind on it" then
        let (v, ctx1) := ctx.allocLoopVar
        let body : Instruction :=
          .forEach (.eachObject (.inZones .battlefield (.not (.hasSubtype (.literal .saga))))) v
            (.permanent (.chooseCounterModify (.stepObjects v) true false true))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 3. `The Face of Boe`: `"You may cast a spell with suspend from your hand. If you do, pay its suspend cost rather than its mana cost."`
  if sLow == "you may cast a spell with suspend from your hand" then
    if h1 : idx + 1 < sents.size then
      if lower (cleanClause sents[idx + 1]) == "if you do, pay its suspend cost rather than its mana cost" then
        return some { ctx, steps := steps.push (none, .player .mayCastWithSuspendCostFromHand), idx := idx + 2 }

  -- 4. `The Seventh Doctor`: 4-sentence guess + free cast / investigate
  if sLow == "choose a card in your hand" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause sents[idx + 3])
      if s1 == "defending player guesses whether that card's mana value is greater than the number of artifacts you control" &&
          s2 == "if they guessed wrong, you may cast it without paying its mana cost" &&
          s3 == "if you don't cast a spell this way, investigate" then
        return some { ctx, steps := steps.push (none, .player .seventhDoctorGuess), idx := idx + 4 }

  -- 5. `The Toymaker's Trap`: 4-sentence secret number 1..5 guess
  if sLow == "secretly choose a number between 1 and 5 that hasn't been chosen" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (replaceCardNameOutsideQuotes sents[idx + 3] cardName "this permanent"))
      if s1 == "if you do, an opponent guesses which number you chose, then you reveal the number you chose" &&
          s2 == "if they guessed wrong, they lose life equal to the number they guessed and you draw a card" &&
          (s3 == "if they guessed right, sacrifice this enchantment" || s3 == "if they guessed right, sacrifice this permanent") then
        return some { ctx, steps := steps.push (none, .player .toymakersTrapGuess), idx := idx + 4 }

  -- 6. `The Wedding of River Song`: 3-sentence draw 2 + both players exile hand with MV time counters + suspend
  if sLow == "draw two cards, then you may exile a nonland card from your hand with a number of time counters on it equal to its mana value" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "then target opponent does the same" &&
          s2 == "cards exiled this way that don't have suspend gain suspend" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
        return some {
          ctx := ctx1
          steps := steps.push (none, .player (.drawCards .you (.const 2)))
            |>.push (none, .player (.exileHandWithMvSuspend .you (.not (.hasType .land)) true))
            |>.push (none, .player (.exileHandWithMvSuspend (.target tIdx) (.not (.hasType .land)) true))
          idx := idx + 3
        }

  -- 7. `Amy's Home` / `The Eleventh Doctor` / `The Wedding of River Song` RT:
  -- `"[You may | Target opponent may ]exile a [nonland ]card from [your|their] hand with a number of time counters on it equal to its mana value. If it doesn't have suspend, it gains suspend."`
  if sLow.endsWith " hand with a number of time counters on it equal to its mana value" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if it doesn't have suspend, it gains suspend" then
        let spec? : Option (PlayerExpr × ObjectPred × DiscourseCtx) :=
          if sLow == "you may exile a nonland card from your hand with a number of time counters on it equal to its mana value" then
            some (.you, .not (.hasType .land), ctx)
          else if sLow == "you may exile a card from your hand with a number of time counters on it equal to its mana value" then
            some (.you, .anyObject, ctx)
          else if sLow == "target opponent may exile a nonland card from their hand with a number of time counters on it equal to its mana value" then
            let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
            some (.target tIdx, .not (.hasType .land), ctx1)
          else if sLow == "target opponent may exile a card from their hand with a number of time counters on it equal to its mana value" then
            let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
            some (.target tIdx, .anyObject, ctx1)
          else none
        if let some (who, cardPred, ctx1) := spec? then
          return some { ctx := ctx1, steps := steps.push (none, .player (.exileHandWithMvSuspend who cardPred true)), idx := idx + 2 }

  -- 8. `The Second Doctor`: `"Each player may draw a card. Each opponent who does can't attack you or permanents you control during their next turn."`
  if sLow == "each player may draw a card" then
    if h1 : idx + 1 < sents.size then
      if lower (cleanClause sents[idx + 1]) == "each opponent who does can't attack you or permanents you control during their next turn" then
        return some { ctx, steps := steps.push (none, .player .eachPlayerMayDrawNoAttackNextTurn), idx := idx + 2 }

  -- 9. `Caught in a Parallel Universe`: 2-sentence left-creature token copy with menace
  if sLow == "each player chooses a creature controlled by the player to their left" then
    if h1 : idx + 1 < sents.size then
      if lower (cleanClause sents[idx + 1]) == "each player creates a token that's a copy of the creature they chose, except it has menace" then
        return some { ctx, steps := steps.push (none, .player (.eachPlayerCopiesLeftCreature true)), idx := idx + 2 }

  -- 10. `Human–Time Lord Meta-Crisis`: 3-sentence Phenomenon
  if sLow == "each player chooses one or two creatures they control" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "each player creates a token that's a copy of the first creature they chose, except it isn't legendary" &&
          s2 == "then each player who chose a second creature puts a number of +1/+1 counters on the token they created equal to the power of the second creature they chose" then
        return some { ctx, steps := steps.push (none, .player .humanTimeLordMetaCrisis), idx := idx + 3 }

  -- 11. `Amy Pond`: `"choose a suspended card you own and remove that many time counters from it"`
  if sLow == "choose a suspended card you own and remove that many time counters from it" then
    let (v, ctx1) := ctx.allocVar
    let pool : ObjectExpr := .inZones .exile (.all #[.isKind .suspended, .isKind .card, .ownedBy .you])
    let body : Instruction := .bind v (.player (.chooseObjects .you pool (.exact (.const 1))))
      (.permanent (.modifyCounters (.remove (some .time) (.exact .eventAmount)) (.stepObjects v)))
    return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 1 }

  -- 12. `Ecstatic Beauty`: 3-sentence exile top 3 + play until EOT + 4 time counters on suspend cards
  if sLow == "exile the top three cards of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "you may play those cards until end of turn" &&
          s2 == "put four time counters on each of those cards that has suspend" then
        let (vEx, ctx1) := ctx.allocVar
        let body : Instruction :=
          .bind vEx (.moveZone (.topOfLibrary .you (.const 3)) .exile .exile
              { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } })
            (.permanent (.modifyCounters (.put .time (.const 4))
              (.filter (.stepObjects vEx) (.hasKeyword (.param .suspend)))))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 13. `The Parting of the Ways` Ch I: 3-sentence exile top 5 + MV time counters + suspend on nonlands
  if sLow == "exile the top five cards of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "for each nonland card exiled this way, put a number of time counters on that card equal to its mana value" &&
          s2 == "if it doesn't have suspend, it gains suspend" then
        let (vEx, ctx1) := ctx.allocVar
        let (vCard, ctx2) := ctx1.allocLoopVar
        let body : Instruction :=
          .bind vEx (.moveZone (.topOfLibrary .you (.const 5)) .exile .exile {})
            (.forEach (.eachObject (.filter (.stepObjects vEx) (.not (.hasType .land)))) vCard
              (.seq #[
                .permanent (.modifyCounters (.put .time (.objectStat .manaValue (.stepObjects vCard))) (.stepObjects vCard)),
                .installEffect (.applyContinuous .indefinite (.stepObjects vCard) (.grantKeywords #[.suspend 0 (CostSpec.ofMana .zero)]))
              ]))
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 3 }

  -- 14. `The Day of the Doctor` Ch IV: `"Choose up to three Doctors. You may exile all other creatures. If you do, this Saga deals 13 damage to you."`
  if sLow == "choose up to three doctors" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (replaceCardNameOutsideQuotes sents[idx + 2] cardName "this permanent"))
      if s1 == "you may exile all other creatures" &&
          (s2 == "if you do, this saga deals 13 damage to you" || s2 == "if you do, this permanent deals 13 damage to you") then
        let (vCh, ctx1) := ctx.allocVar
        let (vEx, ctx2) := ctx1.allocVar
        let body : Instruction :=
          .bind vCh (.player (.chooseObjects .you (.inZones .battlefield (.hasSubtype (.literal .doctor))) (.upTo (.const 3))))
            (.optional .you none
              (.bind vEx (.moveZone (.diff (.inZones .battlefield (.hasType .creature)) (.stepObjects vCh)) .exile .exile {})
                (.ifCond (.stepSucceeded vEx) (.damage (.deal .this (.players .you) (.const 13) {})) .noop))
              .noop)
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 3 }

  -- 15. `Last Night Together`: `"Choose two target creatures."` (pushes 2-creature target slot for following sentences)
  if sLow == "choose two target creatures" then
    let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.hasType .creature), count := .exact 2 }
    return some { ctx := { ctx1 with lastSubject? := some (.target tIdx) }, steps, idx := idx + 1 }

  -- 16. `Hunted by The Family`: `"Choose up to four target creatures you don't control."`
  if sLow == "choose up to four target creatures you don't control" then
    let (tIdx, ctx1) := ctx.pushTargetSlot {
      domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)])
      count := .upTo 4
    }
    return some { ctx := { ctx1 with lastSubject? := some (.target tIdx) }, steps, idx := idx + 1 }

  -- 17. `Vislor Turlough`: `"you may have an opponent gain control of it. If you do, it's goaded for as long as they control it."`
  if sLow == "you may have an opponent gain control of it" ||
      sLow == "you may have an opponent gain control of this permanent" ||
      sLow == "you may have an opponent gain control of this creature" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you do, it's goaded for as long as they control it" ||
          s1 == "if you do, this permanent is goaded for as long as they control it" then
        let (vOpp, ctx1) := ctx.allocVar
        let body : Instruction :=
          .optional .you none
            (.bind vOpp (.player (.choose .you .opponent))
              (.seq #[
                .installEffect (.applyContinuous .indefinite .this (.gainControl (.stepPlayers vOpp))),
                .installEffect (.applyContinuous (.whileControlledBy .this (.stepPlayers vOpp)) .this (.applyRule (.combat (.goaded .self))))
              ])) .noop
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 18. `The Pandorica`: 3-sentence untap + phase out + can't phase in while tapped + delayed phase in
  if sLow == "untap another target nonland permanent, then it phases out" ||
      sLow == "untap another target nonland permanent" then
    let is3 := sLow == "untap another target nonland permanent, then it phases out"
    let off := if is3 then 1 else 2
    if hEnd : idx + off + 1 < sents.size then
      let phaseOk := is3 || lower (cleanClause (sents[idx + 1]'(by omega))) == "that permanent phases out"
      let sCant := lower (cleanClause (replaceCardNameOutsideQuotes (sents[idx + off]'(by omega)) cardName "this permanent"))
      let sWhen := lower (cleanClause (replaceCardNameOutsideQuotes sents[idx + off + 1] cardName "this permanent"))
      if phaseOk &&
          (sCant == "it can't phase in for as long as this permanent remains tapped" ||
           sCant == "that permanent can't phase in for as long as this permanent remains tapped" ||
           sCant == "permanents that is that object can't phase in for as long as this permanent remains tapped") &&
          (sWhen == "when this permanent becomes untapped or leaves the battlefield, that permanent phases in" ||
           sWhen == "whenever this permanent becomes untapped or leaves the battlefield, that permanent phases in") then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.otherThan .this, .not (.hasType .land)])
        }
        let tgt : ObjectExpr := .target tIdx
        let dt : DelayedTriggerSpec := {
          pattern := .or (.becomesUntapped (.sameAs .this)) (.permanentLeaves (.sameAs .this))
          duration := .indefinite
          oneShot := true
          effect := { targets := .none, body := .permanent (.phaseIn tgt) }
        }
        return some {
          ctx := { ctx1 with lastSubject? := some tgt }
          steps := steps.push (none, .permanent (.setTapped tgt false))
            |>.push (none, .permanent (.phaseOut tgt))
            |>.push (none, .installEffect (.applyRule (.whileTapped .this) (.game (.cantPhaseIn { zones := .battlefield, pred := .sameAs (.target tIdx) }))))
            |>.push (none, .installEffect (.createDelayedTrigger dt))
          idx := idx + off + 2
        }

  -- 19. `The Doctor's Childhood Barn`: 5-sentence for-each-opponent target phase out + while face up + delayed phase in on planeswalk
  if sLow == "for each opponent, choose up to one target nonland permanent that opponent controls" ||
      sLow == "for each opponent, untap up to one target nonland permanent that opponent controls" ||
      sLow == "untap up to one target nonland permanent an opponent controls for each opponent" then
    let hasChoose := sLow.startsWith "for each opponent, choose "
    let off := if hasChoose then 2 else 1
    if hEnd : idx + off + 2 < sents.size then
      let untapOk := !hasChoose || lower (cleanClause (sents[idx + 1]'(by omega))) == "untap those permanents"
      let sPhase := lower (cleanClause (sents[idx + off]'(by omega)))
      let sCant := lower (cleanClause (replaceCardNameOutsideQuotes (sents[idx + off + 1]'(by omega)) cardName "this permanent"))
      let sWhen := lower (cleanClause sents[idx + off + 2])
      if untapOk &&
          (sPhase == "they phase out" || sPhase == "each target phases out") &&
          (sCant == "they can't phase in for as long as this permanent remains face up" ||
           sCant == "permanents that is that object can't phase in for as long as this permanent remains face up") &&
          (sWhen == "when a player planeswalks, those permanents phase in" ||
           sWhen == "when a player planeswalks, each target phases in" ||
           sWhen == "whenever a player planeswalks, each target phases in") then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.not (.hasType .land), .controlledBy .opponent])
          count := .upTo 1
          forEach? := some .opponent
        }
        let dt : DelayedTriggerSpec := {
          pattern := .planeswalk
          duration := .indefinite
          oneShot := true
          effect := { targets := .none, body := .permanent (.phaseIn .allTargets) }
        }
        return some {
          ctx := { ctx1 with lastSubject? := some .allTargets }
          steps := steps.push (none, .permanent (.setTapped .allTargets false))
            |>.push (none, .permanent (.phaseOut .allTargets))
            |>.push (none, .installEffect (.applyRule (.whileFaceUp .this) (.game (.cantPhaseIn { zones := .battlefield, pred := .sameAs (.target tIdx) }))))
            |>.push (none, .installEffect (.createDelayedTrigger dt))
          idx := idx + off + 3
        }

  -- 20. `Midnight Crusader Shuttle` mode 2: `"you gain control of a creature of your choice that player controls until end of turn. If you gain control of a creature this way, tap it, and it's attacking that player."`
  if sLow == "you gain control of a creature of your choice that player controls until end of turn" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you gain control of a creature this way, tap it, and it's attacking that player" then
        let lp := ctx.lastPlayer?.getD (.triggerPlayer .actor)
        let (vCh, ctx1) := ctx.allocVar
        let body : Instruction :=
          .bind vCh (.player (.chooseObjects .you (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr lp)])) (.exact (.const 1))))
            (.seq #[
              .installEffect (.applyContinuous .untilEndOfTurn (.stepObjects vCh) (.gainControl .you)),
              .permanent (.setTapped (.stepObjects vCh) true),
              .permanent (.setAttacking (.stepObjects vCh) lp)
            ])
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 21. `Ensnared by the Mara` mode 1 & mode 2
  if sLow == "they exile cards from the top of their library until they exile a nonland card, then you may cast that card without paying its mana cost" then
    let lp := ctx.lastPlayer?.getD (.triggerPlayer .actor)
    let insp : Instruction := .player (.inspectLibrary {
      source := .revealUntil lp (.not (.hasType .land)) (.const 1) true
      action := .moveAll .exile { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true } }
      rest := .leaveInPlace
      chooser := .you
    })
    return some { ctx, steps := steps.push (none, insp), idx := idx + 1 }
  if sLow == "that player exiles the top four cards of their library and this permanent deals damage equal to the total mana value of those exiled cards to that player" then
    let lp := ctx.lastPlayer?.getD (.triggerPlayer .actor)
    let (vEx, ctx1) := ctx.allocVar
    let body : Instruction :=
      .bind vEx (.moveZone (.topOfLibrary lp (.const 4)) .exile .exile {})
        (.damage (.deal .this (.players lp) (.aggregate .sum (.stat .manaValue) (.stepObjects vEx)) {}))
    return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 1 }

  -- 22. `The Master, Gallifrey's End`: `"you may exile it. If you do, choose an opponent with the most life among your opponents. That player faces a villainous choice — ..."`
  if sLow == "you may exile it" || sLow == "you may exile that permanent" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Raw := cleanClause sents[idx + 2]
      if s1 == "if you do, choose an opponent with the most life among your opponents" &&
          (lower s2Raw).startsWith "that player faces a villainous choice — " then
        if let some bodyStr := dropPrefixCI? s2Raw "that player faces a villainous choice — " then
          if let some (m1Str, m2Str) := splitFirstUnquotedCI? bodyStr ", or " then
            let chooserExpr : PlayerExpr := .chosenBy .you (.exact 1) { relation := .opponent, pred := .mostLifeAmongOpponents }
            let (vEx, ctx1) := ctx.allocVar
            let mOpts : EffectParseOpts := {
              opts with
              initLastPlayer? := some chooserExpr
              initLastSubject? := some (.stepObjects vEx)
              initLastActionVar? := some vEx
              initNextVarIdx := ctx1.nextVarIdx
            }
            if let (some e1, some e2) := (recParse m1Str mOpts, recParse m2Str mOpts) then
              let vc : Instruction := .chooseModes {
                minModes := .const 1
                maxModes := .const 1
                modes := #[e1, e2]
                chooseAtResolution := true
                chooser? := some chooserExpr
                isVillainousChoice := true
              }
              let body : Instruction := .optional .you none (.bind vEx (.moveZone .triggerSubject .exile .exile {}) vc) .noop
              return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 23. `Strax, Sontaran Nurse`: `"Choose a player at random. When you do, this permanent fights another target creature that player controls."`
  if sLow == "choose a player at random" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (replaceCardNameOutsideQuotes sents[idx + 1] cardName "this permanent"))
      if s1 == "when you do, this permanent fights another target creature that player controls" then
        let (vP, ctx1) := ctx.allocVar
        let refl : Effect := {
          targets := .single {
            domain := .object .battlefield (.all #[.otherThan .this, .hasType .creature, .controlledBy (.ofExpr (.stepPlayers vP))])
          }
          body := .damage (.fight .this (.target 0) false)
        }
        let body : Instruction := .bind vP (.player (.choose .you (.playerAtRandom .any))) (mkReflexiveWhenYouDo refl)
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 24. `Heaven Sent` Ch III: `"Then if an opponent has 0 or less life, draw seven cards. Otherwise, exile this Saga and you may cast it this turn."`
  if sLow == "then if an opponent has 0 or less life, draw seven cards" ||
      sLow == "if an opponent has 0 or less life, draw seven cards" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (replaceCardNameOutsideQuotes sents[idx + 1] cardName "this permanent"))
      if s1 == "otherwise, exile this saga and you may cast it this turn" ||
          s1 == "otherwise, exile this permanent and you may cast it this turn" ||
          s1 == "otherwise, exile this permanent. you may cast those cards until end of turn" ||
          s1 == "otherwise, exile this permanent. you may cast this permanent until end of turn" then
        let cond : Condition := .cmp .ge (.playerMetric .one (.matching .opponent (.metric .life .le (.const 0)))) (.const 1)
        let onYes : Instruction := .player (.drawCards .you (.const 7))
        let onNo : Instruction := .moveZone .this .exile .exile { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false } }
        return some { ctx, steps := steps.push (none, .ifCond cond onYes onNo), idx := idx + 2 }

  -- 25. `River Song's Diary`: `"choose one of them at random. You may cast it without paying its mana cost."`
  if sLow == "choose one of them at random" || sLow == "choose a card exiled with this permanent at random" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "you may cast it without paying its mana cost" then
        let (vCh, ctx1) := ctx.allocVar
        let body : Instruction :=
          .bind vCh (.player (.chooseObjects .you (.linkedExile .this) (.exact (.const 1)) (atRandom := true)))
            (.stack (.mayCastOrPlay (.stepObjects vCh) { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true }))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 26. `The Eleventh Doctor`: `"you may exile a card from your hand with a number of time counters on it equal to its mana value. If it doesn't have suspend, it gains suspend."`
  if sLow == "you may exile a card from your hand with a number of time counters on it equal to its mana value" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if it doesn't have suspend, it gains suspend" then
        let (vEx, ctx1) := ctx.allocVar
        let body : Instruction :=
          .optional .you none
            (.bind vEx (.moveZone (.inZones .yourHand (.isKind .card)) .exile .exile
                { choice? := some { chooser := .controller, count := .exact (.const 1) } })
              (.seq #[
                .permanent (.modifyCounters (.put .time (.objectStat .manaValue (.stepObjects vEx))) (.stepObjects vEx)),
                .installEffect (.applyContinuous .indefinite (.stepObjects vEx) (.grantKeywords #[.suspend 0 (CostSpec.ofMana .zero)]))
              ])) .noop
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 27. `Truth or Consequences`: 4-sentence secret vote + draw truth votes + random opponent + 3 dmg per consequences vote
  if sLow == "each player secretly votes for truth or consequences, then those votes are revealed" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (replaceCardNameOutsideQuotes sents[idx + 3] cardName "this permanent"))
      if s1 == "you draw cards equal to the number of truth votes" &&
          (s2 == "then choose an opponent at random" || s2 == "choose an opponent at random") &&
          s3 == "this permanent deals 3 damage to that player for each consequences vote" then
        let (vVote, ctx1) := ctx.allocVar
        let (vOpp, ctx2) := ctx1.allocVar
        let body : Instruction :=
          .bind vVote (.player (.secretVoteCount "truth" "consequences"))
            (.seq #[
              .player (.drawCards .you (.stepMetric .optACount vVote)),
              .bind vOpp (.player (.choose .you (.opponentAtRandom .any)))
                (.damage (.deal .this (.players (.stepPlayers vOpp)) (.binary .mul (.const 3) (.stepMetric .optBCount vVote)) {}))
            ])
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 4 }

  -- 28. `The Master, Formed Anew`: `"you may exile a creature you control and put a takeover counter on it"`
  if sLow == "you may exile a creature you control and put a takeover counter on it" then
    let (vEx, ctx1) := ctx.allocVar
    let body : Instruction :=
      .optional .you none
        (.bind vEx (.moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])) .exile .exile
            { choice? := some { chooser := .controller, count := .exact (.const 1) } })
          (.permanent (.modifyCounters (.put .takeover (.const 1)) (.stepObjects vEx)))) .noop
    return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 1 }

  -- 29. `Blink` Ch I, III: `"Choose target creature. Its owner shuffles it into their library, then investigates."`
  if sLow == "choose target creature" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "its owner shuffles it into their library, then investigates" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.hasType .creature) }
        let tgt : ObjectExpr := .target tIdx
        let body : Instruction := .seq #[
          .moveZone tgt (.library .owner .shuffledIn false) .shuffleIntoLibrary {},
          .create (.tokens (.ownerOf tgt) (.const 1) (.predefined .clue #[]) { isInvestigate := true })
        ]
        return some { ctx := { ctx1 with lastSubject? := some tgt }, steps := steps.push (none, body), idx := idx + 2 }

  -- 30. `This Is How It Ends`: `"Target creature's owner shuffles it into their library, then faces a villainous choice — <m1>, or <m2>"`
  if let some vcTail := sl.dropPrefixLow? "target creature's owner shuffles it into their library, then faces a villainous choice — " then
    if let some (m1Str, m2Str) := splitFirstUnquotedCI? vcTail ", or " then
      let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.hasType .creature) }
      let tgt : ObjectExpr := .target tIdx
      let ownerP : PlayerExpr := .ownerOf tgt
      let mOpts : EffectParseOpts := {
        opts with
        initLastPlayer? := some ownerP
        initLastSubject? := some tgt
        initNextVarIdx := ctx1.nextVarIdx
      }
      if let (some e1, some e2) := (recParse m1Str mOpts, recParse m2Str mOpts) then
        let body : Instruction := .seq #[
          .moveZone tgt (.library .owner .shuffledIn false) .shuffleIntoLibrary {},
          .chooseModes {
            minModes := .const 1
            maxModes := .const 1
            modes := #[e1, e2]
            chooseAtResolution := true
            chooser? := some ownerP
            isVillainousChoice := true
          }
        ]
        return some { ctx := { ctx1 with lastSubject? := some tgt, lastPlayer? := some ownerP }, steps := steps.push (none, body), idx := idx + 1 }

  -- 31. `Rose Tyler`: `"put a time counter on it for each suspended card you own and each other permanent you control with a time counter on it"`
  if sLow == "put a time counter on it for each suspended card you own and each other permanent you control with a time counter on it" ||
      sLow == "put a time counter on this permanent for each suspended card you own and each other permanent you control with a time counter on it" then
    let suspCnt : ValueExpr := .aggregate .count .one (.inZones .exile (.all #[.isKind .suspended, .isKind .card, .ownedBy .you]))
    let permCnt : ValueExpr := .aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .controlledBy .you, .counterCount (some .time) .ge (.const 1)]))
    let body : Instruction := .permanent (.modifyCounters (.put .time (.binary .add suspCnt permCnt)) .this)
    return some { ctx, steps := steps.push (none, body), idx := idx + 1 }

  -- 32. `Dalek Intensive Care`: `"exile a non-Dalek creature you control. If you do, create a 3/3 black Dalek artifact creature token with menace. It gains haste until end of turn."`
  if sLow == "exile a non-dalek creature you control" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "if you do, create a 3/3 black dalek artifact creature token with menace" &&
          s2 == "it gains haste until end of turn" then
        let (vEx, ctx1) := ctx.allocVar
        let dalekSub := CardSubtype.ofName "Dalek"
        let dalekSpec : TokenSpec := .custom {
          types := #[.artifact, .creature]
          subtypes := #[dalekSub]
          colors := ColorSet.singleton .black
          power? := some (.const 3)
          toughness? := some (.const 3)
          keywords := #[.simple .menace]
        }
        let body : Instruction :=
          .bind vEx (.moveZone (.inZones .battlefield (.all #[.not (.hasSubtype (.literal dalekSub)), .hasType .creature, .controlledBy .you])) .exile .exile
              { choice? := some { chooser := .controller, count := .exact (.const 1) } })
            (.ifCond (.stepSucceeded vEx) (.create (.tokens .you (.const 1) dalekSpec { grantKeywordsUntilEot := #[.simple .haste] })) .noop)
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 33. `Idris, Soul of the TARDIS`: `"exile another artifact you control until this permanent leaves the battlefield"`
  if sLow == "exile another artifact you control until this permanent leaves the battlefield" ||
      sLow == "exile another artifact you control until this creature leaves the battlefield" then
    let body : Instruction :=
      .moveZone (.inZones .battlefield (.all #[.otherThan .this, .hasType .artifact, .controlledBy .you])) .exile .exile
        { exileUntilSourceLeaves := true, linkToSource := true, choice? := some { chooser := .controller, count := .exact (.const 1) } }
    return some { ctx, steps := steps.push (none, body), idx := idx + 1 }

  -- 34. `Hotel of Fears` Trigger 1 & Chaos
  if sLow == "exile the top card of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "you lose life equal to its mana value" &&
          (s2 == "you may play that card this turn" || s2 == "you may play that card until end of turn") then
        let (vEx, ctx1) := ctx.allocVar
        let body : Instruction :=
          .bind vEx (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile {})
            (.seq #[
              .life (.lose .you (.objectStat .manaValue (.stepObjects vEx))),
              .stack (.mayCastOrPlay (.stepObjects vEx) { duration := .untilEndOfTurn, landsAllowed := true })
            ])
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }
  if sLow == "choose a color" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "put x +1/+1 counters on target creature you control, where x is your devotion to that color" &&
          (s2 == "then sacrifice another creature" || s2 == "sacrifice another creature") then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you])
        }
        let (vCol, ctx2) := ctx1.allocVar
        let devVal : ValueExpr := .manaSymbols ColorSet.empty (.inZones .battlefield (.controlledBy .you)) (some vCol)
        let body : Instruction :=
          .bind vCol (.player (.choose .you .color))
            (.seq #[
              .permanent (.modifyCounters (.put .plusOnePlusOne devVal) (.target tIdx)),
              .moveZone (.inZones .battlefield (.all #[.otherThan (.target tIdx), .hasType .creature, .controlledBy .you])) .graveyard .sacrifice
                { choice? := some { chooser := .controller, count := .exact (.const 1) } }
            ])
        return some { ctx := { ctx2 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, body), idx := idx + 3 }

  -- 35. `Ryan Sinclair`: exile until nonland + free cast if MV <= this.power + rest bottom random
  if sLow == "exile cards from the top of your library until you exile a nonland card" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (replaceCardNameOutsideQuotes (sents[idx + 1]'(by omega)) cardName "this permanent"))
      let s2 := lower (cleanClause sents[idx + 2])
      if (s1 == "you may cast the exiled card without paying its mana cost if it's a spell with mana value less than or equal to this permanent's power" ||
          s1 == "you may cast the exiled card without paying its mana cost if it's a spell with mana value less than or equal to this creature's power") &&
          s2 == "put the exiled cards not cast this way on the bottom of your library in a random order" then
        let (vEx, ctx1) := ctx.allocVar
        let body : Instruction :=
          .bind vEx (.player (.inspectLibrary {
              source := .revealUntil .you (.not (.hasType .land)) (.const 1) true
              action := .none
              rest := .leaveInPlace
              chooser := .you
            }))
            (.seq #[
              .stack (.mayCastOrPlay
                (.filter (.stepObjects vEx) (.all #[.not (.hasType .land), .stat .manaValue .le (.objectStat .power .this) false]))
                { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true }),
              .moveZone (.filter (.stepObjects vEx) (.inZone .exile)) (.library .owner .bottomRandom false) .put {}
            ])
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 36. `The War Games` Ch I: `"Each player creates three tapped 1/1 white Warrior creature tokens. The tokens are goaded for as long as this Saga remains on the battlefield."`
  if sLow == "each player creates three tapped 1/1 white warrior creature tokens" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (replaceCardNameOutsideQuotes sents[idx + 1] cardName "this permanent"))
      if s1 == "the tokens are goaded for as long as this saga remains on the battlefield" ||
          s1 == "the tokens are goaded for as long as this permanent remains on the battlefield" then
        let (vTok, ctx1) := ctx.allocVar
        let warSpec : TokenSpec := .custom {
          types := #[.creature]
          subtypes := #[.warrior]
          colors := ColorSet.singleton .white
          power? := some (.const 1)
          toughness? := some (.const 1)
        }
        let body : Instruction :=
          .bind vTok (.create (.tokens .eachPlayer (.const 3) warSpec { tapped := true }))
            (.installEffect (.applyContinuous (.whileInZone .this .battlefield) (.stepObjects vTok)
              (.applyRule (.combat (.goaded .self)))))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  return none

/-- Multi-sentence idioms for *Wilds of Eldraine* (`WOE`): *Break the Spell*,
*Discerning Financier*, *Become Brutes*, *Lich-Knights' Conquest*, *The End*,
*Back for Seconds*, *Beseech the Mirror*, *Feral Encounter*, and *Thunderous Debut*. -/
@[noinline] private def tryParseWoeMultiSentenceIdiom? (sents : Array String) (sl : LowerSlice)
    (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let idx := st.idx
  let ctx := st.ctx
  let steps := st.steps
  let sLow := sl.low

  -- 1. `Break the Spell`: destroy target enchantment; if a permanent you controlled or a token was destroyed this way, draw a card
  if sLow == "destroy target enchantment" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if a permanent you controlled or a token was destroyed this way, draw a card" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.hasType .enchantment) }
        let (vDest, ctx2) := ctx1.allocVar
        let body : Instruction :=
          .bind vDest (.moveZone (.target tIdx) .graveyard .destroy {})
            (.ifCond (.exists (.filter (.stepObjects vDest) (.any #[.controlledBy .you, .isToken true])))
              (.player (.drawCards .you (.const 1))) .noop)
        return some { ctx := { ctx2 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, body), idx := idx + 2 }

  -- 2. `Discerning Financier`: choose another player; that player gains control of target Treasure you control; you draw a card
  if sLow == "choose another player" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "that player gains control of target treasure you control" &&
          (s2 == "you draw a card" || s2 == "draw a card") then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasSubtype (.literal .treasure), .controlledBy .you])
        }
        let (vP, ctx2) := ctx1.allocVar
        let body : Instruction :=
          .bind vP (.player (.choose .you .opponent))
            (.seq #[
              .installEffect (.applyContinuous .indefinite (.target tIdx) (.gainControl (.stepPlayers vP))),
              .player (.drawCards .you (.const 1))
            ])
        return some { ctx := { ctx2 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, body), idx := idx + 3 }

  -- 3. `Become Brutes`: one or two target creatures each gain haste until end of turn; for each of those creatures, create a Monster Role token attached to it
  if sLow == "one or two target creatures each gain haste until end of turn" ||
      sLow == "one or two target creatures gain haste until end of turn" ||
      sLow == "one or two target creatures gains haste until end of turn" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "for each of those creatures, create a monster role token attached to it" ||
          s1 == "for each of them, create a monster role token attached to it" then
        let (_, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.hasType .creature)
          count := .between 1 2
        }
        let (vLoop, ctx2) := ctx1.allocLoopVar
        let body : Instruction := .seq #[
          .installEffect (.applyContinuous .untilEndOfTurn .allTargets (.grantKeywords #[.simple .haste])),
          .forEach (.eachObject .allTargets) vLoop
            (.create (.tokens .you (.const 1) (.predefined .monsterRole #[]) { attachTo? := some (.stepObjects vLoop) }))
        ]
        return some { ctx := { ctx2 with lastSubject? := some .allTargets }, steps := steps.push (none, body), idx := idx + 2 }

  -- 4. `Lich-Knights' Conquest`: sacrifice any number of artifacts, enchantments, and/or tokens; return that many creature cards from your graveyard to the battlefield
  if sLow == "sacrifice any number of artifacts, enchantments, and/or tokens" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "return that many creature cards from your graveyard to the battlefield" then
        let (vSac, ctx1) := ctx.allocVar
        let sacPool : ObjectExpr := .inZones .battlefield (.all #[
          .any #[.hasType .artifact, .hasType .enchantment, .isToken true],
          .controlledBy .you
        ])
        let sacI : Instruction := .moveZone sacPool .graveyard .sacrifice
          { choice? := some { chooser := .controller, count := .anyNumber } }
        let retPool : ObjectExpr := .inZones .yourGraveyard (.all #[.hasType .creature, .isKind .card])
        let retI : Instruction := .moveZone retPool (.battlefield .controller) .put
          { choice? := some { chooser := .controller, count := .exact (.stepMetric .movedCount vSac) } }
        return some { ctx := ctx1, steps := steps.push (none, .bind vSac sacI retI), idx := idx + 2 }

  -- 5. `The End`: exile target creature or planeswalker; search its controller's GY/hand/library for any number of cards with the same name and exile them; shuffle then draw per card exiled from hand
  if sLow == "exile target creature or planeswalker" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "search its controller's graveyard, hand, and library for any number of cards with the same name as that permanent and exile them" &&
          s2 == "that player shuffles, then draws a card for each card exiled from their hand this way" then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.any #[.hasType .creature, .hasType .planeswalker])
        }
        let (vEx, ctx2) := ctx1.allocVar
        let (vSrch, ctx3) := ctx2.allocVar
        let exI : Instruction := .moveZone (.target tIdx) .exile .exile {}
        let ctrlExpr : PlayerExpr := .controllerOf (.stepObjects vEx)
        let srchI : Instruction := .player (.searchLibrary {
          searcher := .you
          zones := { zones := #[.graveyard, .hand, .library], owner := .ofPlayer ctrlExpr }
          filter := .shares .name (.stepObjects vEx)
          count := .anyNumber
          reveal := false
          dest := .exile
          mods := {}
          shuffle := true
          mandatoryLibrary := true
        })
        let drawI : Instruction := .player (.drawCards ctrlExpr (.stepMetric .movedFromHandCount vSrch))
        let body : Instruction := .bind vEx exI (.bind vSrch srchI drawI)
        return some { ctx := { ctx3 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, body), idx := idx + 3 }

  -- 6. `Back for Seconds`: return up to two target creature cards from your graveyard to your hand; if bargained, may put one with MV <= 4 onto battlefield instead
  if sLow == "return up to two target creature cards from your graveyard to your hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if this spell was bargained, you may put one of those cards with mana value 4 or less onto the battlefield instead of putting it into your hand" then
        let (_, ctx1) := ctx.pushTargetSlot {
          domain := .object .yourGraveyard (.all #[.hasType .creature, .isKind .card])
          count := .upTo 2
        }
        let (vCh, ctx2) := ctx1.allocVar
        let toHandAll : Instruction := .moveZone .allTargets (.hand .controller) .returnToHand {}
        let bargainedBranch : Instruction :=
          .bind vCh (.player (.chooseObjects .you (.filter .allTargets (.stat .manaValue .le (.const 4) false)) (.upTo (.const 1))))
            (.seq #[
              .moveZone (.diff .allTargets (.stepObjects vCh)) (.hand .controller) .returnToHand {},
              .moveZone (.stepObjects vCh) (.battlefield .controller) .put {}
            ])
        let body : Instruction := .ifCond (.castPred (.wasBargained .this)) bargainedBranch toHandAll
        return some { ctx := { ctx2 with lastSubject? := some .allTargets }, steps := steps.push (none, body), idx := idx + 2 }

  -- 7. `Beseech the Mirror`: search library for a card, exile face down, shuffle; if bargained, may cast free now if MV <= 4; put into hand if not cast
  if sLow == "search your library for a card, exile it face down, then shuffle" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "if this spell was bargained, you may cast the exiled card without paying its mana cost if that spell's mana value is 4 or less" &&
          s2 == "put the exiled card into your hand if it wasn't cast this way" then
        let (vSrch, ctx1) := ctx.allocVar
        let srchI : Instruction := .player (.searchLibrary {
          searcher := .you
          zones := .yourLibrary
          filter := .anyObject
          count := .upTo (.const 1)
          reveal := false
          dest := .exile
          mods := { enterFaceDown := true, controllerMayLookAt := true }
          shuffle := true
        })
        let castI : Instruction := .ifCond (.castPred (.wasBargained .this))
          (.stack (.mayCastOrPlay (.stepObjects vSrch) {
            duration := .untilEndOfTurn
            landsAllowed := false
            freeCast := true
            castNow := true
            maxTotalManaValue? := some (.const 4)
          }))
          .noop
        let handI : Instruction := .moveZone (.filter (.stepObjects vSrch) (.inZone .exile)) (.hand .controller) .put {}
        let body : Instruction := .bind vSrch srchI (.seq #[castI, handI])
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 3 }

  -- 8. `Feral Encounter`: look top 5, may exile 1 creature card (castable this turn), rest bottom random + delayed combat-begin bite trigger
  if sLow == "look at the top five cards of your library" then
    if h4 : idx + 4 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      let s4 := lower (cleanClause sents[idx + 4])
      if s1 == "you may exile a creature card from among them" &&
          s2 == "put the rest on the bottom of your library in a random order" &&
          s3 == "you may cast the exiled card this turn" &&
          s4 == "at the beginning of the next combat phase this turn, target creature you control deals damage equal to its power to up to one target creature you don't control" then
        let inspI : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const 5) false
          action := .takeMatching (.all #[.hasType .creature, .isKind .card]) (.upTo (.const 1)) .exile
            { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false } }
          rest := .bottomRandom
          chooser := .you
        })
        let dtI : Instruction := .installEffect (.createDelayedTrigger {
          pattern := .stepEachBeginCombat
          effect := {
            targets := { slots := #[
              { domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you]), count := .exact 1 },
              { domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)]), count := .upTo 1 }
            ] }
            body := .damage (.fight (.target 0) (.target 1) true)
          }
          duration := .untilEndOfTurn
          oneShot := true
        })
        return some { ctx, steps := steps.push (none, .seq #[inspI, dtI]), idx := idx + 5 }

  -- 9. `Thunderous Debut`: look top 20, may reveal up to 2 creature cards; if bargained put onto BF, else into hand; shuffle
  if sLow == "look at the top twenty cards of your library" then
    if h4 : idx + 4 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      let s4 := lower (cleanClause sents[idx + 4])
      if s1 == "you may reveal up to two creature cards from among them" &&
          s2 == "if this spell was bargained, put the revealed cards onto the battlefield" &&
          s3 == "otherwise, put the revealed cards into your hand" &&
          s4 == "then shuffle" then
        let mkInsp (dest : DestZoneSpec) : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const 20) false
          action := .takeMatching (.all #[.hasType .creature, .isKind .card]) (.upTo (.const 2)) dest {} true
          rest := .shuffleIntoLibrary
          chooser := .you
        })
        let body : Instruction := .ifCond (.castPred (.wasBargained .this))
          (mkInsp (.battlefield .controller))
          (mkInsp (.hand .controller))
        return some { ctx, steps := steps.push (none, body), idx := idx + 5 }

  -- 10. `Agatha's Soul Cauldron`: exile target card from a graveyard (linked); when a creature card is exiled this way, put a +1/+1 counter on target creature you control
  if sLow == "exile target card from a graveyard" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "when a creature card is exiled this way, put a +1/+1 counter on target creature you control" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .anyGraveyard (.isKind .card) }
        let (vEx, ctx2) := ctx1.allocVar
        let exI : Instruction := .moveZone (.target tIdx) .exile .exile { linkToSource := true }
        let reflEff : Effect := {
          targets := { slots := #[{ domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you]) }] }
          body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) (.target 0))
        }
        let body : Instruction := .bind vEx exI
          (.ifCond (.exists (.filter (.stepObjects vEx) (.hasType .creature))) (mkReflexiveWhenYouDo reflEff) .noop)
        return some { ctx := { ctx2 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, body), idx := idx + 2 }

  -- 11. `Beluna Grandsquall // Seek Thrills`: mill 7; put ALL cards that have an Adventure from among the milled cards into your hand
  if sLow == "mill seven cards" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "then put all cards that have an adventure from among the milled cards into your hand" ||
          s1 == "put all cards that have an adventure from among the milled cards into your hand" then
        let (vMill, ctx1) := ctx.allocVar
        let body : Instruction := .bind vMill (.moveZone (.topOfLibrary .you (.const 7)) .graveyard .mill {})
          (.moveZone (.filter (.stepObjects vMill) .hasAdventure) (.hand .controller) .put {})
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 12. `Curse of the Werefox`: create Monster Role attached to target creature you control; when you do, that creature (outerTarget 0) fights up to 1 target creature you don't control
  if sLow == "create a monster role token attached to target creature you control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "when you do, that creature fights up to one target creature you don't control" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you]) }
        let (vTok, ctx2) := ctx1.allocVar
        let tokI : Instruction := .create (.tokens .you (.const 1) (.predefined .monsterRole #[]) { attachTo? := some (.target tIdx) })
        let reflEff : Effect := {
          targets := { slots := #[{ domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)]), count := .upTo 1 }] }
          body := .damage (.fight (.outerTarget tIdx) (.target 0) false)
        }
        let body : Instruction := .bind vTok tokI (.ifCond (.stepSucceeded vTok) (mkReflexiveWhenYouDo reflEff) .noop)
        return some { ctx := { ctx2 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, body), idx := idx + 2 }

  -- 13. `Farsight Ritual`: look top 4 (8 if bargained); put 2 into hand, rest bottom random
  if sLow == "look at the top four cards of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "if this spell was bargained, look at the top eight cards of your library instead" &&
          s2 == "put two of them into your hand and the rest on the bottom of your library in a random order" then
        let mkInsp (n : Int) : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const n) false
          action := .takeMatching .anyObject (.exact (.const 2)) (.hand .controller) {} false
          rest := .bottomRandom
          chooser := .you
        })
        let body : Instruction := .ifCond (.castPred (.wasBargained .this)) (mkInsp 8) (mkInsp 4)
        return some { ctx, steps := steps.push (none, body), idx := idx + 3 }

  -- 14. `Rowan's Grim Search`: if bargained, look top 4, put up to 2 on top in any order and rest into graveyard
  if sLow == "if this spell was bargained, look at the top four cards of your library, then put up to two of them back on top of your library in any order and the rest into your graveyard" then
    let inspI : Instruction := .player (.inspectLibrary {
      source := .topCards .you (.const 4) false
      action := .takeMatching .anyObject (.upTo (.const 2)) (.library .controller .top false) {} false
      rest := .graveyard
      chooser := .you
    })
    return some { ctx, steps := steps.push (none, .ifCond (.castPred (.wasBargained .this)) inspI .noop), idx := idx + 1 }

  -- 15. `Yenna, Redtooth Regent`: choose target enchantment you control not sharing a name with another permanent you control; copy nonlegendary; if the created token is an Aura, untap self and scry 2
  if sLow == "choose target enchantment you control that doesn't have the same name as another permanent you control" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (replaceCardNameOutsideQuotes sents[idx + 2] ctx.cardName "this permanent"))
      if s1 == "create a token that's a copy of it, except it isn't legendary" &&
          (s2 == "if the token is an aura, untap this permanent, then scry 2" ||
           s2 == "if the token is an aura, untap this creature, then scry 2") then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[
            .hasType .enchantment,
            .controlledBy .you,
            .not (.shares .name (.inZones .battlefield (.all #[.otherThan .candidate, .controlledBy .you])))
          ])
        }
        let (vTok, ctx2) := ctx1.allocVar
        let tokI : Instruction := .create (.tokens .you (.const 1) (.copyOf (.target tIdx) #[.removeSupertype .legendary]) {})
        let auraBranch : Instruction := .ifCond (.exists (.filter (.stepObjects vTok) (.hasSubtype (.literal .aura))))
          (.seq #[.permanent (.setTapped .this false), .player (.scry .you (.const 2))]) .noop
        return some { ctx := { ctx2 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, .bind vTok tokI auraBranch), idx := idx + 3 }

  -- 16. `Faerie Slumber Party`: return all creatures to owners' hands; for each opponent who controlled a creature returned this way, create two 1/1 blue Faerie tokens with flying and "can block only creatures with flying"
  if sLow == "return all creatures to their owners' hands" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1.startsWith "for each opponent who controlled a creature returned this way, you create two 1/1 blue faerie creature tokens with flying and " then
        let (vRet, ctx1) := ctx.allocVar
        let (vOpp, ctx2) := ctx1.allocLoopVar
        let retI : Instruction := .moveZone (.inZones .battlefield (.hasType .creature)) (.hand .owner) .returnToHand {}
        let faerieSpec : TokenSpec := .custom {
          types := #[.creature]
          subtypes := #[.faerie]
          colors := ColorSet.singleton .blue
          power? := some (.const 1)
          toughness? := some (.const 1)
          keywords := #[.simple .flying]
          abilities := #[.static (.ruleModifying none (.combat (.cantBlockMatching (.sameAs .this) (.not (.hasKeyword (.simple .flying))))))]
        }
        let tokLoop : Instruction := .forEach (.eachPlayer .opponent) vOpp
          (.ifCond (.exists (.filter (.stepObjects vRet) (.controlledBy (.ofExpr (.stepPlayers vOpp)))))
            (.create (.tokens .you (.const 2) faerieSpec {})) .noop)
        return some { ctx := ctx2, steps := steps.push (none, .bind vRet retI tokLoop), idx := idx + 2 }

  return none

/-- WOC (Wilds of Eldraine Commander) multi-sentence idioms (`Court of Ardenvale`,
`Court of Vantress`, `Liberated Livestock`, `Retether`). -/
@[noinline] private def tryParseWocMultiSentenceIdiom? (sents : Array String) (sl : LowerSlice)
    (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let { ctx, steps, idx } := st
  let sLow := sl.low

  -- 1. `Court of Ardenvale`: return target permanent card with MV <= 3 from your graveyard to hand (or to battlefield if monarch)
  if sLow == "return target permanent card with mana value 3 or less from your graveyard to your hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "if you're the monarch, return that permanent card to the battlefield instead" then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .yourGraveyard
            (ObjectPred.andAll (rankObjectPreds #[.isKind .permanentCard, .stat .manaValue .le (.const 3) false]))
        }
        let body : Instruction := .ifCond (.playerPred .you .isMonarch)
          (.moveZone (.target tIdx) (.battlefield .controller) .put {})
          (.moveZone (.target tIdx) (.hand .controller) .returnToHand {})
        return some { ctx := { ctx1 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, body), idx := idx + 2 }

  -- 2. `Court of Vantress`: choose up to one other target enchantment or artifact; monarch -> copy token, else -> self becomes copy keeping this ability
  if sLow == "choose up to one other target enchantment or artifact" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (replaceCardNameOutsideQuotes (sents[idx + 2]'(by omega)) ctx.cardName "this enchantment"))
      if s1 == "if you're the monarch, you may create a token that's a copy of it" &&
          (s2 == "if you're not the monarch, you may have this enchantment become a copy of it, except it has this ability" ||
           s2 == "if you're not the monarch, you may have this permanent become a copy of it, except it has this ability") then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield
            (ObjectPred.andAll (rankObjectPreds #[.otherThan .this, .any #[.hasType .artifact, .hasType .enchantment]]))
          count := .upTo 1
        }
        let body : Instruction := .ifCond (.exists (.target tIdx))
          (.ifCond (.playerPred .you .isMonarch)
            (.optional .you none (.create (.tokens .you (.const 1) (.copyOf (.target tIdx) #[]) {})) .noop)
            (.optional .you none (.installEffect (.applyContinuous .indefinite .this (.becomeCopyOf (.target tIdx) #[.keepSelfAbility]))) .noop))
          .noop
        return some { ctx := { ctx1 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, body), idx := idx + 3 }

  -- 3. `Liberated Livestock`: create 1/1 white Cat (lifelink), 1/1 white Bird (flying), 2/4 white Ox; for each of those tokens, may put Aura from hand/graveyard attached to it
  if sLow == "create a 1/1 white cat creature token with lifelink, a 1/1 white bird creature token with flying, and a 2/4 white ox creature token" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "for each of those tokens, you may put an aura card from your hand and/or graveyard onto the battlefield attached to it" ||
          s1 == "for each of those objects, you may put an aura card from your hand or graveyard onto the battlefield under your control attached to it" ||
          s1 == "for each of those objects, you may put an aura card from your hand or your graveyard onto the battlefield under your control attached to it" then
        let catTok : TokenSpec := .custom {
          types := #[.creature], subtypes := #[.cat], colors := ColorSet.singleton .white,
          power? := some (.const 1), toughness? := some (.const 1), keywords := #[.simple .lifelink]
        }
        let birdTok : TokenSpec := .custom {
          types := #[.creature], subtypes := #[.bird], colors := ColorSet.singleton .white,
          power? := some (.const 1), toughness? := some (.const 1), keywords := #[.simple .flying]
        }
        let oxTok : TokenSpec := .custom {
          types := #[.creature], subtypes := #[.ox], colors := ColorSet.singleton .white,
          power? := some (.const 2), toughness? := some (.const 4)
        }
        let (vTok, ctx1) := ctx.allocVar
        let (vEach, ctx2) := ctx1.allocLoopVar
        let createI : Instruction := .create (.multiTokens .you #[.const 1, .const 1, .const 1] #[catTok, birdTok, oxTok] {})
        let auraExpr : ObjectExpr :=
          .inZones { zones := #[.hand, .graveyard], owner := .ofPlayer .you }
            (ObjectPred.andAll (rankObjectPreds #[.hasSubtype (.literal .aura), .isKind .card]))
        let attachLoop : Instruction :=
          .forEach (.eachObject (.stepObjects vTok)) vEach
            (.optional .you none
              (.moveZone auraExpr (.battlefield .controller) .put
                { attachTo? := some (.stepObjects vEach), choice? := some { count := .exact (.const 1) } })
              .noop)
        return some { ctx := ctx2, steps := steps.push (none, .bind vTok createI attachLoop), idx := idx + 2 }

  -- 4. `Retether`: return each Aura card from your graveyard to the battlefield; only creatures can be enchanted this way
  if sLow == "return each aura card from your graveyard to the battlefield" ||
      sLow == "return each aura card from your graveyard to the battlefield under your control" ||
      sLow == "return each aura card from your graveyard onto the battlefield under your control" ||
      sLow == "return aura card in your graveyard onto the battlefield under your control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "only creatures can be enchanted this way" then
        let auraExpr : ObjectExpr :=
          .inZones .yourGraveyard (ObjectPred.andAll (rankObjectPreds #[.hasSubtype (.literal .aura), .isKind .card]))
        let retI : Instruction := .moveZone auraExpr (.battlefield .controller) .put { onlyEnchantCreatures := true }
        return some { ctx, steps := steps.push (none, retI), idx := idx + 2 }

  return none

/-- CMM (Commander Masters) multi-sentence idioms (`Custodi Squire`, `Minds Aglow`,
`Guff Rewrites History`, `Demonlord Belzenlok`, `Faerie Artisans`). -/
@[noinline] private def tryParseCmmMultiSentenceIdiom? (cardName : String) (sents : Array String)
    (sl : LowerSlice) (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let { ctx, steps, idx } := st
  let sLow := sl.low

  -- 1. `Custodi Squire`: Will of the council — vote for an artifact, creature, or enchantment card in your graveyard; return most votes to hand
  if sLow == "starting with you, each player votes for an artifact, creature, or enchantment card in your graveyard" ||
      sLow == "starting with you, each player votes for an artifact, creature, or enchantment in your graveyard" ||
      sLow == "starting with you, each player votes for a artifact, creature, or enchantment card in your graveyard" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "return each card with the most votes or tied for most votes to your hand" ||
          s1 == "return each card with the most votes or tied for most votes into your hand" then
        let pred : ObjectPred := .any #[.hasType .artifact, .hasType .creature, .hasType .enchantment]
        let body : Instruction := .player (.willOfTheCouncilExile pred false false false .yourGraveyard (some (.hand .controller)))
        return some { ctx, steps := steps.push (none, body), idx := idx + 2 }

  -- 2. `Minds Aglow`: Join forces — pay any amount of mana; each player draws X cards
  if sLow == "starting with you, each player may pay any amount of mana" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "each player draws x cards, where x is the total amount of mana paid this way" then
        return some { ctx, steps := steps.push (none, .player .joinForcesPayMana), idx := idx + 2 }

  -- 3. `Guff Rewrites History`:
  --    (a) For each player, choose target nonenchantment, nonland permanent that player controls; owners shuffle into libraries
  if sLow == "for each player, choose target nonenchantment, nonland permanent that player controls" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "those permanents' owners shuffle them into their libraries" then
        let (_, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (ObjectPred.andAll (rankObjectPreds #[
            .not (.hasType .enchantment), .not (.hasType .land), .controlledBy .thatPlayer
          ]))
          count := .exact 1
          forEach? := some .any
        }
        let shufI : Instruction := .moveZone .allTargets (.library .owner .top) .put { shuffleAfter := true }
        return some { ctx := { ctx1 with lastSubject? := some .allTargets }, steps := steps.push (none, shufI), idx := idx + 2 }
  --    (b) Each player who controlled one of those permanents exiles until nonland, rest bottom random, may cast free
  if sLow == "each player who controlled one of those permanents exiles cards from the top of their library until they exile a nonland card, then puts the rest on the bottom of their library in a random order" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "each player may cast the nonland card they exiled without paying its mana cost" then
        return some { ctx, steps := steps.push (none, .player (.eachExileUntilNonlandAndCast (.controllerOf .allTargets))), idx := idx + 2 }

  -- 4. `Demonlord Belzenlok`: exile until nonland -> hand; if MV >= 4 repeat; deal 1 damage per card put into hand this way
  let mkBelzenlok (ctx0 : DiscourseCtx) (steps0 : Array (Option VarId × Instruction)) (newIdx : Nat) : EffectLoopState :=
    let (vLoop, ctx1) := ctx0.allocVar
    let (vStep, ctx2) := ctx1.allocVar
    let inspectI : Instruction := .player (.inspectLibrary {
      source := .revealUntil .you (.not (.hasType .land)) (.const 1) true
      action := .moveAll (.hand .controller) {}
      rest := .leaveInPlace
    })
    let repI : Instruction := .repeatWhile
      (.exists (.filter (.stepObjects vStep) (.stat .manaValue .ge (.const 4))))
      vStep inspectI false
    let dmgI : Instruction := .damage (.deal .this (.players .you) (.aggregate .count .one (.stepObjects vLoop)) {})
    { ctx := ctx2, steps := steps0.push (some vLoop, repI) |>.push (none, dmgI), idx := newIdx }
  if sLow == "exile cards from the top of your library until you exile a nonland card, then put that card into your hand" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (replaceCardNameOutsideQuotes (sents[idx + 2]'(by omega)) cardName "this permanent"))
      if s1 == "if the card's mana value is 4 or greater, repeat this process" &&
          s2 == "this permanent deals 1 damage to you for each card put into your hand this way" then
        return some (mkBelzenlok ctx steps (idx + 3))
  if sLow == "exile cards from the top of your library until you exile a nonland card" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (replaceCardNameOutsideQuotes (sents[idx + 3]'(by omega)) cardName "this permanent"))
      if (s1 == "put all of them into your hand" || s1 == "put those cards into your hand") &&
          (s2.startsWith "if " && s2.contains "mana value 4 or greater" && s2.endsWith ", repeat this process") &&
          ((s3.startsWith "this permanent deals the number of " && s3.endsWith " damage to you") ||
           s3 == "this permanent deals 1 damage to you for each card put into your hand this way") then
        return some (mkBelzenlok ctx steps (idx + 4))

  -- 5. `Faerie Artisans`: create artifact copy token linked to source, then exile all other tokens created with this creature
  if sLow == "create a token that's a copy of that creature except it's an artifact in addition to its other types" ||
      sLow == "create a token that's a copy of that object, except it's an artifact in addition to its other types (linked to this permanent)" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (replaceCardNameOutsideQuotes (sents[idx + 1]'(by omega)) cardName "this permanent"))
      if s1 == "then exile all other tokens created with this creature" ||
          s1 == "then exile all other tokens created with this permanent" ||
          s1 == "exile all other tokens created with this creature" ||
          s1 == "exile all other tokens created with this permanent" ||
          s1 == "exile objects linked with this permanent other than those objects" then
        let (vTok, ctx1) := ctx.allocVar
        let tokI : Instruction := .create (.tokens .you (.const 1) (.copyOf .triggerSubject #[.addTypes #[.artifact]]) { linkCreatedToSource := true })
        let exI : Instruction := .moveZone (.diff (.linkedObjects .this) (.stepObjects vTok)) .exile .exile {}
        return some { ctx := ctx1, steps := steps.push (some vTok, tokI) |>.push (none, exI), idx := idx + 2 }

  -- 6. `Jace, Mirror Mage` (0): draw a card and reveal it (CR 121.6c); remove loyalty counters equal to its mana value from this permanent
  if sLow == "draw a card and reveal it" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (replaceCardNameOutsideQuotes (sents[idx + 1]'(by omega)) cardName "this permanent"))
      if s1 == "remove a number of loyalty counters equal to that card's mana value from this permanent" ||
          s1 == "remove a number of loyalty counters equal to that card's mana value from this planeswalker" then
        let (vDraw, ctx1) := ctx.allocVar
        let drawI : Instruction := .player (.drawCards .you (.const 1) false true)
        let remI : Instruction := .permanent (.modifyCounters (.remove (some .loyalty) (.exact (.objectStat .manaValue (.stepObjects vDraw)))) .this)
        return some {
          ctx := { ctx1 with lastSubject? := some (.stepObjects vDraw) }
          steps := steps.push (some vDraw, drawI) |>.push (none, remI)
          idx := idx + 2
        }
      -- `Fa'adiyah Seer`: draw a card and reveal it; if it isn't a land card, discard it (CR 121.6c)
      if s1 == "if it isn't a land card, discard it" || s1 == "if it is not a land card, discard it" then
        let (vDraw, ctx1) := ctx.allocVar
        let drawI : Instruction := .player (.drawCards .you (.const 1) false true)
        let discI : Instruction :=
          .ifCond (.exists (.filter (.stepObjects vDraw) (.not (.hasType .land))))
            (.moveZone (.filter (.stepObjects vDraw) (.inZone .hand)) .graveyard .discard {}) .noop
        return some {
          ctx := { ctx1 with lastSubject? := some (.stepObjects vDraw) }
          steps := steps.push (some vDraw, drawI) |>.push (none, discI)
          idx := idx + 2
        }

  -- 7. `Yennett, Cryptic Sovereign`: reveal top card; may cast free if MV is odd; if you don't, draw a card
  if sLow == "reveal the top card of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if (s1 == "you may cast it without paying its mana cost if its mana value is odd" ||
          s1 == "you may cast those objects now without paying their mana costs if its mana value is odd" ||
          s1 == "you may cast those cards now without paying their mana costs if its mana value is odd") &&
          (s2 == "if you don't cast it, draw a card" || s2 == "if you don't, draw a card" ||
           s2 == "if not (you do), draw a card") then
        let (vRev, ctx1) := ctx.allocVar
        let (vCast, ctx2) := ctx1.allocVar
        let revI : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const 1) true
          action := .none
          rest := .leaveInPlace
        })
        let castI : Instruction := .stack (.mayCastOrPlay (.stepObjects vRev) {
          duration := .untilEndOfTurn
          landsAllowed := false
          freeCast := true
          castNow := true
          filter? := some (.statParity .manaValue .odd)
        })
        let drawI : Instruction := .ifCond (.not (.stepSucceeded vCast)) (.player (.drawCards .you (.const 1))) .noop
        return some {
          ctx := ctx2
          steps := steps.push (some vRev, revI) |>.push (some vCast, castI) |>.push (none, drawI)
          idx := idx + 3
        }

  return none

/-- MAT-era multi-sentence idioms (`Rebuild the City`, `Cosmic Rebirth`, `Vesuvan Drifter`,
`Arni Metalbrow`, `Kiora, Sovereign of the Deep`). -/
@[noinline] private def tryParseMocMultiSentenceIdiom?
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let idx := st.idx
  let ctx := st.ctx
  let steps := st.steps
  let sLow := sl.low

  -- 1. `Aid from the Cowl`
  if sLow == "reveal the top card of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "if it's a permanent card, you may put it onto the battlefield" &&
          s2 == "otherwise, you may put it on the bottom of your library" then
        let (vRev, ctx1) := ctx.allocVar
        let revI : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const 1) true
          action := .none
          rest := .leaveInPlace
          chooser := .you
        })
        let optBot : Instruction := .optional .you none
          (.moveZone (.stepObjects vRev) (.library .owner .bottom false) .put {}) .noop 1
        let contI : Instruction := .ifCond (.exists (.stepObjects vRev))
          (.ifCond (.exists (.filter (.stepObjects vRev) (.isKind .permanentCard)))
            (.optional .you none (.moveZone (.stepObjects vRev) (.battlefield .controller) .put {}) optBot 1)
            optBot)
          .noop
        return some { ctx := ctx1, steps := steps.push (none, .bind vRev revI contI), idx := idx + 3 }

  -- 2. `Chant of Vitu-Ghazi`
  if sLow == "prevent all damage that would be dealt by creatures this turn" ||
      sLow == "prevent all damage that would be dealt by creatures" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "you gain life equal to the damage prevented this way" ||
          s1 == "you gain life equal to the damage prevented this way until end of turn" then
        return some {
          ctx
          steps := steps.push (none, .installEffect (.applyReplacement .untilEndOfTurn
            (.preventDamageFrom (.hasType .creature) false true)))
          idx := idx + 2
        }

  -- 3. `Rashmi and Ragavan`
  if sLow == "exile the top card of target opponent's library and create a treasure token" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if (s1 == "then you may cast the exiled card without paying its mana cost if it's a spell with mana value less than the number of artifacts you control" ||
          s1 == "you may cast the exiled card without paying its mana cost if it's a spell with mana value less than the number of artifacts you control") &&
          s2 == "if you don't cast it this way, you may cast it this turn" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
        let (vEx, ctx2) := ctx1.allocVar
        let artCnt : ValueExpr := .aggregate .count .one
          (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you]))
        let body : Instruction := .bind vEx
          (.moveZone (.topOfLibrary (.target tIdx) (.const 1)) .exile .exile {})
          (.seq #[
            .create (.tokens .you (.const 1) (.predefined .treasure #[]) {}),
            .stack (.mayCastOrPlay
              (.filter (.stepObjects vEx) (.all #[.not (.hasType .land), .stat .manaValue .lt artCnt false]))
              { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true }),
            .stack (.mayCastOrPlay
              (.filter (.stepObjects vEx) (.inZone .exile))
              { duration := .untilEndOfTurn, landsAllowed := false })
          ])
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 3 }

  -- 4. `Replicating Ring`
  if sLow == "put a night counter on this artifact" || sLow == "put a night counter on this permanent" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1.startsWith "then if it has eight or more night counters on it, remove all of them and create eight colorless snow artifact tokens named replicated ring" then
        let repRingTok : TokenSpec := .custom {
          name? := some "Replicated Ring"
          supertypes := #[.snow]
          types := #[.artifact]
          abilities := #[.activated {
            cost := CostSpec.ofItem .tapSelf
            effect := { body := .player (.addMana .you { spec := .oneOf .anyColor (.const 1) }) }
          }]
        }
        let putStep : Instruction := .permanent (.modifyCounters (.put .night (.const 1) false) .this none)
        let condStep : Instruction := .ifCond (.cmp .ge (.counterCount (some .night) .this) (.const 8))
          (.seq #[
            .permanent (.modifyCounters (.remove (some .night) (.exact (.const 0)) true 0) .this none),
            .create (.tokens .you (.const 8) repRingTok {})
          ])
          .noop
        return some { ctx, steps := steps.push (none, putStep) |>.push (none, condStep), idx := idx + 2 }

  -- 5. `Rise and Shine`
  if sLow == "target noncreature artifact you control becomes a 0/0 artifact creature" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "put four +1/+1 counters on each artifact that became a creature this way" then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.not (.hasType .creature), .hasType .artifact, .controlledBy .you])
        }
        let (vAnim, ctx2) := ctx1.allocVar
        let animI : Instruction := .installEffect (.applyContinuous .indefinite (.target tIdx)
          (.all #[
            .modifyTypes { mode := .set, types := #[.artifact, .creature] },
            .setBasePT (some (.const 0)) (some (.const 0))
          ]))
        let ctrI : Instruction := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 4) false) (.stepObjects vAnim) none)
        return some { ctx := { ctx2 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, .bind vAnim animI ctrI), idx := idx + 2 }

  -- 6. `Chaotic Aether`
  if sLow == "each blank roll of the planar die is a {chaos} roll until a player planeswalks away from a plane" then
    return some {
      ctx
      steps := steps.push (none, .installEffect (.applyRule .untilPlaneswalkAwayFromPlane (.game .blankPlanarDieIsChaos)))
      idx := idx + 1
    }

  -- 7. `Enigma Ridges`
  if sLow == "each player who controls fewer lands than the player who controls the most lands searches their library for a number of basic land cards less than or equal to the difference, reveals them, puts them into their hand, then shuffles" then
    let (vP, ctx1) := ctx.allocVar
    let diffExpr : ValueExpr := .binary .sub
      (.maxControlled .any (.hasType .land))
      (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .land, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers vP) }])))
    let searchI : Instruction := .forEach
      (.eachPlayer { relation := .anyPlayer, pred := .not (.controlsMost (.hasType .land)) } false) vP
      (.player (.searchLibrary {
        searcher := .stepPlayers vP
        zones := { zones := #[.library], owner := .ofPlayer (.stepPlayers vP) }
        filter := .all #[.hasSupertype .basic, .hasType .land, .isKind .card]
        count := .upTo diffExpr
        dest := .hand .owner
        reveal := true
        shuffle := true
      }))
    return some { ctx := ctx1, steps := steps.push (none, searchI), idx := idx + 1 }

  -- 8. `Glimmervoid Basin`
  if sLow == "that player copies that spell for each other spell, permanent, card not on the battlefield, and/or player the spell could target" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "each copy targets a different one of them" then
        return some {
          ctx
          steps := steps.push (none, .stack (.copyStackObject .triggerSubject (.const 1) false
            (some (.triggerPlayer .actor)) false false none none false #[] none true))
          idx := idx + 2
        }
  if sLow == "choose target creature" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "each player except that creature's controller creates a token that's a copy of that creature" then
        let (t0, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.hasType .creature) }
        let otherPlayers : PlayerExpr := .matching .anyPlayer (.not (.matchesExpr (.controllerOf (.target t0))))
        return some {
          ctx := { ctx1 with lastSubject? := some (.target t0) }
          steps := steps.push (none, .create (.tokens otherPlayers (.const 1) (.copyOf (.target t0) #[]) {}))
          idx := idx + 2
        }

  -- 8b. `Inys Haen`
  if sLow == "each player returns all land cards from their graveyard to the battlefield tapped" then
    return some {
      ctx
      steps := steps.push (none, .moveZone
        (.inZones { zones := #[.graveyard], owner := .any } (.all #[.hasType .land, .isKind .card]))
        (.battlefield .owner) .put { tapped := true })
      idx := idx + 1
    }

  -- 9. `Ketria`
  if sLow == "exile cards from the top of your library until you exile a nonland permanent card" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "put that card onto the battlefield or into your hand" then
        let (vEx, ctx1) := ctx.allocVar
        let matchPred : ObjectPred := .all #[.not (.hasType .land), .isKind .permanentCard]
        let exI : Instruction := .player (.inspectLibrary {
          source := .revealUntil .you matchPred (.const 1) true
          action := .none
          rest := .leaveInPlace
          chooser := .you
        })
        let matched : ObjectExpr := .filter (.stepObjects vEx) matchPred
        let contI : Instruction := .ifCond (.exists matched)
          (.optional .you none
            (.moveZone matched (.battlefield .controller) .put {})
            (.moveZone matched (.hand .controller) .put {}) 1)
          .noop
        return some { ctx := ctx1, steps := steps.push (none, .bind vEx exI contI), idx := idx + 2 }

  -- 10. `Norn's Seedcore`, `The Fertile Lands of Saulvinia`, `Spatial Merging`
  if sLow == "reveal cards from the top of your planar deck until you reveal a plane card" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "planeswalk to it, except don't planeswalk away from any plane" &&
          s2 == "put the rest of the revealed cards on the bottom of your planar deck in any order" then
        return some { ctx, steps := steps.push (none, .player (.planeswalkRevealPlanes 1 true false)), idx := idx + 3 }
      if s1 == "chaos ensues on that plane" &&
          (s2 == "then put all cards revealed this way on the bottom of your planar deck in any order" ||
           s2 == "put all cards revealed this way on the bottom of your planar deck in any order") then
        return some { ctx, steps := steps.push (none, .player (.planeswalkRevealPlanes 1 false true)), idx := idx + 3 }
  if sLow == "reveal cards from the top of your planar deck until you reveal two plane cards" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "simultaneously planeswalk to both of them" &&
          s2 == "put all other cards revealed this way on the bottom of your planar deck in any order" then
        return some { ctx, steps := steps.push (none, .player (.planeswalkRevealPlanes 2 false false)), idx := idx + 3 }

  -- 11. `Nyx`
  if sLow == "choose a color" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "add an amount of mana of that color equal to your devotion to that color" then
        let (vCol, ctx1) := ctx.allocVar
        let devVal : ValueExpr := .manaSymbols ColorSet.empty (.inZones .battlefield (.controlledBy .you)) (some vCol)
        let body : Instruction := .bind vCol (.player (.choose .you .color))
          (.player (.addMana .you { spec := .oneOf (.chosenColorFromStep vCol) devVal }))
        return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 2 }

  -- 12. `Reality Shaping`
  if sLow == "starting with you, each player may put a permanent card from their hand onto the battlefield" then
    let (vP, ctx1) := ctx.allocVar
    let body : Instruction := .forEach (.eachPlayer .any false) vP
      (.optional (.stepPlayers vP) none
        (.moveZone (.inZones { zones := #[.hand], owner := .ofPlayer (.stepPlayers vP) } (.isKind .permanentCard))
          (.battlefield (.player (.stepPlayers vP))) .put
          { choice? := some { chooser := .player (.stepPlayers vP), count := .exact (.const 1) } })
        .noop 1)
    return some { ctx := ctx1, steps := steps.push (none, body), idx := idx + 1 }

  -- 13. `The Great Aerie`
  if sLow == "choose up to one target creature you control and up to one target creature an opponent controls" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "each of those creatures deals damage equal to its toughness to the other" then
        let (t0, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you])
          count := .upTo 1
        }
        let (t1, ctx2) := ctx1.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .opponent])
          count := .upTo 1
        }
        return some {
          ctx := ctx2
          steps := steps.push (none, .damage (.fight (.target t0) (.target t1) false true))
          idx := idx + 2
        }

  -- 14. `The Pit`
  if sLow.startsWith "each player creates their choice of a 3/3 white angel creature token with flying or a 6/6 black demon creature token with flying" then
    let angelTok : TokenSpec := .custom {
      types := #[.creature]
      subtypes := #[.angel]
      colors := { white := true }
      power? := some (.const 3)
      toughness? := some (.const 3)
      keywords := #[.simple .flying]
      abilities := #[]
    }
    let demonUpkeep : TriggeredAbility := {
      word := .at
      pattern := TriggerPattern.stepYourUpkeep
      effect := {
        body := .unlessPays .you
          (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .hasType .creature]))))
          (.damage (.deal .this (.players .you) (.const 6)))
      }
    }
    let demonTok : TokenSpec := .custom {
      types := #[.creature]
      subtypes := #[.demon]
      colors := { black := true }
      power? := some (.const 6)
      toughness? := some (.const 6)
      keywords := #[.simple .flying, .simple .trample]
      abilities := #[.triggered demonUpkeep]
    }
    return some { ctx, steps := steps.push (none, .create (.eachPlayerChoosesToken angelTok demonTok)), idx := idx + 1 }

  -- 15. `The Western Cloud`
  if sLow == "create three tapped treasure tokens" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "they each deal 1 damage to each creature and each planeswalker" then
        let (vTok, ctx1) := ctx.allocVar
        let (vOne, ctx2) := ctx1.allocVar
        let body : Instruction := .bind vTok
          (.create (.tokens .you (.const 3) (.predefined .treasure #[]) { tapped := true }))
          (.forEach (.eachObject (.stepObjects vTok)) vOne
            (.damage (.deal (.stepObjects vOne)
              (.objects (.inZones .battlefield (.any #[.hasType .creature, .hasType .planeswalker])))
              (.const 1))))
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 2 }

  -- 16. `The Wilds`
  if sLow == "each opponent may sacrifice a creature" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "if they do, you create a food token" &&
          s2 == "you create two food tokens instead if the sacrificed creature's toughness was 4 or greater" then
        let (vOpp, ctx1) := ctx.allocVar
        let (vSac, ctx2) := ctx1.allocVar
        let sacStep : Instruction := .moveZone
          (.inZones .battlefield (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers vOpp) }]))
          .graveyard .sacrifice
          { choice? := some { chooser := .player (.stepPlayers vOpp), count := .exact (.const 1), filter? := some (.hasType .creature) } }
        let foodStep : Instruction := .ifCond (.stepSucceeded vSac)
          (.ifCond (.cmp .ge (.objectStat .toughness (.stepObjects vSac)) (.const 4))
            (.create (.tokens .you (.const 2) (.predefined .food #[]) {}))
            (.create (.tokens .you (.const 1) (.predefined .food #[]) {})))
          .noop
        let body : Instruction := .forEach (.eachPlayer .opponent false) vOpp
          (.optional (.stepPlayers vOpp) none (.bind vSac sacStep foodStep) .noop 1)
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 3 }

  return none

@[noinline] private def tryParseMatMultiSentenceIdiom?
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let idx := st.idx
  let ctx := st.ctx
  let steps := st.steps
  let sLow := sl.low

  -- 1. `Rebuild the City`: `"Choose target land. Create three tokens that are copies of it, except they're 3/3 creatures in addition to their other types and they have vigilance and menace."`
  if sLow == "choose target land" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "create three tokens that are copies of it, except they're 3/3 creatures in addition to their other types and they have vigilance and menace" then
        let (slot0, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.hasType .land)
        }
        let tokI : Instruction := .create (.tokens .you (.const 3)
          (.copyOf (.target slot0) #[
            .setBasePT 3 3,
            .addTypes #[.creature],
            .addKeywords #[.simple .vigilance, .simple .menace]
          ]) {})
        return some {
          ctx := { ctx1 with lastSubject? := some (.target slot0) }
          steps := steps.push (none, tokI)
          idx := idx + 2
        }

  -- 2. `Cosmic Rebirth`: `"Choose target permanent card in your graveyard. If it has mana value 3 or less, you may put it onto the battlefield. If you don't put it onto the battlefield, put it into your hand."`
  if sLow == "choose target permanent card in your graveyard" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "if it has mana value 3 or less, you may put it onto the battlefield" &&
          (s2 == "if you don't put it onto the battlefield, put it into your hand" ||
           s2 == "if you don't, put it into your hand") then
        let (slot0, ctx1) := ctx.pushTargetSlot {
          domain := .object .yourGraveyard (.isKind .permanentCard)
        }
        let (vPut, ctx2) := ctx1.allocVar
        let putBfI : Instruction := .ifCond
          (.all #[.exists (.target slot0), .forAll (.target slot0) (.stat .manaValue .le (.const 3))])
          (.optional .you none (.moveZone (.target slot0) (.battlefield .controller) .put {}) .noop)
          .noop
        let handI : Instruction := .ifCond (.not (.stepSucceeded vPut))
          (.moveZone (.target slot0) (.hand .controller) .put {})
          .noop
        return some {
          ctx := { ctx2 with lastSubject? := some (.target slot0) }
          steps := steps.push (some vPut, putBfI) |>.push (none, handI)
          idx := idx + 3
        }
  if sLow == "if all target permanent card in your graveyard match mana value 3 or less, you may put target permanent card in your graveyard onto the battlefield under your control" ||
      sLow == "if there is target permanent card in your graveyard and all target permanent card in your graveyard match mana value 3 or less, you may put target permanent card in your graveyard onto the battlefield under your control" ||
      sLow == "if there is target permanent card in your graveyard and all target permanent card in your graveyard match mana value 3 or less, you may put it onto the battlefield under your control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if not (you do), put it into your hand" ||
          s1 == "if not (you do), put target permanent card in your graveyard into your hand" then
        let (slot0, ctx1) := ctx.pushTargetSlot {
          domain := .object .yourGraveyard (.isKind .permanentCard)
        }
        let (vPut, ctx2) := ctx1.allocVar
        let putBfI : Instruction := .ifCond
          (.all #[.exists (.target slot0), .forAll (.target slot0) (.stat .manaValue .le (.const 3))])
          (.optional .you none (.moveZone (.target slot0) (.battlefield .controller) .put {}) .noop)
          .noop
        let handI : Instruction := .ifCond (.not (.stepSucceeded vPut))
          (.moveZone (.target slot0) (.hand .controller) .put {})
          .noop
        return some {
          ctx := { ctx2 with lastSubject? := some (.target slot0) }
          steps := steps.push (some vPut, putBfI) |>.push (none, handI)
          idx := idx + 2
        }

  -- 3. `Vesuvan Drifter`: `"you may reveal the top card of your library. If you reveal a creature card this way, this creature becomes a copy of that card until end of turn, except it has flying."`
  if sLow == "you may reveal the top card of your library" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "if you reveal a creature card this way, this creature becomes a copy of that card until end of turn, except it has flying" ||
          s1 == "if you reveal a creature card this way, this permanent becomes a copy of that card until end of turn, except it has flying" then
        let (vRev, ctx1) := ctx.allocVar
        let revI : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const 1) true
          action := .none
          rest := .leaveInPlace
        })
        let copyI : Instruction := .ifCond
          (.exists (.filter (.stepObjects vRev) (.hasType .creature)))
          (.installEffect (.applyContinuous .untilEndOfTurn .this
            (.becomeCopyOf (.stepObjects vRev) #[.addKeywords #[.simple .flying]])))
          .noop
        return some {
          ctx := ctx1
          steps := steps.push (none, .optional .you none (.bind vRev revI copyI) .noop)
          idx := idx + 2
        }
  if sLow == "you may reveal the top card of your library, if there is those objects matching creature, until end of turn, this permanent becomes a copy of those objects, except it has flying" ||
      sLow == "you may reveal the top card of your library, if there is those cards matching creature, until end of turn, this permanent becomes a copy of those cards, except it has flying" then
    let (vRev, ctx1) := ctx.allocVar
    let revI : Instruction := .player (.inspectLibrary {
      source := .topCards .you (.const 1) true
      action := .none
      rest := .leaveInPlace
    })
    let copyI : Instruction := .ifCond
      (.exists (.filter (.stepObjects vRev) (.hasType .creature)))
      (.installEffect (.applyContinuous .untilEndOfTurn .this
        (.becomeCopyOf (.stepObjects vRev) #[.addKeywords #[.simple .flying]])))
      .noop
    return some {
      ctx := ctx1
      steps := steps.push (none, .optional .you none (.bind vRev revI copyI) .noop)
      idx := idx + 1
    }

  -- 4. `Arni Metalbrow`: `"you may pay {1}{R}. If you do, you may put a creature card with mana value less than that creature's mana value from your hand onto the battlefield tapped and attacking."`
  if let some payCostStr := sl.dropPrefixLow? "you may pay " then
    if let some payCost := parseCostSpec payCostStr then
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause sents[idx + 1])
        if s1 == "if you do, you may put a creature card with mana value less than that creature's mana value from your hand onto the battlefield tapped and attacking" ||
            s1 == "if you do, you may put a creature card with mana value less than that object's mana value from your hand onto the battlefield tapped and attacking" ||
            s1 == "if you do, you may put a creature card with mana value less than that permanent's mana value from your hand onto the battlefield tapped and attacking" then
          let putI : Instruction := .optional .you none
            (.moveZone
              (.inZones .yourHand (.all #[.hasType .creature, .isKind .card,
                .stat .manaValue .lt (.objectStat .manaValue .triggerSubject) false]))
              (.battlefield .controller) .put {
                tapped := true
                attacking := true
                choice? := some { chooser := .controller, count := .exact (.const 1) }
              })
            .noop
          return some {
            ctx
            steps := steps.push (none, .optional .you (some payCost) putI .noop)
            idx := idx + 2
          }

  -- 5. `Kiora, Sovereign of the Deep`: `"look at the top X cards of your library, where X is that spell's mana value. You may cast a spell with mana value less than X from among them without paying its mana cost. Put the rest on the bottom of your library in a random order."`
  if sLow == "look at the top x cards of your library, where x is that spell's mana value" ||
      sLow == "look at the top x cards of your library, where x is that object's mana value" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "you may cast a spell with mana value less than x from among them without paying its mana cost" &&
          s2 == "put the rest on the bottom of your library in a random order" then
        let (vInsp, ctx1) := ctx.allocVar
        let xVal : ValueExpr := .objectStat .manaValue .triggerSubject
        let inspI : Instruction := .player (.inspectLibrary {
          source := .topCards .you xVal false
          action := .none
          rest := .leaveInPlace
        })
        let castI : Instruction := .stack (.mayCastOrPlay (.stepObjects vInsp) {
          duration := .untilEndOfTurn
          landsAllowed := false
          freeCast := true
          castNow := true
          maxCasts? := some 1
          filter? := some (.all #[.isKind .spell, .stat .manaValue .lt xVal false])
        })
        let restI : Instruction := .moveZone
          (.filter (.stepObjects vInsp) (.inZone .library))
          (.library .owner .bottomRandom false) .put {}
        return some {
          ctx := ctx1
          steps := steps.push (none, .bind vInsp inspI (.seq #[castI, restI]))
          idx := idx + 3
        }

  -- 6. `Narset, Enlightened Exile` & `Nashi, Moon's Legacy`:
  -- `"exile [up to one ]target <card> from [a/your] graveyard and copy it. You may cast the copy[ without paying its mana cost]."`
  -- (and canonical round-trip `"exile <target>. Copy those cards. You may cast up to 1 of those cards now[ without paying their mana costs]."`)
  let nextIsIfYouDo (nextIdx : Nat) : Bool :=
    match sents[nextIdx]? with
    | some sN => (lower (cleanClause sN)).startsWith "if you do"
    | none => false
  if let some exRest := sl.dropPrefixLow? "exile " then
    if let some targStr := dropSuffixCI? exRest " and copy it" then
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause sents[idx + 1])
        let free? : Option Bool :=
          if s1 == "you may cast the copy without paying its mana cost" then some true
          else if s1 == "you may cast the copy" then some false
          else none
        if let some isFree := free? then
          if !nextIsIfYouDo (idx + 2) then
            if let some (obj@(.target _), ctx1) := parseObjWithCtx ctx targStr then
              let gp : GrantPlayPermSpec := {
                duration := .untilEndOfTurn
                landsAllowed := false
                freeCast := isFree
                copyAndCast := true
                castNow := true
                maxCasts? := some 1
              }
              return some {
                ctx := { ctx1 with lastSubject? := some obj }
                steps := steps.push (none, .moveZone obj .exile .exile { grantPlayPerm? := some gp })
                idx := idx + 2
              }
    else if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "copy those cards" then
        let free? : Option Bool :=
          if s2 == "you may cast up to 1 of those cards now without paying their mana costs" then some true
          else if s2 == "you may cast up to 1 of those cards now" then some false
          else none
        if let some isFree := free? then
          if !nextIsIfYouDo (idx + 3) then
            if let some (obj@(.target _), ctx1) := parseObjWithCtx ctx exRest then
              let gp : GrantPlayPermSpec := {
                duration := .untilEndOfTurn
                landsAllowed := false
                freeCast := isFree
                copyAndCast := true
                castNow := true
                maxCasts? := some 1
              }
              return some {
                ctx := { ctx1 with lastSubject? := some obj }
                steps := steps.push (none, .moveZone obj .exile .exile { grantPlayPerm? := some gp })
                idx := idx + 3
              }

  return none

/-- March of the Machine (`MOM`) multi-sentence idioms (`Breach the Multiverse`,
`Omnath, Locus of All`, `Rona, Tolarian Obliterator`, `Invasion of Tarkir`). -/
@[noinline] private def tryParseMomMultiSentenceIdiom? (cardName : String)
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := lower (cleanClause (replaceCardNameOutsideQuotes sl.orig cardName "this permanent"))

  -- 1. `Breach the Multiverse`: `"For each player, choose a <pred> card in that player's graveyard. Put those cards onto the battlefield under your control."`
  if let some restCh := (dropPrefixCI? sLow "for each player, choose a ").orElse
      (fun _ => dropPrefixCI? sLow "for each player, choose an ") then
    if let some predStr := dropSuffixCI? restCh " in that player's graveyard" then
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause sents[idx + 1])
        if s1 == "put those cards onto the battlefield under your control" then
          if let some np := parseNounPhrase ("a " ++ predStr) then
            let moveI : Instruction :=
              .moveZone (.inZones .anyGraveyard np.filter.pred) (.battlefield .controller) .put {
                choice? := some {
                  chooser := .controller
                  count := .exact (.const 1)
                  onePerPlayer := true
                }
              }
            return some {
              ctx
              steps := steps.push (none, moveI)
              idx := idx + 2
            }

  -- 2. `Omnath, Locus of All`: look top 1, optional reveal if 3+ colored mana symbols -> add 3 mana in any combination of its colors + put in hand; else put in hand
  if sLow == "look at the top card of your library" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      if s1 == "you may reveal that card if it has three or more colored mana symbols in its mana cost" &&
          s2 == "if you do, add three mana in any combination of its colors and put it into your hand" &&
          s3 == "if you don't reveal it, put it into your hand" then
        let (v0, ctx1) := ctx.allocVar
        let lookI : Instruction := .player (.inspectLibrary {
          source := .topCards .you (.const 1) false
          action := .none
          rest := .leaveInPlace
          chooser := .you
        })
        let putHand : Instruction := .moveZone (.stepObjects v0) (.hand .controller) .put {}
        let onReveal : Instruction := .seq #[
          .player (.reveal .you (.stepObjects v0) none false false),
          .player (.addMana .you { spec := .combination (.colorsAmong (.stepObjects v0)) (.const 3) }),
          putHand
        ]
        let cond3 : Condition := .cmp .ge (.manaSymbols (ColorSet.ofList Color.all) (.stepObjects v0)) (.const 3)
        let cont : Instruction :=
          .ifCond (.exists (.stepObjects v0))
            (.ifCond cond3 (.optional .you none onReveal putHand 1) putHand)
            .noop
        return some {
          ctx := ctx1
          steps := steps.push (none, .bind v0 lookI cont)
          idx := idx + 4
        }

  -- 3. `Rona, Tolarian Obliterator`: that source's controller exiles a card from their hand at random; if land may put on bf under your control; otherwise may cast free
  if sLow == "that source's controller exiles a card from their hand at random" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "if it's a land card, you may put it onto the battlefield under your control" &&
          s2 == "otherwise, you may cast it without paying its mana cost" then
        let (v0, ctx1) := ctx.allocVar
        let srcCtrl : PlayerExpr := .controllerOf .triggerSubject
        let exI : Instruction :=
          .moveZone (.inZones (.handOf srcCtrl) .anyObject) .exile .exile {
            choice? := some { chooser := .player srcCtrl, count := .exact (.const 1), atRandom := true }
          }
        let putLand : Instruction :=
          .optional .you none (.moveZone (.stepObjects v0) (.battlefield .controller) .put {}) .noop 1
        let castFree : Instruction :=
          .optional .you none (.stack (.mayCastOrPlay (.stepObjects v0) {
            duration := .untilEndOfTurn
            landsAllowed := false
            freeCast := true
            castNow := true
          })) .noop 1
        let cont : Instruction :=
          .ifCond (.exists (.stepObjects v0))
            (.ifCond (.exists (.filter (.stepObjects v0) (.hasType .land))) putLand castFree)
            .noop
        return some {
          ctx := ctx1
          steps := steps.push (none, .bind v0 exI cont)
          idx := idx + 3
        }

  -- 4. `Invasion of Tarkir`: reveal any number of Dragon cards from your hand; when you do, deals X + 2 to any other target (X can be 0)
  if sLow == "reveal any number of dragon cards from your hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (replaceCardNameOutsideQuotes (sents[idx + 1]'(by omega)) cardName "this permanent"))
      if s1 == "when you do, this siege deals x plus 2 damage to any other target, where x is the number of cards revealed this way" ||
          s1 == "when you do, this permanent deals x plus 2 damage to any other target, where x is the number of cards revealed this way" then
        let (v0, ctx1) := ctx.allocVar
        let revI : Instruction :=
          .player (.reveal .you (.inZones .yourHand (.all #[.hasSubtype (.literal .dragon), .isKind .card])) (some .anyNumber) false false)
        let reflEff : Effect := {
          targets := TargetSpec.single { domain := .anyTarget (.otherThan .this) }
          body := .damage (.deal .this (.targetSlot 0) (.binary .add (.stepMetric .movedCount v0) (.const 2)) {})
        }
        return some {
          ctx := ctx1
          steps := steps.push (none, .bind v0 revI (mkReflexiveWhenYouDo reflEff))
          idx := idx + 2
        }

  -- 5. `Invasion of Alara`: exile until 2 nonland MV<=4; may cast 1 free; put 1 into hand; put other exiled cards on bottom random (MOM 14897, 14962)
  if sLow == "exile cards from the top of your library until you exile two nonland cards with mana value 4 or less" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      if s1 == "you may cast one of those two cards without paying its mana cost" &&
          s2 == "put one of them into your hand" &&
          (s3 == "then put the other cards exiled this way on the bottom of your library in a random order" ||
           s3 == "put the other cards exiled this way on the bottom of your library in a random order") then
        let (v0, ctx1) := ctx.allocVar
        let exI : Instruction := .player (.inspectLibrary {
          source := .revealUntil .you (.all #[.not (.hasType .land), .stat .manaValue .le (.const 4)]) (.const 2) true
          action := .none
          rest := .bottomRandom
          chooser := .you
        })
        let castOne : Instruction :=
          .stack (.mayCastOrPlay (.stepObjects v0) {
            duration := .untilEndOfTurn
            landsAllowed := false
            freeCast := true
            castNow := true
            maxCasts? := some 1
          })
        let putHand : Instruction :=
          .moveZone (.filter (.stepObjects v0) (.inZone .exile)) (.hand .controller) .put {
            choice? := some { chooser := .controller, count := .exact (.const 1) }
          }
        return some {
          ctx := ctx1
          steps := steps.push (none, .bind v0 exI (.seq #[castOne, putHand]))
          idx := idx + 4
        }

  return none

/-- Multi-sentence and structured idioms for *Phyrexia: All Will Be One* (`ONE`)
cards and their canonical `PrintOracle` round-trip forms. -/
@[noinline] private def tryParseOneMultiSentenceIdiom? (cardName : String) (sents : Array String)
    (sl : LowerSlice) (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let idx := st.idx
  let ctx := st.ctx
  let steps := st.steps
  let sLow := sl.low
  let selfNorm := lower (cleanClause (replaceCardNameOutsideQuotes sl.orig cardName "this permanent"))
  let corruptedCond : Condition :=
    .playerPred (.matching .opponent (.metric .poisonCounters .ge (.const 3))) .any

  -- 1. `Anoint with Affliction`: exile target creature if MV <= 3 OR its controller has 3+ poison counters
  if sLow == "exile target creature if it has mana value 3 or less" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "exile that creature instead if its controller has three or more poison counters" ||
          s1 == "corrupted — exile that creature instead if its controller has three or more poison counters" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.hasType .creature) }
        let cond : Condition := .any #[
          .playerPred (.controllerOf (.target tIdx)) (.metric .poisonCounters .ge (.const 3)),
          .exists (.filter (.target tIdx) (.stat .manaValue .le (.const 3) false))
        ]
        return some {
          ctx := { ctx1 with lastSubject? := some (.target tIdx) }
          steps := steps.push (none, .ifCond cond (.moveZone (.target tIdx) .exile .exile {}) .noop)
          idx := idx + 2
        }
  if sLow == "if target creature's controller has poison counters 3 or greater or there is that creature matching permanent with mana value 3 or less, exile that creature" ||
      sLow == "if target creature's controller has poison counters 3 or greater or there is it matching permanent with mana value 3 or less, exile it" ||
      sLow == "if target's controller has poison counters 3 or greater or there is target matching permanent with mana value 3 or less, exile target creature" then
    let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.hasType .creature) }
    let cond : Condition := .any #[
      .playerPred (.controllerOf (.target tIdx)) (.metric .poisonCounters .ge (.const 3)),
      .exists (.filter (.target tIdx) (.stat .manaValue .le (.const 3) false))
    ]
    return some {
      ctx := { ctx1 with lastSubject? := some (.target tIdx) }
      steps := steps.push (none, .ifCond cond (.moveZone (.target tIdx) .exile .exile {}) .noop)
      idx := idx + 1
    }

  -- 2. `Bring the Ending`: counter target spell unless controller pays {2}; Corrupted — counter instead
  if sLow == "counter target spell unless its controller pays {2}" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "counter that spell instead if its controller has three or more poison counters" ||
          s1 == "corrupted — counter that spell instead if its controller has three or more poison counters" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .stack .isSpell }
        let cond : Condition := .playerPred (.controllerOf (.target tIdx)) (.metric .poisonCounters .ge (.const 3))
        let body : Instruction := .ifCond cond
          (.stack (.counterStack (.target tIdx)))
          (.optional (.controllerOf (.target tIdx)) (some (CostSpec.ofMana (ManaCost.ofGeneric 2)))
            .noop (.stack (.counterStack (.target tIdx))) 1)
        return some {
          ctx := { ctx1 with lastSubject? := some (.target tIdx) }
          steps := steps.push (none, body)
          idx := idx + 2
        }
  if sLow == "if target spell's controller has poison counters 3 or greater, counter that spell" ||
      sLow == "if target spell's controller has poison counters 3 or greater, counter it" ||
      sLow == "if target's controller has poison counters 3 or greater, counter target spell" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "otherwise, that spell's controller may pay {2}" || s1 == "otherwise, its controller may pay {2}" then
        if h2 : idx + 2 < sents.size then
          let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
          if s2 == "if they don't, counter that spell" || s2 == "if they don't, counter it" ||
              s2 == "if its controller doesn't, counter it" || s2 == "if its controller doesn't, counter that spell" ||
              s2 == "otherwise, counter that spell" || s2 == "otherwise, counter it" then
            let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .stack .isSpell }
            let cond : Condition := .playerPred (.controllerOf (.target tIdx)) (.metric .poisonCounters .ge (.const 3))
            let body : Instruction := .ifCond cond
              (.stack (.counterStack (.target tIdx)))
              (.optional (.controllerOf (.target tIdx)) (some (CostSpec.ofMana (ManaCost.ofGeneric 2)))
                .noop (.stack (.counterStack (.target tIdx))) 1)
            return some {
              ctx := { ctx1 with lastSubject? := some (.target tIdx) }
              steps := steps.push (none, body)
              idx := idx + 3
            }

  -- 3. `Argentum Masticore`: sacrifice this unless you discard a card; reflexive destroy nonland opp perm MV <= discarded MV
  if selfNorm == "sacrifice this creature unless you discard a card" ||
      selfNorm == "sacrifice this permanent unless you discard a card" ||
      sLow == "you may discard a card" then
    let mkMasticore (consumed : Nat) : EffectLoopState :=
      let (vOpt, ctx1) := ctx.allocVar
      let reflEff : Effect := {
        targets := {
          slots := #[{
            domain := .object .battlefield (.all #[
              .not (.hasType .land), .controlledBy .opponent,
              .stat .manaValue .le (.objectStat .manaValue (.stepObjects vOpt)) false
            ])
          }]
        }
        body := .moveZone (.target 0) .graveyard .destroy {}
      }
      let optI : Instruction := .optional .you
        (some { items := #[.discard (.count (.const 1)) .hand], bindVar? := some vOpt })
        (mkReflexiveWhenYouDo reflEff)
        (.moveZone .this .graveyard .sacrifice {}) 1
      { ctx := ctx1
        steps := steps.push (none, optI)
        idx := idx + consumed }
    if sLow != "you may discard a card" then
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
        if s1 == "when you discard a card this way, destroy target nonland permanent an opponent controls with mana value less than or equal to the mana value of the discarded card" then
          return some (mkMasticore 2)
    else if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if (s1 == "if you don't, sacrifice this permanent" || s1 == "otherwise, sacrifice this permanent") &&
          s2.startsWith "if you do, when you do, destroy target nonland permanent an opponent controls with mana value" &&
          s2.contains "or less" then
        return some (mkMasticore 3)

  -- 4. `Ravenous Necrotitan`: sacrifice a creature unless an opponent has 3+ poison counters
  if sLow == "sacrifice a creature unless an opponent has three or more poison counters" ||
      sLow == "sacrifice one among creature you control if not (an opponent has three or more poison counters)" then
    let sacI : Instruction := .moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))
      .graveyard .sacrifice { choice? := some { chooser := .controller, count := .exact (.const 1) } }
    return some { ctx, steps := steps.push (none, .ifCond (.not corruptedCond) sacI .noop), idx := idx + 1 }

  -- 5. `Furnace Punisher`: deals 2 damage to that player unless they control 2+ basic lands
  if selfNorm == "this creature deals 2 damage to that player unless they control two or more basic lands" ||
      selfNorm == "this permanent deals 2 damage to that player unless they control two or more basic lands" ||
      selfNorm == "this permanent deals 2 damage to that player if not (that player controls 2 or more basic lands)" ||
      selfNorm == "if not (that player controls 2 or more basic lands), this permanent deals 2 damage to that player" ||
      selfNorm == "if not (that player controls two or more basic lands), this permanent deals 2 damage to that player" then
    let who := ctx.lastPlayer?.getD (.triggerPlayer .actor)
    let cond : Condition := .not (.playerPred who (.controls { zones := .battlefield, pred := .all #[.hasSupertype .basic, .hasType .land] } (.const 2)))
    return some { ctx, steps := steps.push (none, .ifCond cond (.damage (.deal .this (.players who) (.const 2) {})) .noop), idx := idx + 1 }

  -- 6. `Goliath Hatchery`: choose a creature you control, then draw cards equal to its total toxic value
  if sLow == "choose a creature you control, then draw cards equal to its total toxic value" then
    let (vCh, ctx1) := ctx.allocVar
    let chI : Instruction := .player (.chooseObjects .you (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])) (.exact (.const 1)))
    let drawI : Instruction := .player (.drawCards .you (.objectStat .toxicTotal (.stepObjects vCh)))
    return some { ctx := ctx1, steps := steps.push (none, .bind vCh chI drawI), idx := idx + 1 }
  if sLow == "choose a creature you control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "draw those cards's total toxic value cards" || s1 == "draw cards equal to those cards's total toxic value" ||
          s1 == "draw those objects's total toxic value cards" ||
          s1 == "draw that creature's total toxic value cards" || s1 == "draw cards equal to its total toxic value" then
        let (vCh, ctx1) := ctx.allocVar
        let chI : Instruction := .player (.chooseObjects .you (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])) (.exact (.const 1)))
        let drawI : Instruction := .player (.drawCards .you (.objectStat .toxicTotal (.stepObjects vCh)))
        return some { ctx := ctx1, steps := steps.push (none, .bind vCh chI drawI), idx := idx + 2 }

  -- 7. `Expand the Sphere`: look at top 6, put up to 2 lands onto bf tapped, rest bottom random; if < 2, proliferate (2 - movedCount)
  if sLow == "look at the top six cards of your library" || sLow == "look at the top 6 cards of your library" then
    let mkExpand (consumed : Nat) : EffectLoopState :=
      let (vInsp, ctx1) := ctx.allocVar
      let inspI : Instruction := .player (.inspectLibrary {
        source := .topCards .you (.const 6) false
        action := .takeMatching (.hasType .land) (.upTo (.const 2)) (.battlefield .controller) { tapped := true }
        rest := .bottomRandom
        chooser := .you
      })
      let prolifI : Instruction := .ifCond (.cmp .lt (.stepMetric .movedCount vInsp) (.const 2))
        (.player (.proliferate .you (.binary .sub (.const 2) (.stepMetric .movedCount vInsp)))) .noop
      { ctx := ctx1, steps := steps.push (none, .bind vInsp inspI prolifI), idx := idx + consumed }
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "put up to two land cards from among them onto the battlefield tapped and the rest on the bottom of your library in a random order" &&
          s2 == "if you put fewer than two lands onto the battlefield this way, proliferate a number of times equal to the difference" then
        return some (mkExpand 3)
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      if s1.startsWith "put up to two land card" && s1.contains "onto the battlefield" && s1.contains "tapped" &&
          s2 == "put the rest on the bottom of your library in a random order" &&
          s3.startsWith "if the number of cards moved this way is less than 2, proliferate " then
        return some (mkExpand 4)

  -- 8. `Green Sun's Twilight`: reveal top X+1, choose creature and/or land, hand (or bf/hand if X >= 5), rest bottom random
  if sLow == "reveal the top x plus one cards of your library" ||
      sLow == "reveal the top x + 1 cards of your library" ||
      sLow == "reveal the top x cards of your library, where x is x plus 1" then
    let mkGreenSun (consumed : Nat) : EffectLoopState :=
      let insp : InspectLibrarySpec := {
        source := .topCards .you (.binary .add .chosenX (.const 1)) true
        action := .takeMatching (.hasType .creature) (.upTo (.const 1)) (.hand .controller) {} false false
          (some (.hasType .land, .upTo (.const 1), .hand .controller, {}))
          none (some .atLeastOneCombined) none
          (some (.cmp .ge .chosenX (.const 5), .battlefield .controller, {}))
          false
        rest := .bottomRandom
        chooser := .you
      }
      { ctx, steps := steps.push (none, .player (.inspectLibrary insp)), idx := idx + consumed }
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      if s1 == "choose a creature card and/or a land card from among them" &&
          s2 == "put those cards into your hand and the rest on the bottom of your library in a random order" &&
          s3 == "if x is 5 or more, instead put the chosen cards onto the battlefield or into your hand and the rest on the bottom of your library in a random order" then
        return some (mkGreenSun 4)
    if h4 : idx + 4 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      let s4 := lower (cleanClause (sents[idx + 4]'(by omega)))
      if s1 == "choose a creature card and/or a land card from among them" &&
          s2 == "put those cards into your hand" &&
          s3.startsWith "if x is 5 or greater, instead put the chosen cards onto the battlefield" &&
          s4 == "put the rest on the bottom of your library in a random order" then
        return some (mkGreenSun 5)

  -- 9. `Kaito, Dancing Shadow`: may return one of them to owner's hand; if you do, may activate loyalty abilities of Kaito twice this turn
  if sLow == "you may return one of them to its owner's hand" ||
      sLow == "you may return one of those permanents to its owner's hand" ||
      sLow == "you may return a permanent from among those permanents to its owner's hand" ||
      sLow == "you may return that permanent to its owner's hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (replaceCardNameOutsideQuotes (sents[idx + 1]'(by omega)) cardName "this permanent"))
      if s1 == "if you do, you may activate loyalty abilities of this permanent twice this turn rather than only once" ||
          (s1.startsWith "if you do, " && s1.contains "loyalty abilities of " &&
            (s1.contains "twice" || s1.contains "2 additional time")) then
        let (vRet, ctx1) := ctx.allocVar
        let retI : Instruction := .optional .you none
          (.moveZone .triggerSubject (.hand .owner) .returnToHand
            { choice? := some { chooser := .controller, count := .exact (.const 1) } }) .noop 1
        let kaitoRule : Instruction := .installEffect (.applyRule .untilEndOfTurn
          (.player (.extraAbilityActivation .loyalty { zones := .battlefield, pred := .sameAs .this } 2 true)))
        return some {
          ctx := ctx1
          steps := steps.push (none, .bind vRet retI (.ifCond (.stepSucceeded vRet) kaitoRule .noop))
          idx := idx + 2
        }

  -- 10. `Mercurial Spelldancer`: may remove two oil counters from it; if you do, when you next cast instant/sorcery this turn, copy it (new targets)
  if sLow == "you may remove two oil counters from it" || sLow == "you may remove 2 oil counters from this" ||
      sLow == "you may remove two oil counters from this creature" || sLow == "you may remove 2 oil counters from it" then
    let mkSpelldancer (consumed : Nat) : EffectLoopState :=
      let dt : DelayedTriggerSpec := {
        pattern := .castSpell .you (.any #[.hasType .instant, .hasType .sorcery])
        duration := .untilEndOfTurn
        oneShot := true
        effect := { targets := .none, body := .stack (.copyStackObject .triggerSubject (.const 1) true) }
      }
      let optI : Instruction := .optional .you
        (some { items := #[.removeCounters (.count (.const 2)) (some .oil) .self .battlefield] })
        (.installEffect (.createDelayedTrigger dt)) .noop 1
      { ctx, steps := steps.push (none, optI), idx := idx + consumed }
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "if you do, when you next cast an instant or sorcery spell this turn, copy that spell" &&
          s2 == "you may choose new targets for the copy" then
        return some (mkSpelldancer 3)
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1.startsWith "if you do, " && s1.contains "cast an instant or sorcery spell" && s1.contains "copy" then
        return some (mkSpelldancer 2)

  -- 11. `Monument to Perfection`: becomes 9/9 Phyrexian Construct artifact creature, loses all abilities, gains indestructible and toxic 9 (indefinite)
  if selfNorm == "this artifact becomes a 9/9 phyrexian construct artifact creature, loses all abilities, and gains indestructible and toxic 9" ||
      (selfNorm.startsWith "this permanent becomes " && selfNorm.contains "phyrexian construct" &&
        selfNorm.contains "base power and toughness 9/9" && selfNorm.contains "loses all abilities" &&
        selfNorm.contains "indestructible" && selfNorm.contains "toxic 9") then
    let mod : ContinuousModification := .all #[
      .modifyTypes { mode := .add, types := #[.artifact, .creature], subtypes := #[.phyrexian, .construct] },
      .setBasePT (some (.const 9)) (some (.const 9)),
      .loseAllAbilities,
      .grantKeywords #[.simple .indestructible, .toxic 9]
    ]
    return some { ctx, steps := steps.push (none, .installEffect (.applyContinuous .indefinite .this mod)), idx := idx + 1 }

  -- 12. `Necrogen Rotpriest`: that player gets an additional poison counter
  if sLow == "that player gets an additional poison counter" then
    let who := ctx.lastPlayer?.getD (.triggerPlayer .damagedPlayer)
    return some { ctx, steps := steps.push (none, .player (.giveCounters who .poison (.const 1))), idx := idx + 1 }

  -- 13. `Phyrexian Obliterator`: that source's controller sacrifices that many permanents of their choice
  if sLow == "that source's controller sacrifices that many permanents of their choice" ||
      sLow == "that permanent's controller sacrifices that many permanents of their choice" ||
      sLow == "that object's controller sacrifices that many permanents" ||
      (sLow.contains "controller sacrifices" && sLow.contains "that many" && sLow.contains "permanent") then
    let ctrl : PlayerExpr := .controllerOf .triggerSubject
    let sacI : Instruction := .moveZone (.inZones .battlefield (.controlledBy (.ofExpr ctrl)))
      .graveyard .sacrifice { choice? := some { chooser := .player ctrl, count := .exact .eventAmount } }
    return some { ctx, steps := steps.push (none, sacI), idx := idx + 1 }

  -- 14. `Ria Ivor, Bane of Bladehold`: next time target creature deals combat damage to 1+ players this combat, prevent & create Mite tokens
  if sLow == "the next time target creature would deal combat damage to one or more players this combat, prevent that damage" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1.startsWith "if damage is prevented this way, create that many 1/1 colorless phyrexian mite artifact creature token" &&
          s1.contains "can't block" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.hasType .creature) }
        let replI : Instruction := .installEffect (.applyReplacement .untilEndOfCombat
          (.preventDamageCreateTokens .any true TokenSpec.mite (some (.target tIdx)) true))
        return some { ctx := { ctx1 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, replI), idx := idx + 2 }

  -- 15. `Serum Snare`: return target nonland permanent to owner's hand; if it had MV <= 3, proliferate
  if sLow == "return target nonland permanent to its owner's hand" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "if that permanent had mana value 3 or less, proliferate" ||
          s1 == "if there is those cards matching permanent with mana value 3 or less, proliferate" ||
          s1 == "if there is those permanents matching permanent with mana value 3 or less, proliferate" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.not (.hasType .land)) }
        let (vRet, ctx2) := ctx1.allocVar
        let retI : Instruction := .moveZone (.target tIdx) (.hand .owner) .returnToHand {}
        let cond : Condition := .exists (.filter (.stepObjects vRet) (.stat .manaValue .le (.const 3) false))
        return some {
          ctx := { ctx2 with lastSubject? := some (.target tIdx) }
          steps := steps.push (none, .bind vRet retI (.ifCond cond (.player (.proliferate .you (.const 1))) .noop))
          idx := idx + 2
        }

  -- 16. `Skrelv, Defector Mite`: choose a color; another target creature you control gains toxic 1, hexproof from that color, can't be blocked by creatures of that color
  if sLow == "choose a color" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "another target creature you control gains toxic 1 and hexproof from that color until end of turn" &&
          s2 == "it can't be blocked by creatures of that color this turn" then
        let (vCol, ctx1) := ctx.allocVar
        let (tIdx, ctx2) := ctx1.pushTargetSlot {
          domain := .object .battlefield (.all #[.otherThan .this, .hasType .creature, .controlledBy .you])
        }
        let mod : ContinuousModification := .all #[
          .grantKeywords #[.toxic 1, .hexproof (some (.color (.fromStep vCol)))],
          .applyRule (.combat (.cantBeBlockedBy .self (.all #[.hasType .creature, .hasColor (.fromStep vCol)])))
        ]
        return some {
          ctx := { ctx2 with lastSubject? := some (.target tIdx) }
          steps := steps.push (none, .bind vCol (.player (.choose .you .color))
            (.installEffect (.applyContinuous .untilEndOfTurn (.target tIdx) mod)))
          idx := idx + 3
        }
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if (s1.startsWith "another target creature you control gains toxic 1 and hexproof from the chosen color" ||
          s1.startsWith "another target creature you control gains hexproof from the chosen color and toxic 1") &&
          s1.contains "can't be blocked by" && s1.contains "until end of turn" then
        let (vCol, ctx1) := ctx.allocVar
        let (tIdx, ctx2) := ctx1.pushTargetSlot {
          domain := .object .battlefield (.all #[.otherThan .this, .hasType .creature, .controlledBy .you])
        }
        let mod : ContinuousModification := .all #[
          .grantKeywords #[.toxic 1, .hexproof (some (.color (.fromStep vCol)))],
          .applyRule (.combat (.cantBeBlockedBy .self (.all #[.hasType .creature, .hasColor (.fromStep vCol)])))
        ]
        return some {
          ctx := { ctx2 with lastSubject? := some (.target tIdx) }
          steps := steps.push (none, .bind vCol (.player (.choose .you .color))
            (.installEffect (.applyContinuous .untilEndOfTurn (.target tIdx) mod)))
          idx := idx + 2
        }

  -- 17. `The Eternal Wanderer` (-4): for each player, choose a creature that player controls; each player sacrifices the rest
  if sLow == "for each player, choose a creature that player controls" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "each player sacrifices all creatures they control not chosen this way" then
        let (vPl, ctx1) := ctx.allocLoopVar
        let pool : ObjectExpr := .inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers vPl))])
        let ch : MoveChoiceSpec := { chooser := .controller, count := .exact (.const 1), invertSelection := true }
        return some {
          ctx := ctx1
          steps := steps.push (none, .forEach (.eachPlayer .any) vPl (.moveZone pool .graveyard .sacrifice { choice? := some ch }))
          idx := idx + 2
        }

  -- 18. `Vraska's Fall`: each opponent sacrifices a creature or planeswalker of their choice and gets a poison counter
  if sLow == "each opponent sacrifices a creature or planeswalker of their choice and gets a poison counter" then
    let (vP, ctx1) := ctx.allocLoopVar
    let pool : ObjectExpr := .inZones .battlefield (.all #[.any #[.hasType .creature, .hasType .planeswalker], .controlledBy (.ofExpr (.stepPlayers vP))])
    let sacI : Instruction := .forEach (.eachPlayer .opponent) vP
      (.moveZone pool .graveyard .sacrifice { choice? := some { chooser := .player (.stepPlayers vP), count := .exact (.const 1) } })
    let poisI : Instruction := .player (.giveCounters .opponents .poison (.const 1))
    return some { ctx := ctx1, steps := steps.push (none, .seq #[sacI, poisI]), idx := idx + 1 }

  -- 19. `Capricious Hellraiser`: choose a noncreature, nonland card from among them and copy it; may cast free
  if sLow == "choose a noncreature, nonland card from among them and copy it" ||
      sLow == "choose a noncreature, nonland card from among them" then
    let mkHellraiser (vEx : VarId) (consumed : Nat) : EffectLoopState :=
      let (vCh, ctx1) := ctx.allocVar
      let pred : ObjectPred := .all #[.not (.hasType .creature), .not (.hasType .land)]
      let chI : Instruction := .player (.chooseObjects .you (.filter (.stepObjects vEx) pred) (.exact (.const 1)))
      let castI : Instruction := .stack (.mayCastOrPlay (.stepObjects vCh) {
        duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, copyAndCast := true, castNow := true
      })
      { ctx := ctx1, steps := steps.push (none, .bind vCh chI castI), idx := idx + consumed }
    if let some vEx := ctx.lastActionVar? then
      if h2 : idx + 2 < sents.size then
        let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
        let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
        if (s1 == "copy those cards" || s1 == "copy it" || s1.startsWith "copy the objects from step ") &&
            s2.startsWith "you may cast " && s2.contains "without paying" then
          return some (mkHellraiser vEx 3)
      if h1 : idx + 1 < sents.size then
        let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
        if s1.startsWith "you may cast " && s1.contains "without paying" then
          return some (mkHellraiser vEx 2)

  -- 20. `Kaya, Intangible Slayer` (-3): exile target creature or enchantment; if it wasn't an Aura (LKI!), create 1/1 white Spirit flying copy
  if sLow == "exile target creature or enchantment" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if (s1.startsWith "if it wasn't an aura, create a token that's a copy of it, except " ||
          s1.startsWith "if not (there is those cards matching aura), create a token that's a copy of ") &&
          s1.contains "1/1" && s1.contains "white" && s1.contains "spirit" && s1.contains "flying" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.any #[.hasType .creature, .hasType .enchantment]) }
        let (vEx, ctx2) := ctx1.allocVar
        let exI : Instruction := .moveZone (.target tIdx) .exile .exile {}
        let cond : Condition := .not (.exists (.filter (.stepObjects vEx) (.hasSubtype (.literal .aura))))
        let copyMods : Array CopyModification := #[
          .setBasePT 1 1,
          .setColors (ColorSet.singleton .white),
          .addTypes #[.creature],
          .addSubtypes #[.spirit],
          .addKeywords #[.simple .flying]
        ]
        let tokI : Instruction := .create (.tokens .you (.const 1) (.copyOf (.stepObjects vEx) copyMods))
        return some {
          ctx := { ctx2 with lastSubject? := some (.target tIdx), lastActionVar? := some vEx }
          steps := steps.push (none, .bind vEx exI (.ifCond cond tokI .noop))
          idx := idx + 2
        }

  -- 21. `Kinzu of the Bleak Coven`: may pay 2 life and exile dying creature (.triggerSubject) as a single optional cost; if you do, 1/1 toxic 1 token copy
  if sLow == "you may pay 2 life and exile it" || sLow == "you may pay 2 life, exile that permanent" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if (s1 == "if you do, create a token that's a copy of that creature, except it's 1/1 and has toxic 1" ||
          s1 == "if you do, create a token that's a copy of that permanent, except it's 1/1, it has toxic 1") then
        let cost : CostSpec := {
          items := #[.payLife (.const 2), .exile (.exact 1) .anyGraveyard (.filter (.sameAs .triggerSubject))]
        }
        let tokI : Instruction := .create (.tokens .you (.const 1)
          (.copyOf .triggerSubject #[.setBasePT 1 1, .addKeywords #[.toxic 1]]))
        let optI : Instruction := .optional .you (some cost) tokI .noop 1
        return some {
          ctx := ctx
          steps := steps.push (none, optI)
          idx := idx + 2
        }

  -- 22. `Melira, the Living Cure`: choose another target creature or artifact; when it's put into a GY this turn, return to bf under owner's control
  if sLow == "choose another target creature or artifact" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "when it's put into a graveyard this turn, return that card to the battlefield under its owner's control" ||
          s1 == "when it dies this turn, return that permanent onto the battlefield under its owner's control" then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]])
        }
        let dt : DelayedTriggerSpec := {
          pattern := .permanentDies (.sameAs (.target tIdx))
          duration := .untilEndOfTurn
          oneShot := true
          effect := { targets := .none, body := .moveZone .triggerSubject (.battlefield .owner) .put {} }
        }
        return some {
          ctx := { ctx1 with lastSubject? := some (.target tIdx) }
          steps := steps.push (none, .installEffect (.createDelayedTrigger dt))
          idx := idx + 2
        }
  if (sLow.startsWith "when another target creature or artifact dies " ||
      sLow.startsWith "whenever another target creature or artifact dies ") &&
      sLow.contains "until end of turn, return " && sLow.contains "to the battlefield under its owner's control" then
    let (tIdx, ctx1) := ctx.pushTargetSlot {
      domain := .object .battlefield (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]])
    }
    let dt : DelayedTriggerSpec := {
      pattern := .permanentDies (.sameAs (.target tIdx))
      duration := .untilEndOfTurn
      oneShot := true
      effect := { targets := .none, body := .moveZone .triggerSubject (.battlefield .owner) .put {} }
    }
    return some {
      ctx := { ctx1 with lastSubject? := some (.target tIdx) }
      steps := steps.push (none, .installEffect (.createDelayedTrigger dt))
      idx := idx + 1
    }

  return none

/-- Multi-sentence and structured idioms for *Shadows over Innistrad Remastered* (`SIR`)
cards and their canonical `PrintOracle` round-trip forms. -/
@[noinline] private def tryParseSirMultiSentenceIdiom? (cardName : String) (sents : Array String)
    (sl : LowerSlice) (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let idx := st.idx
  let ctx := st.ctx
  let steps := st.steps
  let sLow := sl.low
  let selfNorm := lower (cleanClause (replaceCardNameOutsideQuotes sl.orig cardName "this permanent"))
  let deliriumCond : Condition :=
    .cmp .ge (.cardTypeCount (.inZones .yourGraveyard (.isKind .card))) (.const 4)

  -- 1. `Avacyn's Judgment`: divided damage among any number of targets with madness X override
  if selfNorm == "this permanent deals 2 damage divided as you choose among any number of targets" ||
      selfNorm == "this spell deals 2 damage divided as you choose among any number of targets" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "if this spell's madness cost was paid, it deals x damage divided as you choose among those permanents and/or players instead" then
        let amt : ValueExpr := .ifCastPred (.madnessPaid .this) .chosenX (.const 2)
        let (_, ctx1) := ctx.pushTargetSlot {
          domain := .anyTarget
          count := .anyNumber
          division? := some (.damage, amt)
        }
        return some {
          ctx := ctx1
          steps := steps.push (none, .damage (.deal .this .allTargets amt { divided := true }))
          idx := idx + 2
        }

  -- 2. `Burn from Within`: X damage to any target; if a creature is dealt damage this way,
  -- it loses indestructible until EOT AND if it would die this turn, exile it instead.
  if selfNorm == "this permanent deals x damage to any target" ||
      selfNorm == "this spell deals x damage to any target" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "if a creature is dealt damage this way, it loses indestructible until end of turn" &&
          s2 == "if that creature would die this turn, exile it instead" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .anyTarget }
        let (vDmg, ctx2) := ctx1.allocVar
        let dmgI : Instruction := .damage (.deal .this (.targetSlot tIdx) .chosenX {})
        let damagedCreatures : ObjectExpr := .filter (.stepObjects vDmg) (.hasType .creature)
        let loseI : Instruction :=
          .installEffect (.applyContinuous .untilEndOfTurn damagedCreatures (.loseKeywords #[.simple .indestructible]))
        let exileI : Instruction :=
          .installEffect (.applyReplacement .untilEndOfTurn (.exileInsteadOfDying { zones := .battlefield, pred := .all #[.sameAs (.stepVar vDmg), .hasType .creature] } none))
        let condI : Instruction :=
          .ifCond (.exists damagedCreatures) (.seq #[loseI, exileI]) .noop
        return some {
          ctx := { ctx2 with lastSubject? := some (.target tIdx), lastActionVar? := some vDmg }
          steps := steps.push (none, .bind vDmg dmgI condI)
          idx := idx + 3
        }

  -- 3. `Declaration in Stone`: exile target creature and all other creatures its controller controls
  -- with the same name as that creature; that player investigates for each nontoken creature exiled this way.
  if sLow == "exile target creature and all other creatures its controller controls with the same name as that creature" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "that player investigates for each nontoken creature exiled this way" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.hasType .creature) }
        let (vEx, ctx2) := ctx1.allocVar
        let ctrlExpr : PlayerExpr := .controllerOf (.target tIdx)
        let sameCtrl : PlayerFilter := { relation := .anyPlayer, pred := .matchesExpr ctrlExpr }
        let exObjs : ObjectExpr := .union #[
          .target tIdx,
          .inZones .battlefield (.all #[
            .otherThan (.target tIdx),
            .hasType .creature,
            .controlledBy sameCtrl,
            .shares .name (.target tIdx)
          ])
        ]
        let exI : Instruction := .moveZone exObjs .exile .exile {}
        let cntExpr : ValueExpr :=
          .aggregate .count .one
            (.filter (.filter (.stepObjects vEx) (.inZone .exile)) (.all #[.isToken false, .hasType .creature]))
        let invI : Instruction :=
          .create (.tokens ctrlExpr cntExpr (.predefined .clue #[]) { isInvestigate := true })
        return some {
          ctx := { ctx2 with lastSubject? := some (.target tIdx), lastPlayer? := some ctrlExpr, lastActionVar? := some vEx }
          steps := steps.push (none, .bind vEx exI invI)
          idx := idx + 2
        }

  -- 4. `Pick the Brain`: target opponent reveals hand; choose nonland card and exile it;
  -- Delirium — search that player's GY, hand, and library for any number of cards with the same name as the exiled card, exile them, shuffle.
  if sLow == "target opponent reveals their hand" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "you choose a nonland card from it and exile that card" &&
          s2 == "if there are four or more card types among cards in your graveyard, search that player's graveyard, hand, and library for any number of cards with the same name as the exiled card, exile those cards, then that player shuffles" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
        let (vEx, ctx2) := ctx1.allocVar
        let exI : Instruction :=
          .moveZone (.inZones (.handOf (.target tIdx)) (.not (.hasType .land))) .exile .exile {
            choice? := some { chooser := .player .you, count := .exact (.const 1), revealFirst := true }
          }
        let srchI : Instruction := .player (.searchLibrary {
          searcher := .you
          zones := { zones := #[.graveyard, .hand, .library], owner := .ofPlayer (.target tIdx) }
          filter := .shares .name (.stepObjects vEx)
          count := .anyNumber
          reveal := false
          dest := .exile
          mods := {}
          shuffle := true
          mandatoryLibrary := true
        })
        return some {
          ctx := { ctx2 with lastPlayer? := some (.target tIdx), lastActionVar? := some vEx }
          steps := steps.push (none, .bind vEx exI (.ifCond deliriumCond srchI .noop))
          idx := idx + 3
        }

  -- 5. `Invasive Surgery`: counter target sorcery spell;
  -- Delirium — search GY, hand, and library of that spell's controller for any number of cards with the same name as that spell, exile them, shuffle.
  if sLow == "counter target sorcery spell" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "if there are four or more card types among cards in your graveyard, search the graveyard, hand, and library of that spell's controller for any number of cards with the same name as that spell, exile those cards, then that player shuffles" then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .stack (.all #[.isSpell, .hasType .sorcery])
        }
        let ctrI : Instruction := .stack (.counterStack (.target tIdx))
        let srchI : Instruction := .player (.searchLibrary {
          searcher := .you
          zones := { zones := #[.graveyard, .hand, .library], owner := .ofPlayer (.controllerOf (.target tIdx)) }
          filter := .shares .name (.target tIdx)
          count := .anyNumber
          reveal := false
          dest := .exile
          mods := {}
          shuffle := true
          mandatoryLibrary := true
        })
        return some {
          ctx := { ctx1 with lastSubject? := some (.target tIdx) }
          steps := steps.push (none, .seq #[ctrI, .ifCond deliriumCond srchI .noop])
          idx := idx + 2
        }

  -- 6. `Sin Prodder`: reveal top card; any opponent may have you put it into your graveyard to take MV damage; otherwise put it into hand.
  if sLow == "reveal the top card of your library" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (replaceCardNameOutsideQuotes (sents[idx + 2]'(by omega)) cardName "this permanent"))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      if s1 == "any opponent may have you put that card into your graveyard" &&
          (s2 == "if a player does, this creature deals damage to that player equal to that card's mana value" ||
           s2 == "if a player does, this permanent deals damage to that player equal to that card's mana value") &&
          s3 == "otherwise, put that card into your hand" then
        return some {
          ctx := ctx
          steps := steps.push (none, .player (.revealTopOpponentMayMillForDamage .this .you))
          idx := idx + 4
        }

  return none

/-- ONC (Phyrexia: All Will Be One Commander) multi-sentence idioms (`Chiss-Goria, Forge Tyrant`,
`Call the Coppercoats`, `Geth's Summons`, `Glissa's Retriever`, `Goldwardens' Gambit`,
`Hate Mirage`, `Phyresis Outbreak`, `Synthesis Pod`, `Wurmquake`). -/
@[noinline] private def tryParseOncMultiSentenceIdiom? (cardName : String) (sents : Array String)
    (sl : LowerSlice) (st : EffectLoopState) : Option EffectLoopState := Id.run do
  let { ctx, steps, idx } := st
  let sLow := sl.low
  let selfNorm := lower (cleanClause (replaceCardNameOutsideQuotes sl.orig cardName "this permanent"))
  let _ := selfNorm

  -- 1. `Chiss-Goria, Forge Tyrant`: exile top 5; may cast up to 1 artifact spell from among them this turn; if you do, it has affinity for artifacts
  if sLow == "exile the top five cards of your library" || sLow == "exile the top 5 cards of your library" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if (s1 == "you may cast an artifact spell from among them this turn" ||
          s1 == "you may cast up to 1 of artifact spells from among those cards until end of turn") &&
          s2 == "if you do, it has affinity for artifacts" then
        let (vEx, ctx1) := ctx.allocVar
        let exI : Instruction := .moveZone (.topOfLibrary .you (.const 5)) .exile .exile {}
        let affKw : KeywordAbility :=
          .affinity { zones := .battlefield, pred := .all #[.hasType .artifact, .controlledBy .you] }
        let castI : Instruction := .stack (.mayCastOrPlay (.stepObjects vEx) {
          duration := .untilEndOfTurn
          landsAllowed := false
          maxCasts? := some 1
          filter? := some (.hasType .artifact)
          grantKeywords := #[affKw]
        })
        return some {
          ctx := { ctx1 with lastActionVar? := some vEx }
          steps := steps.push (none, .bind vEx exI castI)
          idx := idx + 3
        }

  -- 2. `Call the Coppercoats`: choose any number of target opponents; create X 1/1 white Human Soldier tokens where X is creatures those opponents control
  if sLow == "choose any number of target opponents" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "create x 1/1 white human soldier creature tokens, where x is the number of creatures those opponents control" ||
          s1 == "create a number of 1/1 white human soldier creature tokens equal to the number of creatures those opponents control" ||
          s1 == "create a number of 1/1 white human soldier creature tokens equal to the number of creatures those players control" ||
          (s1.startsWith "create " && s1.contains "1/1 white human soldier creature token" &&
            (s1.contains "creatures those opponents control" || s1.contains "creatures those players control" ||
              s1.contains "creatures target opponent controls" || s1.contains "creatures any number of target opponents control")) then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent, count := .anyNumber }
        let soldierTok : TokenSpec := .custom {
          types := #[.creature], subtypes := #[.human, .soldier], colors := ColorSet.singleton .white,
          power? := some (.const 1), toughness? := some (.const 1)
        }
        let cnt : ValueExpr :=
          .aggregate .count .one (.inZones .battlefield (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr .allTargets }]))
        return some {
          ctx := { ctx1 with lastPlayer? := some (.target tIdx) }
          steps := steps.push (none, .create (.tokens .you cnt soldierTok {}))
          idx := idx + 2
        }
  if sLow.startsWith "create " && sLow.contains "1/1 white human soldier creature token" &&
      sLow.contains "creatures any number of target opponents control" then
    let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent, count := .anyNumber }
    let soldierTok : TokenSpec := .custom {
      types := #[.creature], subtypes := #[.human, .soldier], colors := ColorSet.singleton .white,
      power? := some (.const 1), toughness? := some (.const 1)
    }
    let cnt : ValueExpr :=
      .aggregate .count .one (.inZones .battlefield (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr .allTargets }]))
    return some {
      ctx := { ctx1 with lastPlayer? := some (.target tIdx) }
      steps := steps.push (none, .create (.tokens .you cnt soldierTok {}))
      idx := idx + 1
    }

  -- 3. `Geth's Summons`: return up to 1 target creature card from your GY; Corrupted — for each opponent with 3+ poison as you cast, put up to 1 target creature card from that player's GY onto battlefield under your control
  if sLow == "return up to one target creature card from your graveyard to the battlefield" ||
      sLow == "return up to one target creature card from your graveyard onto the battlefield under your control" ||
      sLow == "put up to one target creature card from your graveyard onto the battlefield under your control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "for each opponent who has three or more poison counters as you cast this spell, put up to one target creature card from that player's graveyard onto the battlefield under your control" ||
          (s1.startsWith "for each opponent who has " && s1.contains "poison counters" &&
            s1.contains "creature card" && s1.contains "onto the battlefield under your control") then
        let crCardPred : ObjectPred := .all #[.hasType .creature, .isKind .card]
        let (t0, ctx1) := ctx.pushTargetSlot { domain := .object .yourGraveyard crCardPred, count := .upTo 1 }
        let poisOpp : PlayerFilter := { relation := .opponent, pred := .metric .poisonCounters .ge (.const 3) }
        let (_, ctx2) := ctx1.pushTargetSlot {
          domain := .object { zones := #[.graveyard], owner := .matching .thatPlayer } crCardPred
          count := .upTo 1
          forEach? := some poisOpp
        }
        let body : Instruction := .seq #[
          .moveZone (.target t0) (.battlefield .controller) .put {},
          .moveZone (.filter .allTargets (.ownedBy .opponent)) (.battlefield .controller) .put {}
        ]
        return some { ctx := ctx2, steps := steps.push (none, body), idx := idx + 2 }

  -- 4. `Glissa's Retriever`: exile it; when you do, return up to X target cards from your graveyard to your hand, where X is opponents with 3+ poison counters
  if sLow == "exile it" || sLow == "exile this permanent" || sLow == "exile this creature" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "when you do, return up to x target cards from your graveyard to your hand, where x is the number of opponents who have three or more poison counters" ||
          ((s1.startsWith "when you do, return up to x target card" || s1.startsWith "if you do, when you do, return up to x target card") &&
            s1.contains "graveyard" && s1.contains "hand" && s1.contains "poison counters") then
        let (vEx, ctx1) := ctx.allocVar
        let poisOppCnt : ValueExpr :=
          .playerMetric .one (.matching .opponent (.metric .poisonCounters .ge (.const 3)))
        let reflAb : TriggeredAbility := {
          word := .when
          pattern := .thisEnters
          effect := {
            targets := { slots := #[{
              domain := .object .yourGraveyard (.isKind .card)
              count := .upToX
              xBound? := some poisOppCnt
            }] }
            body := .moveZone (.target 0) (.hand .owner) .returnToHand {}
          }
        }
        return some {
          ctx := { ctx1 with lastActionVar? := some vEx }
          steps := steps.push (none, .bind vEx (.moveZone .this .exile .exile {}) (.ifCond (.stepSucceeded vEx) (.queueReflexiveTrigger reflAb) .noop))
          idx := idx + 2
        }

  -- 5. `Goldwardens' Gambit`: create five 2/2 red Rebel tokens with haste until EOT; for each of those tokens, may attach an Equipment you control to it
  if sLow == "create five 2/2 red rebel creature tokens" ||
      sLow == "create five 2/2 red rebel creature tokens that gain haste until end of turn" then
    let mkGambit (consumed : Nat) : EffectLoopState :=
      let (vTok, ctx1) := ctx.allocVar
      let rebelTok : TokenSpec := .custom {
        types := #[.creature], subtypes := #[.rebel], colors := ColorSet.singleton .red,
        power? := some (.const 2), toughness? := some (.const 2)
      }
      let createI : Instruction := .create (.tokens .you (.const 5) rebelTok { grantKeywordsUntilEot := #[.simple .haste] })
      let attI : Instruction := .permanent (.attach (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .controlledBy .you])) (.stepObjects vTok) true)
      { ctx := { ctx1 with lastActionVar? := some vTok }, steps := steps.push (none, .bind vTok createI attI), idx := idx + consumed }
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if s1 == "they gain haste until end of turn" &&
          s2 == "for each of those tokens, you may attach an equipment you control to it" then
        return some (mkGambit 3)
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "for each of those tokens, you may attach an equipment you control to it" ||
          (s1.startsWith "attach equipment you control to " && s1.contains "may") ||
          s1 == "you may attach an equipment you control to those tokens" ||
          s1 == "you may attach an equipment you control to those permanents" ||
          s1 == "you may attach an equipment you control to those objects" then
        return some (mkGambit 2)

  -- 6. `Hate Mirage`: choose up to two target creatures you don't control; for each, create a token copy that gains haste and exiles at next end step
  if sLow == "choose up to two target creatures you don't control" then
    if h3 : idx + 3 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      if s1 == "for each of those creatures, create a token that's a copy of that creature" &&
          s2 == "those tokens gain haste" &&
          s3 == "exile them at the beginning of the next end step" then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)])
          count := .upTo 2
        }
        let (vEach, ctx2) := ctx1.allocLoopVar
        let body : Instruction := .forEach (.eachObject (.target tIdx)) vEach
          (.create (.tokens .you (.const 1) (.copyOf (.stepObjects vEach) #[])
            { grantKeywordsIndefinite := #[.simple .haste], delayedAction? := some .exileAtEndStep }))
        return some { ctx := { ctx2 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, body), idx := idx + 4 }
  if sLow == "for each up to two target creatures you don't control, create a token that's a copy of it" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      if (s1 == "that token gains haste" || s1 == "those tokens gain haste") &&
          s2 == "exile them at the beginning of the next end step" then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)])
          count := .upTo 2
        }
        let (vEach, ctx2) := ctx1.allocLoopVar
        let body : Instruction := .forEach (.eachObject (.target tIdx)) vEach
          (.create (.tokens .you (.const 1) (.copyOf (.stepObjects vEach) #[])
            { grantKeywordsIndefinite := #[.simple .haste], delayedAction? := some .exileAtEndStep }))
        return some { ctx := { ctx2 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, body), idx := idx + 3 }

  -- 7. `Phyresis Outbreak`: each opponent gets a poison counter; then for each opponent, creatures that player controls get -N/-N until EOT where N is their poison counters
  if sLow == "each opponent gets a poison counter" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "then each creature your opponents control gets -1/-1 until end of turn for each poison counter its controller has" ||
          ((s1.startsWith "for each opponent, creatures that player controls get " ||
            s1.startsWith "for each an opponent, creatures that player controls get ") &&
            s1.contains "poison counters" && s1.contains "until end of turn") then
        let (vOpp, ctx1) := ctx.allocLoopVar
        let negPois : ValueExpr := .binary .mul (.const (-1)) (.playerMetric (.counterCount .poison) (.stepPlayers vOpp))
        let debuffI : Instruction :=
          .forEach (.eachPlayer .opponent) vOpp
            (.installEffect (.applyContinuous .untilEndOfTurn
              (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers vOpp))]))
              (.modifyPT negPois negPois)))
        return some {
          ctx := ctx1
          steps := steps.push (none, .seq #[.player (.giveCounters .opponents .poison (.const 1)), debuffI])
          idx := idx + 2
        }

  -- 8. `Synthesis Pod`: target opponent reveals until MV = 1 + cost-exiled spell's MV; exile that card, shuffle, may cast now without paying mana cost
  if (sLow == "target opponent reveals cards from the top of their library until they reveal a card with mana value equal to 1 plus the exiled spell's mana value" ||
      (sLow.startsWith "reveal cards from the top of target opponent's library until you reveal " &&
        sLow.contains "1 plus" && sLow.contains "mana value")) then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let mkPod (consumed : Nat) : EffectLoopState :=
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
        let (vRev, ctx2) := ctx1.allocVar
        let (vEx, ctx3) := ctx2.allocVar
        let mvPred : ObjectPred :=
          .stat .manaValue .eq (.binary .add (.const 1) (.objectStat .manaValue .costPaidObjects)) false
        let revI : Instruction := .player (.inspectLibrary {
          source := .revealUntil (.target tIdx) mvPred (.const 1) false
          action := .none
          rest := .leaveInPlace
          chooser := .you
        })
        let exI : Instruction := .moveZone (.filter (.stepObjects vRev) mvPred) .exile .exile {}
        let shufI : Instruction := .player (.shuffle (.target tIdx))
        let castI : Instruction := .stack (.mayCastOrPlay (.stepObjects vEx) {
          duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true
        })
        { ctx := { ctx3 with lastPlayer? := some (.target tIdx), lastActionVar? := some vEx }
          steps := steps.push (none, .bind vRev revI (.bind vEx exI (.seq #[shufI, castI])))
          idx := idx + consumed }
      if s1 == "exile that card, then that player shuffles" &&
          s2 == "you may cast that exiled card without paying its mana cost" then
        return some (mkPod 3)
      if h3 : idx + 3 < sents.size then
        let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
        if s1.startsWith "exile those cards matching " && s2 == "that player shuffles" &&
            s3.startsWith "you may cast " && s3.contains "without paying" then
          return some (mkPod 4)

  -- 9. `Wurmquake`: create an X/X green Phyrexian Wurm with trample and toxic 1 (X = mana spent); then for each opponent with 3+ poison, create another one of those tokens
  if sLow == "create an x/x green phyrexian wurm creature token with trample and toxic 1, where x is the amount of mana spent to cast this spell" ||
      (sLow.startsWith "create a " && sLow.contains "mana spent to cast" &&
        sLow.contains "green phyrexian wurm creature token" && sLow.contains "trample" && sLow.contains "toxic 1") then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      if s1 == "then for each opponent with three or more poison counters, you create another one of those tokens" ||
          (s1.startsWith "create a number of " && s1.contains "green phyrexian wurm creature token" &&
            s1.contains "poison counters") then
        let manaSpentV : ValueExpr := .manaSpent .this false false none false
        let wurmTok : TokenSpec := .custom {
          types := #[.creature], subtypes := #[.phyrexian, .wurm], colors := ColorSet.singleton .green,
          power? := some manaSpentV, toughness? := some manaSpentV,
          keywords := #[.simple .trample, .toxic 1]
        }
        let poisOppCnt : ValueExpr :=
          .playerMetric .one (.matching .opponent (.metric .poisonCounters .ge (.const 3)))
        let body : Instruction := .seq #[
          .create (.tokens .you (.const 1) wurmTok {}),
          .create (.tokens .you poisOppCnt wurmTok {})
        ]
        return some { ctx, steps := steps.push (none, body), idx := idx + 2 }

  return none

@[noinline] private def tryParseJ22MultiSentenceIdiom? (_qp : QuotedAbilityParsers)
    (cardName : String) (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 1. `Karn Liberated`: `"Restart the game, leaving in exile all non-Aura permanent cards exiled with <self>. Then put those cards onto the battlefield under your control."`
  if let some keepRest := sl.dropPrefixLow? "restart the game, leaving in exile all " then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "then put those cards onto the battlefield under your control" ||
          s1 == "put those cards onto the battlefield under your control" then
        let kNorm := lower (cleanClause (replaceCardNameOutsideQuotes keepRest cardName "this permanent"))
        if kNorm.startsWith "non-aura permanent cards exiled with " then
          let keepExpr : ObjectExpr :=
            .filter (.linkedExile .this) (.all #[.not (.hasSubtype (.literal .aura)), .isKind .permanentCard])
          return some {
            ctx
            steps := steps.push (none, .turn (.restartGame (some keepExpr) (some .you)))
            idx := idx + 2
          }

  -- 2. `Master of the Wild Hunt`: `"Tap all untapped Wolf creatures you control. Each Wolf tapped this way deals damage equal to its power to target creature. That creature deals damage equal to its power divided as its controller chooses among any number of those Wolves."`
  if sLow == "tap all untapped wolf creatures you control" then
    if h2 : idx + 2 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause sents[idx + 2])
      if s1 == "each wolf tapped this way deals damage equal to its power to target creature" &&
          s2 == "that creature deals damage equal to its power divided as its controller chooses among any number of those wolves" then
        let wolfPool : ObjectExpr :=
          .inZones .battlefield (.all #[.hasType .creature, .hasSubtype (.literal .wolf), .tapped false, .controlledBy .you])
        let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.hasType .creature) }
        let (vTap, ctx2) := ctx1.allocVar
        let tapI : Instruction := .permanent (.setTapped wolfPool true none)
        let dmg1 : Instruction := .damage (.eachDealsPowerTo (.stepObjects vTap) (.targetSlot slotIdx))
        let dmg2 : Instruction := .damage (.dealDividedAtResolution (.target slotIdx) (.controllerOf (.target slotIdx)) (.stepObjects vTap) (.objectStat .power (.target slotIdx)))
        return some {
          ctx := ctx2
          steps := steps.push (some vTap, tapI) |>.push (none, dmg1) |>.push (none, dmg2)
          idx := idx + 3
        }

  -- 3. `Multiple Choice`: `"If X is 1, scry 1, then draw a card. If X is 2, you may choose a player. They return a creature they control to its owner's hand. If X is 3, create a 4/4 blue and red Elemental creature token. If X is 4 or more, do all of the above."`
  if sLow == "if x is 1, scry 1, then draw a card" then
    if h4 : idx + 4 < sents.size then
      let s1 := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2 := lower (cleanClause (sents[idx + 2]'(by omega)))
      let s3 := lower (cleanClause (sents[idx + 3]'(by omega)))
      let s4 := lower (cleanClause sents[idx + 4])
      if s1 == "if x is 2, you may choose a player" &&
          s2 == "they return a creature they control to its owner's hand" &&
          s3 == "if x is 3, create a 4/4 blue and red elemental creature token" &&
          s4 == "if x is 4 or more, do all of the above" then
        let (vCh, ctx1) := ctx.allocVar
        let c1 : Condition := .any #[.cmp .eq .chosenX (.const 1), .cmp .ge .chosenX (.const 4)]
        let c2 : Condition := .any #[.cmp .eq .chosenX (.const 2), .cmp .ge .chosenX (.const 4)]
        let c3 : Condition := .any #[.cmp .eq .chosenX (.const 3), .cmp .ge .chosenX (.const 4)]
        let b1 : Instruction := .seq #[.player (.scry .you (.const 1)), .player (.drawCards .you (.const 1))]
        let retI : Instruction := .moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers vCh))])) (.hand .owner) .returnToHand {
          choice? := some { chooser := .player (.stepPlayers vCh), count := .exact (.const 1) }
        }
        let b2 : Instruction := .optional .you none (.bind vCh (.player (.choose .you .player)) retI) .noop
        let elemTok : TokenSpec := .custom {
          types := #[.creature], subtypes := #[.elemental],
          colors := ColorSet.ofList [.blue, .red],
          power? := some (.const 4), toughness? := some (.const 4)
        }
        let b3 : Instruction := .create (.tokens .you (.const 1) elemTok {})
        return some {
          ctx := ctx1
          steps := steps.push (none, .ifCond c1 b1 .noop) |>.push (none, .ifCond c2 b2 .noop) |>.push (none, .ifCond c3 b3 .noop)
          idx := idx + 5
        }

  -- 4. `Ogre Battlecaster`: `"you may cast target instant or sorcery card from/in your graveyard by paying {R}{R} in addition to its other costs. If that spell would be put into a graveyard, exile it instead. When you cast that spell, this creature gets +X/+0 until end of turn, where X is that spell's mana value."`
  if sLow.startsWith "you may cast target " && sLow.contains " by paying " && sLow.contains " in addition to " then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Clean := cleanClause sents[idx + 2]
      if (s1Low == "if that spell would be put into a graveyard, exile it instead" ||
          s1Low == "if a spell cast this way would be put into a graveyard, exile it instead") then
        if let some reflBodyStr := (dropPrefixCI? s2Clean "when you cast that spell, ").orElse
            (fun _ => dropPrefixCI? s2Clean "when you do, ") then
          if let some (castObj, gpp, ctx1) := parseGrantPlayPermClause? ctx sl.orig then
            let (vCast, ctx2) := ctx1.allocVar
            let rLow := lower (cleanClause (replaceCardNameOutsideQuotes reflBodyStr cardName "this permanent"))
            if (rLow.startsWith "this creature gets +x/+0 until end of turn, where x is that spell's mana value" ||
                rLow.startsWith "this permanent gets +x/+0 until end of turn, where x is that spell's mana value") then
              let reflBody : Instruction :=
                .installEffect (.applyContinuous .untilEndOfTurn .this
                  (.modifyPT (.objectStat .manaValue (.stepObjects vCast)) (.const 0)))
              let reflInstr : Instruction := mkReflexiveWhenYouDo { targets := .none, body := reflBody }
              let castI : Instruction := .stack (.mayCastOrPlay castObj { gpp with exileOnResolveInstead := true })
              return some {
                ctx := ctx2
                steps := steps.push (some vCast, castI) |>.push (none, .ifCond (.stepSucceeded vCast) reflInstr .noop)
                idx := idx + 3
              }

  -- 4b. `Magnanimous Magistrate`: `"you may remove that many <k> counters from this creature/permanent. If you do, return that card to the battlefield under its owner's control."`
  -- (and canonical `"you may remove X <k> counters from this permanent, where X is that object's mana value. If you do, return that card to the battlefield under its owner's control."`)
  if let some remTail0 := (sl.dropPrefixLow? "you may remove that many ").orElse
      (fun _ => sl.dropPrefixLow? "you may remove x ") then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "if you do, return that card to the battlefield under its owner's control" ||
          s1Low == "if you do, return that card onto the battlefield under its owner's control" then
        let remTail := (splitFirstUnquotedCI? remTail0 ", where x is ").map Prod.fst |>.getD remTail0
        if let some (kPart, onPart) := splitFirstUnquotedCI? remTail " counters from " then
          if DiscourseCtx.isSelfPhrase onPart then
            let kWords := (splitWordsRaw kPart).toList.map lower
            if let some (k, consumed) := CounterKind.ofPrefix kWords then
              if consumed == kWords.length then
                let cost := CostSpec.ofItem (.removeCounters (.count (.objectStat .manaValue .triggerSubject)) (some k) .self)
                let retI := Instruction.moveZone .triggerSubject (.battlefield .owner) .returnToHand {}
                return some {
                  ctx
                  steps := steps.push (none, .optional .you (some cost) retI .noop)
                  idx := idx + 2
                }

  -- 5. `Savage Punch`: `"Target creature you control fights target creature you don't control. [Ferocious — ]The creature you control gets +2/+2 until end of turn before it fights if you control a creature with power 4 or greater."`
  if sLow == "target creature you control fights target creature you don't control" then
    if h1 : idx + 1 < sents.size then
      let s1Raw := cleanClause sents[idx + 1]
      let (_, s1NoLbl) := extractLeadingLabel s1Raw
      let s1Low := lower s1NoLbl
      if s1Low == "the creature you control gets +2/+2 until end of turn before it fights if you control a creature with power 4 or greater" then
        let (s0, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you]) }
        let (s1, ctx2) := ctx1.pushTargetSlot { domain := .object .battlefield (.all #[.hasType .creature, .not (.controlledBy .you)]) }
        let ferocCond : Condition := .exists (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .stat .power .ge (.const 4) false]))
        let buffI : Instruction := .ifCond ferocCond (.installEffect (.applyContinuous .untilEndOfTurn (.target s0) (.modifyPT (.const 2) (.const 2)))) .noop
        let fightI : Instruction := .damage (.fight (.target s0) (.target s1) false)
        return some {
          ctx := ctx2
          steps := steps.push (none, buffI) |>.push (none, fightI)
          idx := idx + 2
        }

  return none

@[noinline] private def tryParseBroMultiSentenceIdiom? (_qp : QuotedAbilityParsers)
    (_cardName : String) (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low

  -- 1. `Clay Champion` (ability 2): `"Choose up to two other target creatures you control. For each {W}{W} spent to cast this creature, put a +1/+1 counter on each of them."`
  if sLow == "choose up to two other target creatures you control" then
    if h1 : idx + 1 < sents.size then
      let s1 := lower (cleanClause sents[idx + 1])
      if s1 == "for each {w}{w} spent to cast this creature, put a +1/+1 counter on each of them" ||
          s1 == "for each {w}{w} spent to cast this permanent, put a +1/+1 counter on each of them" then
        let (_, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.otherThan .this, .hasType .creature, .controlledBy .you])
          count := .upTo 2
        }
        let mult : ValueExpr := .binary .divFloor (.manaSpent .this false false none false (some (.literal .white))) (.const 2)
        let body : Instruction := .permanent (.modifyCounters (.put .plusOnePlusOne mult) .allTargets none)
        return some { ctx := { ctx1 with lastSubject? := some .allTargets }, steps := steps.push (none, body), idx := idx + 2 }

  -- 2. `Dreams of Steel and Oil`: `"<who> reveals their hand. You choose <handPred> card from it, then choose <gyPred> card from their graveyard. Exile the chosen cards."`
  if let some whoStr := sl.dropSuffixLow? " reveals their hand" then
    if h2 : idx + 2 < sents.size then
      let s1 := cleanClause (sents[idx + 1]'(by omega))
      let s2Low := lower (cleanClause sents[idx + 2])
      if s2Low == "exile the chosen cards" then
        if let some afterYouCh := dropPrefixCI? s1 "you choose " then
          if let some (hpRaw, gyTail) := splitFirstUnquotedCI? afterYouCh " from it, then choose " then
            if let some gpRaw := dropSuffixCI? gyTail " from their graveyard" then
              let stripCard (p : ObjectPred) : ObjectPred :=
                match p with
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
                | other => other
              match parsePlayerWithCtx ctx whoStr, parseNounPhrase hpRaw, parseNounPhrase gpRaw with
              | some (who, ctx1), some hNp, some gNp =>
                let body : Instruction := .player (.revealHandChooseAndGraveyardExile who (stripCard hNp.filter.pred) (stripCard gNp.filter.pred))
                return some { ctx := { ctx1 with lastPlayer? := some who }, steps := steps.push (none, body), idx := idx + 3 }
              | _, _, _ => pure ()

  -- 3. `Hostile Negotiations`: `"Exile the top <N> cards of your library in a face-down pile, then exile the top <N> cards of your library in another face-down pile. Look at the cards in each pile, then turn a pile of your choice face up. <chooser> chooses one of those piles. Put that pile <d1> and the other <d2>."`
  if let some pileRest := sl.dropPrefixLow? "exile the top " then
    if let some (nStr, tailPile) := splitFirstUnquotedCI? pileRest " cards of your library in a face-down pile, then exile the top " then
      if let some n2Str := dropSuffixCI? tailPile " cards of your library in another face-down pile" then
        if h3 : idx + 3 < sents.size then
          let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
          let s2 := cleanClause (sents[idx + 2]'(by omega))
          let s3 := cleanClause sents[idx + 3]
          if s1Low == "look at the cards in each pile, then turn a pile of your choice face up" then
            if let some chStr := dropSuffixCI? s2 " chooses one of those piles" then
              if let some putRest := dropPrefixCI? s3 "put that pile " then
                if let some (d1Str, d2Str) := splitFirstUnquotedCI? putRest " and the other " then
                  let chooser? : Option PlayerExpr :=
                    let cl := lower (cleanClause chStr)
                    if cl == "an opponent" then some .opponents
                    else (parsePlayerWithCtx ctx chStr).map Prod.fst
                  match parseNatWord? nStr, parseNatWord? n2Str, chooser?, parseDestZoneWithMods? ctx d1Str, parseDestZoneWithMods? ctx d2Str with
                  | some n, some n2, some chooser, some (d1, _, _), some (d2, _, _) =>
                    if n == n2 then
                      let body : Instruction := .player (.twoFaceDownPilesTurnOneUp n chooser d1 d2)
                      return some { ctx, steps := steps.push (none, body), idx := idx + 4 }
                  | _, _, _, _, _ => pure ()

  -- 4. `Fateful Handoff`: `"Draw cards equal to the mana value of target artifact or creature you control. An opponent gains control of that permanent."`
  if sLow == "draw cards equal to the mana value of target artifact or creature you control" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "an opponent gains control of that permanent" then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.any #[.hasType .artifact, .hasType .creature], .controlledBy .you])
        }
        let (vOpp, ctx2) := ctx1.allocVar
        let drawI : Instruction := .player (.drawCards .you (.objectStat .manaValue (.target tIdx)))
        let donateI : Instruction := .bind vOpp (.player (.choose .you .opponent))
          (.installEffect (.applyContinuous .indefinite (.target tIdx) (.gainControl (.stepPlayers vOpp))))
        return some {
          ctx := { ctx2 with lastSubject? := some (.target tIdx) }
          steps := steps.push (none, drawI) |>.push (none, donateI)
          idx := idx + 2
        }
  -- Rendered round-trip form for `Fateful Handoff`:
  -- `"Draw target artifact or creature you control's mana value cards. Choose an opponent; that player gains control of it."`
  if sLow == "draw target artifact or creature you control's mana value cards" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "choose an opponent; that player gains control of it" ||
          s1Low == "choose an opponent; that player gains control of that permanent" then
        let (tIdx, ctx1) := ctx.pushTargetSlot {
          domain := .object .battlefield (.all #[.any #[.hasType .artifact, .hasType .creature], .controlledBy .you])
        }
        let (vOpp, ctx2) := ctx1.allocVar
        let drawI : Instruction := .player (.drawCards .you (.objectStat .manaValue (.target tIdx)))
        let donateI : Instruction := .bind vOpp (.player (.choose .you .opponent))
          (.installEffect (.applyContinuous .indefinite (.target tIdx) (.gainControl (.stepPlayers vOpp))))
        return some {
          ctx := { ctx2 with lastSubject? := some (.target tIdx) }
          steps := steps.push (none, drawI) |>.push (none, donateI)
          idx := idx + 2
        }

  -- 5a. `The Brothers' War` Chapter II: `"Choose two target players. Until your next turn, each creature they control attacks the other chosen player each combat if able."`
  if sLow == "choose two target players" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "until your next turn, each creature they control attacks the other chosen player each combat if able" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .player .any, count := .exact 2 }
        let aff : ObjectExpr := .inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.target tIdx))])
        let instr : Instruction := .installEffect (.applyContinuous (.untilNextTurnOf .you) aff
          (.applyRule (.combat (.attacksEachCombatIfAble .self (some .otherChosenPlayer)))))
        return some { ctx := { ctx1 with lastPlayer? := some (.target tIdx) }, steps := steps.push (none, instr), idx := idx + 2 }

  -- 5a2. `March of Progress`: `"Choose target <permanent>. For each creature chosen this way, create a token that's a copy of it."`
  if let some tgtPhrase := sl.dropPrefixLow? "choose " then
    if (lower tgtPhrase).contains "target " then
      if h1 : idx + 1 < sents.size then
        let s1 := cleanClause sents[idx + 1]
        let s1Low := lower s1
        if s1Low == "for each creature chosen this way, create a token that's a copy of it" ||
            s1Low == "for each permanent chosen this way, create a token that's a copy of it" then
          if let some slot := parseTargetSlot tgtPhrase then
            let (tIdx, ctx1) := ctx.pushTargetSlot slot
            let instr : Instruction := .create (.tokens .you (.const 1) (.copyOf (.target tIdx) #[]) { copyEachSource := true })
            return some { ctx := { ctx1 with lastSubject? := some (.target tIdx) }, steps := steps.push (none, instr), idx := idx + 2 }

  -- 5. `Mishra's Command` (mode 1): `"Choose target player. They may discard up to X cards. Then they draw a card for each card discarded this way."`
  if sLow == "choose target player" then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause sents[idx + 2])
      if s1Low == "they may discard up to x cards" &&
          (s2Low == "then they draw a card for each card discarded this way" ||
           s2Low == "they draw a card for each card discarded this way") then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .player .any }
        let (vDisc, ctx2) := ctx1.allocVar
        let who : PlayerExpr := .target tIdx
        let discI : Instruction := .moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard
          { choice? := some { chooser := .player who, count := .upTo .chosenX } }
        let drawI : Instruction := .player (.drawCards who (.stepMetric .movedCount vDisc))
        return some {
          ctx := { ctx2 with lastPlayer? := some who }
          steps := steps.push (none, .bind vDisc discI drawI)
          idx := idx + 3
        }
  -- Rendered round-trip form for `Mishra's Command` (mode 1):
  if sLow == "target player discards up to x cards" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "that player draws the number of cards moved this way cards" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .player .any }
        let (vDisc, ctx2) := ctx1.allocVar
        let who : PlayerExpr := .target tIdx
        let discI : Instruction := .moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard
          { choice? := some { chooser := .player who, count := .upTo .chosenX } }
        let drawI : Instruction := .player (.drawCards who (.stepMetric .movedCount vDisc))
        return some {
          ctx := { ctx2 with lastPlayer? := some who }
          steps := steps.push (none, .bind vDisc discI drawI)
          idx := idx + 2
        }

  -- 5b. `Mishra, Claimed by Gix`: `"If <self> and a creature named Phyrexian Dragon Engine are attacking, and you both own and control them, exile them, then meld them into Mishra, Lost to Phyrexia. It enters tapped and attacking."`
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (condPart, meldPart) := splitFirstUnquotedCI? ifRest ", exile " then
      if (lower condPart).endsWith " are attacking, and you both own and control them" then
        if let some (exPart, meldName) := splitFirstUnquotedCI? meldPart ", then meld them into " then
          match parseInstrCondition? condPart _cardName, NamedMeldCard.ofName? meldName with
          | some cond, some meldCard =>
            let partnerPred? : Option ObjectPred :=
              if lower (cleanClause exPart) == "them" then
                match meldCard with
                | .mishraLostToPhyrexia => some (.all #[.combatRole .attacking, .hasType .creature, .named (.literal "Phyrexian Dragon Engine")])
                | _ => none
              else
                match splitFirstUnquotedCI? exPart " and " with
                | some (a, b) =>
                  if DiscourseCtx.isSelfPhrase (replaceCardNameOutsideQuotes a _cardName "this permanent") then
                    match parseNounPhrase b with
                    | some np => some np.filter.pred
                    | none => none
                  else none
                | none => none
            if let some pp := partnerPred? then
              let (tapped, attacking, extraCons) :=
                if h1 : idx + 1 < sents.size then
                  let s1Low := lower (cleanClause sents[idx + 1])
                  if s1Low == "it enters tapped and attacking" then (true, true, 1)
                  else if s1Low == "it enters tapped" then (true, false, 1)
                  else if s1Low == "it enters attacking" then (false, true, 1)
                  else (false, false, 0)
                else (false, false, 0)
              return some {
                ctx
                steps := steps.push (none, .ifCond cond (.permanent (.meld pp meldCard tapped attacking)) .noop)
                idx := idx + 1 + extraCons
              }
          | _, _ => pure ()

  -- 6. `Queen Kayla bin-Kroog`: `"Discard all the cards in your hand, then draw that many cards. You may choose an artifact or creature card with mana value 1 you discarded this way, then do the same for artifact or creature cards with mana values 2 and 3. Return those cards to the battlefield."`
  if sLow == "discard all the cards in your hand, then draw that many cards" then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause sents[idx + 2])
      if s1Low == "you may choose an artifact or creature card with mana value 1 you discarded this way, then do the same for artifact or creature cards with mana values 2 and 3" &&
          s2Low == "return those cards to the battlefield" then
        let (vDisc, ctx1) := ctx.allocVar
        let discI : Instruction := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard {}
        let drawI : Instruction := .player (.drawCards .you (.stepMetric .movedCount vDisc))
        let retI : Instruction := .moveZone (.stepObjects vDisc) (.battlefield .controller) .put {
          choice? := some {
            chooser := .controller
            count := .upTo (.const 3)
            filter? := some (.any #[.hasType .artifact, .hasType .creature])
            onePerManaValue := #[1, 2, 3]
          }
        }
        return some {
          ctx := ctx1
          steps := steps.push (none, .bind vDisc discI (.seq #[drawI, retI]))
          idx := idx + 3
        }
  -- Rendered round-trip form for `Queen Kayla bin-Kroog`:
  if sLow == "discard card in your hand" then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause sents[idx + 2])
      if s1Low == "draw the number of cards moved this way cards" &&
          s2Low.contains "up to one of each mana value 1, 2, 3" &&
          s2Low.contains "onto the battlefield under your control" then
        let (vDisc, ctx1) := ctx.allocVar
        let discI : Instruction := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard {}
        let drawI : Instruction := .player (.drawCards .you (.stepMetric .movedCount vDisc))
        let retI : Instruction := .moveZone (.stepObjects vDisc) (.battlefield .controller) .put {
          choice? := some {
            chooser := .controller
            count := .upTo (.const 3)
            filter? := some (.any #[.hasType .artifact, .hasType .creature])
            onePerManaValue := #[1, 2, 3]
          }
        }
        return some {
          ctx := ctx1
          steps := steps.push (none, .bind vDisc discI (.seq #[drawI, retI]))
          idx := idx + 3
        }

  -- 7. `Teferi, Temporal Pilgrim` (-12): `"Target opponent chooses a permanent they control and returns it to its owner's hand. Then they shuffle each nonland permanent they control into its owner's library."`
  if sLow == "target opponent chooses a permanent they control and returns it to its owner's hand" ||
      sLow == "return target opponent chooses one from permanent target player controls to its owner's hand" then
    if h1 : idx + 1 < sents.size then
      let s1Low := lower (cleanClause sents[idx + 1])
      if s1Low == "then they shuffle each nonland permanent they control into its owner's library" ||
          s1Low == "put nonland permanents that player controls on top of its owner's library, then shuffle" then
        let (tIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
        let opp : PlayerExpr := .target tIdx
        let retI : Instruction := .moveZone (.inZones .battlefield (.controlledBy (.ofExpr opp))) (.hand .owner) .returnToHand {
          choice? := some { chooser := .player opp, count := .exact (.const 1) }
        }
        let shufI : Instruction := .moveZone
          (.inZones .battlefield (.all #[.not (.hasType .land), .controlledBy (.ofExpr opp)]))
          (.library .owner .top) .put { shuffleAfter := true }
        return some {
          ctx := { ctx1 with lastPlayer? := some opp }
          steps := steps.push (none, retI) |>.push (none, shufI)
          idx := idx + 2
        }

  -- 8. `The Fall of Kroog` rendered round-trip form (preserving target slot 0 = opponent, slot 1 = land they control):
  if sLow == "destroy target land that player controls" then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause sents[idx + 2])
      if s1Low == "this permanent deals 3 damage to target opponent" &&
          s2Low == "this permanent deals 1 damage to each creature that player controls" then
        let (oppSlot, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
        let (landSlot, ctx2) := ctx1.pushTargetSlot {
          domain := .object .battlefield (.all #[.hasType .land, .controlledBy .thatPlayer])
        }
        let destI : Instruction := .moveZone (.target landSlot) .graveyard .destroy {}
        let dmg1 : Instruction := .damage (.deal .this (.players (.target oppSlot)) (.const 3) {})
        let dmg2 : Instruction := .damage (.deal .this (.objects (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .thatPlayer]))) (.const 1) {})
        return some {
          ctx := { ctx2 with lastPlayer? := some (.target oppSlot), lastSubject? := some (.target landSlot) }
          steps := steps.push (none, destI) |>.push (none, dmg1) |>.push (none, dmg2)
          idx := idx + 3
        }

  -- 9. `The Stone Brain`: `"Choose a card name. Search target opponent's graveyard, hand, and library for up to four cards with that name and exile them. That player shuffles, then draws a card for each card exiled from their hand this way."`
  if sLow == "choose a card name" then
    if h2 : idx + 2 < sents.size then
      let s1Low := lower (cleanClause (sents[idx + 1]'(by omega)))
      let s2Low := lower (cleanClause sents[idx + 2])
      let isStoneBrainOrig :=
        s1Low == "search target opponent's graveyard, hand, and library for up to four cards with that name and exile them" &&
        s2Low == "that player shuffles, then draws a card for each card exiled from their hand this way"
      let isStoneBrainRend :=
        s1Low == "search target opponent's graveyard and/or hand and/or library for up to four cards with the chosen name, exile those cards, then shuffle" &&
        s2Low == "that player draws the number of cards exiled from their hand this way cards"
      if isStoneBrainOrig || isStoneBrainRend then
        let (oppSlot, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
        let (vSrch, ctx2) := ctx1.allocVar
        let opp : PlayerExpr := .target oppSlot
        let chNameI : Instruction := .player (.choose .you .cardName)
        let srchI : Instruction := .player (.searchLibrary {
          searcher := .you
          zones := { zones := #[.graveyard, .hand, .library], owner := .ofPlayer opp }
          filter := .named .chosenOnSource
          count := .upTo (.const 4)
          reveal := false
          dest := .exile
          mods := {}
          shuffle := true
          mandatoryLibrary := true
        })
        let drawI : Instruction := .player (.drawCards opp (.stepMetric .movedFromHandCount vSrch))
        return some {
          ctx := { ctx2 with lastPlayer? := some opp }
          steps := steps.push (none, chNameI) |>.push (none, .bind vSrch srchI drawI)
          idx := idx + 3
        }

  -- `Blitzwing, Adaptive Assailant`: `"Choose <kw1> or <kw2> at random. <self> gains that ability until end of turn."`
  if let some restRand := sl.dropPrefixLow? "choose " then
    if let some kwStr := dropSuffixCI? restRand " at random" then
      let kwNorm := kwStr.replace ", or " ", " |>.replace " or " ", "
      let kwParts := kwNorm.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
      let kws := kwParts.filterMap parseKeywordAbility |>.toArray
      if kws.size ≥ 2 && kws.size == kwParts.length then
        if h1 : idx + 1 < sents.size then
          let s1Norm := cleanClause (replaceCardNameOutsideQuotes sents[idx + 1] ctx.cardName "this permanent")
          if let some objStr := (dropSuffixCI? s1Norm " gains that ability until end of turn").orElse
              (fun _ => dropSuffixCI? s1Norm " gain that ability until end of turn") then
            if let some (obj, ctx1) := parseObjWithCtx ctx objStr then
              return some {
                ctx := ctx1
                steps := steps.push (none, .player (.choose .you (.keyword kws (some obj) true)))
                idx := idx + 2
              }

  return none

/-- Multi-sentence idioms, library inspect/search sequences, multi-sentence
reflexive/delayed triggers, and `instead choose` target alt-domains (Sections 2a0–2e). -/
def tryParseMultiSentenceIdiom? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  if let some r := tryParseBroMultiSentenceIdiom? qp opts.cardName sents sl st then return some r
  if let some r := tryParseJ22MultiSentenceIdiom? qp opts.cardName sents sl st then return some r
  if let some r := tryParseOncMultiSentenceIdiom? opts.cardName sents sl st then return some r
  if let some r := tryParseOneMultiSentenceIdiom? opts.cardName sents sl st then return some r
  if let some r := tryParseSirMultiSentenceIdiom? opts.cardName sents sl st then return some r
  if let some r := tryParseMomMultiSentenceIdiom? opts.cardName sents sl st then return some r
  if let some r := tryParseMocMultiSentenceIdiom? sents sl st then return some r
  if let some r := tryParseMatMultiSentenceIdiom? sents sl st then return some r
  if let some r := tryParseCmmMultiSentenceIdiom? opts.cardName sents sl st then return some r
  if let some r := tryParseWocMultiSentenceIdiom? sents sl st then return some r
  if let some r := tryParseWoeMultiSentenceIdiom? sents sl st then return some r
  if let some r := tryParseWhoMultiSentenceIdiom? opts.cardName recParse opts sents sl st then return some r
  if let some r := tryParseLtcMultiSentenceIdiom? opts.cardName sents sl st then return some r
  if let some r := tryParseLtrMultiSentenceIdiom? opts.cardName sents sl st then return some r
  if let some r := tryParseLciMultiSentenceIdiom? sents sl st then return some r
  if let some r := tryParseMkcMultiSentenceIdiom? sents sl st then return some r
  if let some r := tryParseMkmMultiSentenceIdiom? sents sl st then return some r
  if let some r := tryParsePipMultiSentenceIdiom? sents sl st then return some r
  if let some r := tryParseOtcMultiSentenceIdiom? sents sl st then return some r
  if let some r := tryParseOtpMultiSentenceIdiom? sents sl st then return some r
  if let some r := tryParseOtjMultiSentenceIdiom? sents sl st then return some r
  if let some r := tryParseBlbMultiSentenceIdiom? qp opts sents sent sl st then return some r
  if let some r := tryParseDscMultiSentenceIdiom? sents sent sl st then return some r
  if let some r := tryParseMb2RegMultiSentenceIdiom? opts sents sent sl st then return some r
  if let some r := tryParseMb2PtMultiSentenceIdiom? opts sents sent sl st then return some r
  if let some r := tryParseFdcMultiSentenceIdiom? qp sents sent sl st then return some r
  if let some r := tryParseFicMultiSentenceIdiom? opts recParse sents sent sl st then return some r
  if let some r := tryParseSocMultiSentenceIdiom? qp opts sents sent sl st then return some r
  if let some r := tryParseInrMultiSentenceIdiom? sents sent sl st then return some r
  if let some r := tryParseSlzMultiSentenceIdiom? sents sent sl st then return some r
  if let some r := tryParseLeadMultiSentenceIdiom? qp opts sents sent sl st then return some r
  if let some r := tryParseLibrarySeqIdiom? qp sents sl st then return some r
  if let some r := tryParseHandAndCounterMultiIdiom? qp sents sl st then return some r
  return tryParseTailTriggerAndForEachIdiom? qp opts recParse sents sent sl st

end Mtg.Engine.Parser
