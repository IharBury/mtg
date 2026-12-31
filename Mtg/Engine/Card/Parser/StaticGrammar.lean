import Mtg.Engine.Card.Parser.StaticTables
import Mtg.Engine.Card.Parser.StaticCoreRules
import Mtg.Engine.Card.Parser.TokenEmblemGrammar
import Mtg.Engine.Card.Parser.ContinuousModGrammar

/-!
# Stage-4c Unified Static Ability Grammar (`StaticGrammar`)
(CR 113.3d / 604 / 613 / 614–616 / 722.2)

Novel fallback rules (`parseNovelStaticFallback`) and unified static-ability
entry points (`parseStaticAbilityWith`, `parseStaticAbilityLine`,
`parseNovelStaticAbilityLine`) built over `StaticTables` and `StaticCoreRules`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### Novel Fallback Rules (Spell Cost Modifiers, Additional Lands, Lord Buffs) -/

@[noinline] private def parseNovelSpellCostOrGrantStatic? (cond? : Option Condition)
    (bSl : LowerSlice) : Option (Array StaticAbility) := Id.run do
  -- Graveyard sneak grant (`"Creature cards in your graveyard have sneak {3}{B}"`, `Ninja Teen`)
  if let some (cardPart, sneakCostStr0) := (bSl.splitFirstLow? " in your graveyard have sneak " false).orElse
      (fun _ => bSl.splitFirstLow? " in your graveyard has sneak " false) then
    let sneakCostStr := ((dropPrefixCI? sneakCostStr0 "—").orElse fun _ => dropPrefixCI? sneakCostStr0 "-").getD sneakCostStr0 |>.trimAscii.copy
    if let some cost := parseCostSpec sneakCostStr then
      let cBody := (dropPrefixCI? cardPart "each ").getD cardPart
      let cLow := lower (cleanClause cBody)
      let pred? : Option ObjectPred :=
        if cLow == "card" || cLow == "cards" then some .anyObject
        else (parseNounPhrase cBody).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      if let some pred := pred? then
        return some #[.ruleModifying cond? (.play (.grantSneak .you pred cost))]

  -- Plural graveyard scavenge-equal-mana-cost grant (`"Creature cards in your graveyard have scavenge. The scavenge cost is equal to ..."`)
  -- Plural graveyard embalm grant (`Naktamun` rendered form: `"Creature cards in your graveyard have embalm. The embalm cost is equal to its mana cost."`)
  if let some (cardPart, afterEmb) := bSl.splitFirstLow? " in your graveyard have embalm" false then
    let afLow := lower (cleanClause afterEmb)
    if afLow.contains "the embalm cost is equal to its mana cost" ||
        afLow.contains "its embalm cost is equal to its mana cost" ||
        afLow.contains "the embalm cost is equal to that card's mana cost" ||
        afLow.contains "the embalm cost is equal to their mana costs" then
      let cBody := (dropPrefixCI? cardPart "each ").getD cardPart
      let cLow := lower (cleanClause cBody)
      let pred? : Option ObjectPred :=
        if cLow == "card" || cLow == "cards" then some .anyObject
        else (parseNounPhrase cBody).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      if let some pred := pred? then
        return some #[.continuous cond? { zones := .yourGraveyard, pred } .grantEmbalmEqualManaCost]

  if let some (cardPart, afterScav) := bSl.splitFirstLow? " in your graveyard have scavenge" false then
    let afLow := lower (cleanClause afterScav)
    if afLow.contains "the scavenge cost is equal to its mana cost" ||
        afLow.contains "the scavenge cost is equal to that card's mana cost" ||
        afLow.contains "the scavenge cost is equal to the card's mana cost" ||
        afLow.contains "the scavenge cost is equal to their mana costs" then
      let cBody := (dropPrefixCI? cardPart "each ").getD cardPart
      let cLow := lower (cleanClause cBody)
      let pred? : Option ObjectPred :=
        if cLow == "card" || cLow == "cards" then some .anyObject
        else (parseNounPhrase cBody).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      if let some pred := pred? then
        return some #[.continuous cond? { zones := .yourGraveyard, pred } .grantScavengeEqualManaCost]

  -- Plural graveyard encore-equal-mana-value grant (`"Outlaw creature cards in your graveyard have encore {X}, where X is its mana value."`, `Graywater's Fixer`)
  if let some (cardPart, afterEnc) := bSl.splitFirstLow? " in your graveyard have encore {x}" false then
    let afLow := lower (cleanClause afterEnc)
    if afLow.contains "where x is its mana value" || afLow.contains "where x is that card's mana value" ||
        afLow.contains "where x is their mana value" then
      let cBody := (dropPrefixCI? cardPart "each ").getD cardPart
      let cLow := lower (cleanClause cBody)
      let pred? : Option ObjectPred :=
        if cLow == "card" || cLow == "cards" then some .anyObject
        else (parseNounPhrase cBody).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      if let some pred := pred? then
        return some #[.continuous cond? { zones := .yourGraveyard, pred } .grantEncoreEqualManaValue]

  -- Plural graveyard encore-equal-mana-cost grant (`"Artifact creature cards in your graveyard have encore. Its/Their encore cost is equal to its/their mana cost."`, `Wire Surgeons`)
  if let some (cardPart, afterEnc) := bSl.splitFirstLow? " in your graveyard have encore" false then
    let afLow := lower (cleanClause afterEnc)
    if afLow.contains "encore cost is equal to its mana cost" || afLow.contains "encore cost is equal to their mana cost" then
      let cBody := (dropPrefixCI? cardPart "each ").getD cardPart
      let cLow := lower (cleanClause cBody)
      let pred? : Option ObjectPred :=
        if cLow == "card" || cLow == "cards" then some .anyObject
        else (parseNounPhrase cBody).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      if let some pred := pred? then
        return some #[.continuous cond? { zones := .yourGraveyard, pred } .grantEncoreEqualManaCost]

  -- Hand warp grant (`"Artifact cards and red creature cards in your hand have warp {2}{R}"`, `Tannuk, Steadfast Second`)
  if let some (cardPart, warpCostStr0) := (bSl.splitFirstLow? " in your hand have warp " false).orElse
      (fun _ => (bSl.splitFirstLow? " in your hand has warp " false).orElse
        (fun _ => (bSl.splitFirstLow? " in your hand have warp—" false).orElse
          (fun _ => bSl.splitFirstLow? " in your hand has warp—" false))) then
    let warpCostStr := ((dropPrefixCI? warpCostStr0 "—").orElse fun _ => dropPrefixCI? warpCostStr0 "-").getD warpCostStr0 |>.trimAscii.copy
    if let some cost := parseCostSpec warpCostStr then
      let parseCardPiece (rawPiece : String) : Option ObjectPred :=
        let pBody := (dropPrefixCI? rawPiece "each ").getD rawPiece
        let pLow := lower (cleanClause pBody)
        if pLow == "card" || pLow == "cards" then some .anyObject
        else (parseNounPhrase pBody).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      let pred? : Option ObjectPred :=
        if let some (lhs, rhs) := splitFirstCI? cardPart " cards and " then
          match parseCardPiece (lhs ++ " cards"), parseCardPiece rhs with
          | some p1, some p2 => some (.any #[p1, p2])
          | _, _ => none
        else parseCardPiece cardPart
      if let some pred := pred? then
        return some #[.ruleModifying cond? (.play (.grantWarp .you pred cost))]

  -- `Eye of Duskmantle`: play lands and cast spells from among cards in your graveyard you've surveilled this turn, paying life equal to mana value
  if bSl.startsWithLow "you may play lands and cast spells from among cards in your graveyard you've surveilled this turn" &&
      (bSl.low.contains "pay life equal to its mana value rather than paying its mana cost" ||
       bSl.low.contains "pay life equal to its mana value rather than pay its mana cost") then
    return some #[.ruleModifying cond? (.play (.mayPlayFrom .you .graveyard (.history .surveilledIntoGraveyardThisTurn)
      (landsAllowed := true) (payLifeInsteadOfMana := true)))]

  -- `Bolas's Citadel`: play lands and cast spells (or play cards) from the top of your library, paying life equal to mana value instead of mana cost
  if (bSl.startsWithLow "you may play lands and cast spells from the top of your library" ||
      bSl.startsWithLow "you may play cards from the top of your library") &&
      bSl.low.contains "pay life equal to its mana value rather than pay its mana cost" then
    return some #[.ruleModifying cond? (.play (.mayPlayFrom .you .library .anyObject
      (landsAllowed := true) (payLifeInsteadOfMana := true)))]

  -- Play lands + cast subtype spells from top of library with optional counter rider (`Mikey & Don, Party Planners`)
  if let some playCastRest := bSl.dropPrefixLow? "you may play lands and cast " then
    let firstSent := (playCastRest.splitOn ".").headD playCastRest |>.trimAscii.copy
    let restAfterDot :=
      match splitFirstCI? playCastRest "." with
      | some (_, r) => cleanClause r
      | none => ""
    if let some spStr := dropSuffixCI? firstSent " from your graveyard" then
      if restAfterDot.isEmpty then
        let spPred? : Option ObjectPred :=
          if lower (cleanClause spStr) == "permanent spells" then some (.isKind .permanentCard)
          else (parseNounPhrase spStr).map fun np =>
            match np.filter.pred with
            | .isKind .spell => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
            | other => other
        if let some spPred := spPred? then
          let combinedPred : ObjectPred :=
            if spPred == .isKind .permanentCard then .isKind .permanentCard
            else match spPred with
              | .any ps => .any (#[.hasType .land] ++ ps)
              | other => .any #[.hasType .land, other]
          return some #[.ruleModifying cond? (.play (.mayPlayFrom .you .graveyard combinedPred true))]
    if let some spStr := dropSuffixCI? firstSent " from the top of your library" then
      if let some np := parseNounPhrase spStr then
        let spPred : ObjectPred := match np.filter.pred with
          | .isKind .spell => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
          | other => other
        let combinedPred : ObjectPred := match spPred with
          | .any ps => .any (#[.hasType .land] ++ ps)
          | other => .any #[.hasType .land, other]
        let (enterCtr?, ctrCreaturesOnly) : Option CounterKind × Bool :=
          if restAfterDot.isEmpty then (none, false)
          else
            let rLow := lower restAfterDot
            let isCreaOnly := rLow.contains "if you cast a creature spell this way"
            let ctrKind? : Option CounterKind :=
              if rLow.contains "+1/+1 counter" then some .plusOnePlusOne
              else if rLow.contains "finality counter" then some .finality
              else none
            (ctrKind?, isCreaOnly)
        if restAfterDot.isEmpty || enterCtr?.isSome then
          return some #[.ruleModifying cond? (.play (.mayPlayFrom .you .library combinedPred true
            (enterCounter? := enterCtr?) (enterCounterCreaturesOnly := ctrCreaturesOnly)))]

  -- `Valgavoth, Terror Eater`: during your turn, play cards exiled with ~ paying life equal to MV instead of mana cost
  if ((cond? == some .isYourTurn &&
        (bSl.startsWithLow "you may play cards exiled with " ||
         bSl.startsWithLow "you may play cards from among cards exiled with ")) ||
       bSl.startsWithLow "during your turn, you may play cards exiled with " ||
       bSl.startsWithLow "during your turn, you may play cards from among cards exiled with ") &&
      bSl.low.contains "pay life equal to its mana value rather than pay its mana cost" then
    let outCond? := if cond? == some .isYourTurn then none else cond?
    return some #[.ruleModifying outCond? (.play (.mayPlayFrom .you .exile .anyObject
      (landsAllowed := true) (linkedExile := true) (duringYourTurnOnly := true)
      (payLifeInsteadOfMana := true)))]

  -- `Undead Sprinter` (printed conditional form): `As long as <cond>, you may cast this card from your graveyard. If you do, it enters with <ctr> on it.`
  if (bSl.startsWithLow "you may cast this card from your graveyard." ||
      bSl.startsWithLow "you may cast this permanent from your graveyard.") && cond?.isSome then
    let ctrKind? : Option CounterKind :=
      if bSl.low.contains "+1/+1 counter" then some .plusOnePlusOne
      else if bSl.low.contains "finality counter" then some .finality
      else none
    if ctrKind?.isSome then
      return some #[.ruleModifying cond? (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false
        (enterCounter? := ctrKind?) (thisCardOnly := true)))]

  -- `Azula, Cunning Usurper`: during your turn, cast exiled cards as though flash + mana of any type
  if ((cond? == some .isYourTurn && bSl.startsWithLow "you may cast cards exiled with ") ||
      bSl.startsWithLow "during your turn, you may cast cards exiled with ") &&
      bSl.low.contains "as though they had flash" then
    let anyType := bSl.low.contains "mana of any type can be spent"
    let outCond? := if cond? == some .isYourTurn then none else cond?
    return some #[.ruleModifying outCond? (.play (.mayPlayFrom .you .exile .anyObject
      (landsAllowed := false) (linkedExile := true) (castAnyColorMana := anyType)
      (asFlash := true) (duringYourTurnOnly := true) (castAnyTypeMana := anyType)))]

  -- `Theater of Horrors` / `The Matrix of Time`: play lands and cast spells (or play cards) from among cards exiled with this permanent
  if bSl.startsWithLow "you may play lands and cast spells from among cards exiled with " ||
      bSl.startsWithLow "during your turn, you may play lands and cast spells from among cards exiled with " ||
      bSl.startsWithLow "you may play cards from among cards exiled with " ||
      bSl.startsWithLow "during your turn, you may play cards from among cards exiled with " then
    let dyt := bSl.startsWithLow "during your turn, " || cond? == some .isYourTurn
    let outCond? := match cond? with
      | some .isYourTurn => none
      | some (.all #[.isYourTurn, c]) => some c
      | other => other
    return some #[.ruleModifying outCond? (.play (.mayPlayFrom .you .exile .anyObject
      (landsAllowed := true) (linkedExile := true) (duringYourTurnOnly := dyt)))]

  -- `Titania, Nature's Force` / `Hazezon, Shaper of Sand`: play subtype lands from your graveyard
  if let some restPlayGy := bSl.dropPrefixLow? "you may play " then
    if let some subStr0 := dropSuffixCI? restPlayGy " from your graveyard" then
      let subStr :=
        (dropSuffixCI? subStr0 " lands").orElse (fun _ => dropSuffixCI? subStr0 " land") |>.getD subStr0
      if let some sub := CardSubtype.ofOracle? subStr then
        return some #[.ruleModifying cond? (.play (.mayPlayFrom .you .graveyard (.hasSubtype (.literal sub)) true))]

  -- Conditional flash grant (`Kianne, Corrupted Memory`, `Final-Word Phantom`: `"<cond>, you may cast [non]creature spells as though they had flash."`)
  if cond?.isSome then
    if let some flashRest := bSl.dropPrefixLow? "you may cast " then
      if lower (cleanClause flashRest) == "spells as though they had flash" then
        return some #[.ruleModifying cond? (.play (.castAsThoughFlash .you .anyObject false none false))]
      if let some spStr := dropSuffixCI? flashRest " spells as though they had flash" then
        let wc := cleanClause spStr
        let pred? : Option ObjectPred :=
          if lower wc == "noncreature" then some (.not (.hasType .creature))
          else if let some sub := CardSubtype.ofOracle? wc then some (.hasSubtype (.literal sub))
          else if let some ty := CardType.ofOracle? (lower wc) then some (.hasType ty)
          else (parseNounPhrase (wc ++ " spells")).map fun np =>
            match np.filter.pred with
            | .isKind .spell => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
            | other => other
        if let some pred := pred? then
          return some #[.ruleModifying cond? (.play (.castAsThoughFlash .you pred false none false))]

  -- `Tinybones, Bauble Burglar`: during your turn, play matching cards from exile + mana of any type
  if let some playExRest0 := (bSl.dropPrefixLow? "during your turn, you may play ").orElse
      (fun _ => if cond? == some .isYourTurn then bSl.dropPrefixLow? "you may play " else none) then
    let (playExCore, anyType) :=
      match (splitFirstCI? playExRest0 ", and mana of any type can be spent to cast those spells").orElse
          (fun _ => splitFirstCI? playExRest0 ", and mana of any type can be spent to cast them") with
      | some (pre, _) => (pre, true)
      | none => (playExRest0, false)
    if let some predPart := dropSuffixCI? playExCore " from exile" then
      if let some np := parseNounPhrase predPart then
        let spPred : ObjectPred := match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
        let outCond? := if cond? == some .isYourTurn then none else cond?
        return some #[.ruleModifying outCond? (.play (.mayPlayFrom .you .exile spPred
          (landsAllowed := true) (castAnyColorMana := anyType) (duringYourTurnOnly := true)
          (castAnyTypeMana := anyType)))]

  -- Cast spells from graveyard / library / exile (using sneak abilities, or with finality / +1/+1 enter counter) (`Leonardo, Sewer Samurai`, `Ninja Teen`, `Hakoda`)
  if let some castRest := bSl.dropPrefixLow? "you may cast " then
    let firstSent := (castRest.splitOn ".").headD castRest |>.trimAscii.copy
    let restAfterDot :=
      match splitFirstCI? castRest "." with
      | some (_, r) => cleanClause r
      | none => ""
    let (fsCore, asSneak) :=
      match dropSuffixCI? firstSent " using their sneak abilities" with
      | some pre => (pre, true)
      | none => (firstSent, false)
    let parsePlayZone (zStr : String) : Option ZoneKind :=
      match lower zStr with
      | "your graveyard" => some .graveyard
      | "the top of your library" | "top of your library" => some .library
      | "exile" => some .exile
      | _ => none
    if let some (objPart, zStr) := splitFirstCI? fsCore " from " then
      if let some (exilePart, byPart) := splitFirstCI? zStr " by " then
        let exLow := lower exilePart
        if exLow.startsWith "among cards exiled with " || exLow.startsWith "among cards you own exiled with " then
          if let some costPart0 := (dropSuffixCI? byPart " in addition to paying their other costs").orElse
              (fun _ => dropSuffixCI? byPart " in addition to paying its other costs") then
            let costPart :=
              (dropPrefixCI? costPart0 "removing ").map ("remove " ++ ·)
              |>.orElse (fun _ => (dropPrefixCI? costPart0 "discarding ").map ("discard " ++ ·))
              |>.orElse (fun _ => (dropPrefixCI? costPart0 "sacrificing ").map ("sacrifice " ++ ·))
              |>.orElse (fun _ => (dropPrefixCI? costPart0 "exiling ").map ("exile " ++ ·))
              |>.orElse (fun _ => (dropPrefixCI? costPart0 "paying ").map ("pay " ++ ·))
              |>.getD costPart0
            if let (some np, some extraCost) := (parseNounPhrase objPart, parseCostSpec costPart) then
              let spPred : ObjectPred := match np.filter.pred with
                | .isKind .spell | .isKind .card => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter fun x => x != .isKind .spell && x != .isKind .card)
                | other => other
              return some #[.ruleModifying cond? (.play (.mayPlayFrom .you .exile spPred false
                (linkedExile := true) (extraCost? := some extraCost)))]
      let (zStrClean, extraCost?) : String × Option CostSpec :=
        match splitFirstCI? zStr " by " with
        | some (zp, byPart) =>
          match (dropSuffixCI? byPart " in addition to paying their other costs").orElse
              (fun _ => (dropSuffixCI? byPart " in addition to paying its other costs").orElse
              (fun _ => (dropSuffixCI? byPart " in addition to their other costs").orElse
              (fun _ => dropSuffixCI? byPart " in addition to its other costs"))) with
          | some costPart0 =>
            let costPart :=
              if lower costPart0 == "foraging" then "forage"
              else
                (dropPrefixCI? costPart0 "removing ").map ("remove " ++ ·)
                |>.orElse (fun _ => (dropPrefixCI? costPart0 "discarding ").map ("discard " ++ ·))
                |>.orElse (fun _ => (dropPrefixCI? costPart0 "sacrificing ").map ("sacrifice " ++ ·))
                |>.orElse (fun _ => (dropPrefixCI? costPart0 "exiling ").map ("exile " ++ ·))
                |>.orElse (fun _ => (dropPrefixCI? costPart0 "paying ").map ("pay " ++ ·))
                |>.getD costPart0
            match parseCostSpec costPart with
            | some ec => (zp, some ec)
            | none => (zStr, none)
          | none => (zStr, none)
        | none => (zStr, none)
      if let some z := parsePlayZone zStrClean then
        let objLow := lower (cleanClause objPart)
        let isSelfCardObj := isSelfObjectPhrase objPart || objLow == "this card" || objLow == "this permanent"
        if !isSelfCardObj && (asSneak || !restAfterDot.isEmpty || z == .library || z == .graveyard || extraCost?.isSome) then
          let spPred? : Option ObjectPred :=
            if let some (lhsSp, rhsSp) := splitFirstCI? objPart " spells and " then
              match parseNounPhrase (lhsSp ++ " spells"), parseNounPhrase rhsSp with
              | some np1, some np2 =>
                let stripSp : ObjectPred → ObjectPred
                  | .isKind .spell | .isKind .card => .anyObject
                  | .all ps => ObjectPred.andAll (ps.filter fun x => x != .isKind .spell && x != .isKind .card)
                  | other => other
                some (.any #[stripSp np1.filter.pred, stripSp np2.filter.pred])
              | _, _ => none
            else
              (parseNounPhrase objPart).map fun np =>
                match np.filter.pred with
                | .isKind .spell | .isKind .card => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter fun x => x != .isKind .spell && x != .isKind .card)
                | other => other
          if let some spPred := spPred? then
            let (enterCtr?, ctrCreaturesOnly, grantHaste) : Option CounterKind × Bool × Bool :=
              if restAfterDot.isEmpty then (none, false, false)
              else
                let rLow := lower restAfterDot
                let isCreaOnly := rLow.contains "if you cast a creature spell this way"
                let ctrKind? : Option CounterKind :=
                  if rLow.contains "finality counter" then some .finality
                  else if rLow.contains "+1/+1 counter" then some .plusOnePlusOne
                  else none
                let hasHaste := rLow.contains "gains haste until end of turn"
                (ctrKind?, isCreaOnly, hasHaste)
            if restAfterDot.isEmpty || enterCtr?.isSome || grantHaste then
              return some #[.ruleModifying cond? (.play (.mayPlayFrom .you z spPred false
                (enterCounter? := enterCtr?) (extraCost? := extraCost?) (asSneak := asSneak)
                (enterCounterCreaturesOnly := ctrCreaturesOnly) (grantHaste := grantHaste)))]

  -- Additional lands: `"you/each player/each opponent/<pf> may play N additional land(s) on/during each of your/their turns"`
  for (pfx, who, sfx) in #[
      ("you may play ", PlayerFilter.you, " on each of your turns"),
      ("each player may play ", PlayerFilter.any, " on each of their turns"),
      ("each opponent may play ", PlayerFilter.opponent, " on each of their turns")
    ] do
    if let some rest := bSl.dropPrefixLow? pfx then
      let beforeAdd := (dropSuffixCI? rest sfx).getD rest
      let baLow := lower beforeAdd
      if baLow == "an additional land" then
        return some #[.ruleModifying cond? (.player (.additionalLands who 1))]
      if let some nStr := dropSuffixCI? beforeAdd " additional lands" then
        if let some n := parseNatWord? nStr then
          return some #[.ruleModifying cond? (.player (.additionalLands who n))]
  if let some (whoStr, addTail) := bSl.splitFirstLow? " may play " false then
    let beforeAdd? :=
      (dropSuffixCI? addTail " during each of their turns").orElse fun _ =>
      dropSuffixCI? addTail " on each of their turns"
    if let some beforeAdd := beforeAdd? then
      if let some pf := parsePlayerFilter? whoStr then
        if lower beforeAdd == "an additional land" then
          return some #[.ruleModifying cond? (.player (.additionalLands pf 1))]
        if let some nStr := dropSuffixCI? beforeAdd " additional lands" then
          if let some n := parseNatWord? nStr then
            return some #[.ruleModifying cond? (.player (.additionalLands pf n))]

  -- Player protection: `"you have protection from <quality>"`
  if let some qStr := bSl.dropPrefixLow? "you have protection from " then
    if let some (.protection q) := parseKeywordAbility s!"protection from {qStr}" then
      return some #[.ruleModifying cond? (.player (.protectionFrom .you q))]

  -- Spell cost modifiers: `"<pred> spells you cast / your opponents cast cost {N} less/more to cast[ for each ... | , where X is ...][ and can't be countered]"`
  let (bCostSl0, alsoCantBeCountered) : LowerSlice × Bool :=
    match bSl.dropSuffixLow? " and can't be countered" with
    | some pre => (LowerSlice.of pre, true)
    | none => (bSl, false)
  let (bCostSl1, coloredOnly) : LowerSlice × Bool :=
    match bCostSl0.dropSuffixLow? ". this effect reduces only the amount of colored mana you pay" with
    | some pre => (LowerSlice.of pre, true)
    | none => (bCostSl0, false)
  let (bCostSl, exceptCtrlTurn) : LowerSlice × Bool :=
    match bCostSl1.dropSuffixLow? " except during its controller's turn" with
    | some pre => (LowerSlice.of pre, true)
    | none => (bCostSl1, false)
  if let some (subjPart, costPart) := (bCostSl.splitFirstLow? " cost " false).orElse
      (fun _ => bCostSl.splitFirstLow? " costs " false) then
    let cLow := lower costPart
    let isLess := cLow.contains " less to cast"
    let isMore := cLow.contains " more to cast"
    if isLess || isMore then
      let cm? : Option CostModification := Id.run do
        let dirWord := if isLess then " less to cast" else " more to cast"
        if let some (amtPart, eachPart) := splitFirstCI? costPart (dirWord ++ " for each ") then
          let k := (firstGenericBraceNat? amtPart).getD 1
          let val? :=
            if lower (cleanClause eachPart) == "of the chosen colors it is" then
              some (.chosenColorsMatchingCount .candidate)
            else if lower (cleanClause eachPart) == "other spell that player has cast this turn" then
              some (.playerMetric .spellsCastThisTurn (.controllerOf .candidate))
            else
              (parseValueExpr ("for each " ++ eachPart)).orElse
                (fun _ => (parseValueExpr ("the number of " ++ eachPart)).orElse
                  (fun _ => (parseNounPhrase eachPart).map fun np => .aggregate .count .one np.filter.toExpr))
          if let some v := val? then
            let total := if k == 1 then v else .binary .mul (.const (Int.ofNat k)) v
            return some (if isLess then .reduceGeneric total else .increaseGeneric total)
          return none
        if let some (_, wherePart) := splitFirstCI? costPart (dirWord ++ ", where x is ") then
          if let some v := parseValueExpr wherePart then
            return some (if isLess then .reduceGeneric v else .increaseGeneric v)
          return none
        if !cLow.endsWith dirWord then
          return none
        if isLess then
          if let some mcStr := dropSuffixCI? costPart " less to cast" then
            if let some mc := parseManaCost? mcStr.trimAscii.copy then
              if mc.symbols.any (fun | .generic _ => false | _ => true) then
                return some (.reduceMana mc coloredOnly)
        return (firstGenericBraceNat? costPart).map fun n =>
          if isLess then .reduceGeneric (.const n) else .increaseGeneric (.const n)
      if let some cm := cm? then
        if lower subjPart == "spells" || lower subjPart == "each spell a player casts" || lower subjPart == "each spell" then
          return some #[.costModifier cond? (.spells .any .anyObject (exceptDuringControllersTurn := exceptCtrlTurn)) cm]
        if lower subjPart == "spells of the chosen type" then
          return some #[.costModifier cond? (.spells .any (.isKind .ofChosenCardType) (exceptDuringControllersTurn := exceptCtrlTurn)) cm]
        if lower subjPart == "noncreature spells" then
          return some #[.costModifier cond? (.spells .any (.not (.hasType .creature)) (exceptDuringControllersTurn := exceptCtrlTurn)) cm]
        if let some spHead := (LowerSlice.of subjPart).dropSuffixLow? " spells" then
          let spLow := lower (cleanClause spHead)
          if let some nonRest := dropPrefixCI? spLow "non" then
            if let some ty := CardType.ofOracle? nonRest then
              return some #[.costModifier cond? (.spells .any (.not (.hasType ty)) (exceptDuringControllersTurn := exceptCtrlTurn)) cm]
          if let some ty := CardType.ofOracle? spLow then
            return some #[.costModifier cond? (.spells .any (.hasType ty) (exceptDuringControllersTurn := exceptCtrlTurn)) cm]
        if lower subjPart == "spells with the chosen name" then
          return some #[.costModifier cond? (.spells .any (.named .chosenOnSource)) cm]
        if lower subjPart == "creature spells of the chosen type" then
          return some #[.costModifier cond? (.spells .any (.all #[.hasType .creature, .hasSubtype .chosenOnSource])) cm]
        if lower subjPart == "each creature spell you cast with toughness greater than its power" then
          let pred : ObjectPred := .all #[.hasType .creature, .stat .toughness .gt (.objectStat .power .candidate) false]
          return some #[.costModifier cond? (.spells .you pred) cm]
        let (subjMain0, extraChosenType) : String × Bool :=
          match dropSuffixCI? subjPart " of the chosen type" with
          | some pre => (pre, true)
          | none => (subjPart, false)
        let (subjMain, fromZone?, secondFromZone?) : String × Option ZoneKind × Option ZoneKind :=
          match (dropSuffixCI? subjMain0 " from your graveyard or from exile").orElse
              (fun _ => (dropSuffixCI? subjMain0 " from graveyards or from exile").orElse
                (fun _ => dropSuffixCI? subjMain0 " from a graveyard or from exile")) with
          | some pre => (pre, some .graveyard, some .exile)
          | none =>
            match dropSuffixCI? subjMain0 " from your graveyard" with
            | some pre => (pre, some .graveyard, none)
            | none =>
              match dropSuffixCI? subjMain0 " from a graveyard" with
              | some pre => (pre, some .graveyard, none)
              | none =>
                match dropSuffixCI? subjMain0 " from exile" with
                | some pre => (pre, some .exile, none)
                | none => (subjMain0, none, none)
        let sSl := LowerSlice.of subjMain
        let (caster?, predStr?, trailingPred?) : Option PlayerFilter × Option String × Option ObjectPred :=
          if sSl.low == "spells you cast" || sSl.low == "each spell you cast" then (some .you, some "", none)
          else if sSl.low == "spells of the chosen type you cast" then
            (some .you, some "", some (.hasSubtype .chosenOnSource))
          else if sSl.low == "spells your opponents cast" then (some .opponent, some "", none)
          else if let some thatRest := sSl.dropPrefixLow? "each spell you cast that's " then
            let cleanedRest := ((dropPrefixCI? thatRest "an ").orElse fun _ => dropPrefixCI? thatRest "a ") |>.getD thatRest
            (some .you, some cleanedRest, none)
          else if let some withTail := sSl.dropPrefixLow? "spells you cast with " then
            match parseNounPhrase ("spells with " ++ withTail) with
            | some np =>
              let sp := match np.filter.pred with
                | .isKind .spell => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                | other => other
              (some .you, some "", some sp)
            | none => (none, none, none)
          else if let some thatTail := sSl.dropPrefixLow? "spells you cast that " then
            match parseNounPhrase ("spells that " ++ thatTail) with
            | some np =>
              let sp := match np.filter.pred with
                | .isKind .spell => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                | other => other
              (some .you, some "", some sp)
            | none => (none, none, none)
          else if let some (headPred, thatTail) := sSl.splitFirstLow? " spells you cast that " false then
            let headP? : Option ObjectPred :=
              if lower (cleanClause headPred) == "permanent" then some (.isKind .permanentCard)
              else (parseNounPhrase (headPred ++ " spells")).map fun np =>
                match np.filter.pred with
                | .isKind .spell => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                | other => other
            let tailP? : Option ObjectPred :=
              (parseNounPhrase ("spells that " ++ thatTail)).map fun np =>
                match np.filter.pred with
                | .isKind .spell => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                | other => other
            match headP?, tailP? with
            | some hp, some tp => (some .you, some "", some (ObjectPred.andAll (rankObjectPreds #[hp, tp])))
            | _, _ => (none, none, none)
          else if let some (headPred, withTail) := sSl.splitFirstLow? " spells you cast with " false then
            match parseNounPhrase (headPred ++ " spells with " ++ withTail) with
            | some np =>
              let sp := match np.filter.pred with
                | .isKind .spell => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                | other => other
              (some .you, some "", some sp)
            | none => (none, none, none)
          else if let some withTail := sSl.dropPrefixLow? "spells your opponents cast with " then
            match parseNounPhrase ("spells with " ++ withTail) with
            | some np =>
              let sp := match np.filter.pred with
                | .isKind .spell => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                | other => other
              (some .opponent, some "", some sp)
            | none => (none, none, none)
          else if let some (headPred, withTail) := sSl.splitFirstLow? " spells your opponents cast with " false then
            match parseNounPhrase (headPred ++ " spells with " ++ withTail) with
            | some np =>
              let sp := match np.filter.pred with
                | .isKind .spell => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                | other => other
              (some .opponent, some "", some sp)
            | none => (none, none, none)
          else
            match sSl.dropSuffixLow? " spells you cast" with
            | some p => (some .you, some p, none)
            | none =>
              match sSl.dropSuffixLow? " spells your opponents cast" with
              | some p => (some .opponent, some p, none)
              | none =>
                match sSl.dropSuffixLow? " you cast" with
                | some pre =>
                  if (lower pre).contains " spell" then
                    match parseNounPhrase pre with
                    | some np =>
                      let sp := match np.filter.pred with
                        | .isKind .spell => .anyObject
                        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                        | other => other
                      (some .you, some "", some sp)
                    | none => (none, none, none)
                  else (none, none, none)
                | none =>
                  match sSl.dropSuffixLow? " your opponents cast" with
                  | some pre =>
                    if (lower pre).contains " spell" then
                      match parseNounPhrase pre with
                      | some np =>
                        let sp := match np.filter.pred with
                          | .isKind .spell => .anyObject
                          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                          | other => other
                        (some .opponent, some "", some sp)
                      | none => (none, none, none)
                    else (none, none, none)
                  | none => (none, none, none)
        if let (some caster, some predStr0) := (caster?, predStr?) then
          let (predStr, extraChosenType2) : String × Bool :=
            match dropSuffixCI? predStr0 " of the chosen type" with
            | some pre => (pre, true)
            | none => (predStr0, false)
          let extraChosenType := extraChosenType || extraChosenType2
          let pLow := lower predStr
          let parseOneSpellPred (w : String) : Option ObjectPred :=
            let wl := lower (cleanClause w)
            let wl := (dropSuffixCI? wl " spells").getD ((dropSuffixCI? wl " spell").getD wl)
            if wl == "noncreature" then some (.not (.hasType .creature))
            else if let some col := parseColorWord? wl then some (.hasColor (.literal col))
            else if let some ty := CardType.ofOracle? wl then some (.hasType ty)
            else if let some sup := Supertype.ofOracle? wl then some (.hasSupertype sup)
            else if let some sub := CardSubtype.ofOracle? (cleanClause ((dropSuffixCI? w " spells").getD ((dropSuffixCI? w " spell").getD w))) then
              some (.hasSubtype (.literal sub))
            else none
          let basePred? : Option ObjectPred :=
            if pLow.isEmpty then some .anyObject
            else if let some p := parseOneSpellPred predStr then some p
            else
              let listItems := splitTopLevelList predStr
              let parsedItems := listItems.filterMap parseOneSpellPred
              if listItems.size >= 2 && parsedItems.size == listItems.size then
                some (.any parsedItems)
              else if let some (a, b) := splitFirstCI? predStr " and " then
                match parseOneSpellPred a, parseOneSpellPred b with
                | some pa, some pb => some (.any #[pa, pb])
                | _, _ => none
              else if let some np := parseNounPhrase (predStr ++ " spells") then
                let sp := match np.filter.pred with
                  | .isKind .spell => .anyObject
                  | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                  | other => other
                some sp
              else none
          if let some sp0 := basePred? then
            let sp :=
              if extraChosenType then
                if sp0 == .anyObject then .hasSubtype .chosenOnSource
                else ObjectPred.andAll #[sp0, .hasSubtype .chosenOnSource]
              else sp0
            let sp1 := match trailingPred? with
              | some tp => if sp == .anyObject then tp else ObjectPred.andAll #[sp, tp]
              | none => sp
            let baseAb := StaticAbility.costModifier cond? (.spells caster sp1 (fromZone? := fromZone?) (secondFromZone? := secondFromZone?)) cm
            if alsoCantBeCountered then
              let uncPred :=
                if sp1 == .anyObject then .controlledBy caster
                else ObjectPred.andAll #[sp1, .controlledBy caster]
              return some #[baseAb, .ruleModifying cond? (.play (.spellCantBeCountered (some uncPred) false))]
            else
              return some #[baseAb]

  -- `Lo and Li, Twin Tutors`: `"<permScope> and <spellScope> have <kws>"`
  if let some (subjStr, kwStr) := bSl.splitFirstLow? " have " false then
    if !kwStr.contains '"' then
      if let some (permPart, spellPart0) := splitFirstCI? subjStr " and " then
        let permLow := lower permPart
        if permLow.endsWith " you control" || permLow.endsWith " you own" then
          if let some spHead := (dropSuffixCI? spellPart0 " spells you control").orElse
              (fun _ => dropSuffixCI? spellPart0 " spells you cast") then
            match parseNounPhrase permPart, parseNounPhrase (spHead ++ " spells"), parseKeywordList? kwStr with
            | some permNp, some spNp, some kws =>
              if !kws.isEmpty then
                let spPred : ObjectPred := match spNp.filter.pred with
                  | .isKind .spell => .anyObject
                  | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                  | other => other
                let spellRules : Array StaticAbility := kws.map fun kw =>
                  .ruleModifying cond? (.play (.grantKeywordToSpells .you spPred kw false))
                return some (#[.continuous cond? permNp.filter (.grantKeywords kws)] ++ spellRules)
            | _, _, _ => pure ()

  -- Grant keyword to spells (`"Artifact spells you cast have replicate {2}{U}"`, `"Elemental permanent spells you cast from your hand gain evoke {4} as you cast them"`)
  let spellGrantSplit? : Option (String × String × Bool) :=
    ((bSl.splitFirstLow? " have " false).map fun (s, k) => (s, k, false)).orElse fun _ =>
      match bSl.splitFirstLow? " gain " false with
      | some (s, k0) =>
        match (dropSuffixCI? k0 " as you cast them").orElse (fun _ => dropSuffixCI? k0 " as you cast it") with
        | some k => some (s, k, true)
        | none => none
      | none => none
  if let some (subjStr, kwStr, isGainAsYouCast) := spellGrantSplit? then
    let kwParsed? : Option (String × Nat) :=
      if !kwStr.contains '"' then some (kwStr, 1)
      else
        let unq := stripTrailingPeriod ((kwStr.replace "\"" "").trimAscii.copy)
        let parts := (unq.splitOn ",").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
        match parts with
        | p0 :: rest =>
          if rest.all (fun p => lower p == lower p0) then some (p0, parts.length)
          else none
        | [] => none
    if let some (kwInner, kwCount) := kwParsed? then
      let (sSl, grantFromZone?) : LowerSlice × Option ZoneKind :=
        match (LowerSlice.of subjStr).dropSuffixLow? " from exile" with
        | some pre => (LowerSlice.of pre, some .exile)
        | none =>
          match (LowerSlice.of subjStr).dropSuffixLow? " from your graveyard" with
          | some pre => (LowerSlice.of pre, some .graveyard)
          | none => (LowerSlice.of subjStr, none)
      let casterPred? : Option (PlayerFilter × ObjectPred) :=
        if sSl.low == "spells you cast" then some (.you, .anyObject)
        else if sSl.low == "spells you cast from your hand" then some (.you, .castFrom .hand)
        else if let some (pStr0, withTail) := sSl.splitFirstLow? " spells you cast from your hand with " false then
          let (pStr, isPermSpell) :=
            match dropSuffixCI? pStr0 " permanent" with
            | some pre => (pre, true)
            | none => (pStr0, false)
          (parseNounPhrase (pStr ++ " spells with " ++ withTail)).map fun np =>
            let basePs : Array ObjectPred := match np.filter.pred with
              | .isKind .spell => #[]
              | .all ps => ps.filter (· != .isKind .spell)
              | other => #[other]
            let withPerm := if isPermSpell then basePs.push (.isKind .permanentCard) else basePs
            (.you, ObjectPred.andAll (rankObjectPreds (withPerm.push (.castFrom .hand))))
        else if let some withTail := sSl.dropPrefixLow? "spells you cast from your hand with " then
          (parseNounPhrase ("spells with " ++ withTail)).map fun np =>
            let basePs : Array ObjectPred := match np.filter.pred with
              | .isKind .spell => #[]
              | .all ps => ps.filter (· != .isKind .spell)
              | other => #[other]
            (.you, ObjectPred.andAll (rankObjectPreds (basePs.push (.castFrom .hand))))
        else if let some withTail := sSl.dropPrefixLow? "spells you cast with " then
          (parseNounPhrase ("spells with " ++ withTail)).map fun np =>
            let basePs : Array ObjectPred := match np.filter.pred with
              | .isKind .spell => #[]
              | .all ps => ps.filter (· != .isKind .spell)
              | other => #[other]
            (.you, if basePs.isEmpty then .anyObject else ObjectPred.andAll (rankObjectPreds basePs))
        else if let some (pStr0, withTail) := sSl.splitFirstLow? " spells you cast with " false then
          let (pStr, isPermSpell) :=
            match dropSuffixCI? pStr0 " permanent" with
            | some pre => (pre, true)
            | none => (pStr0, false)
          (parseNounPhrase (pStr ++ " spells with " ++ withTail)).map fun np =>
            let basePs : Array ObjectPred := match np.filter.pred with
              | .isKind .spell => #[]
              | .all ps => ps.filter (· != .isKind .spell)
              | other => #[other]
            let withPerm := if isPermSpell then basePs.push (.isKind .permanentCard) else basePs
            (.you, if withPerm.isEmpty then .anyObject else ObjectPred.andAll (rankObjectPreds withPerm))
        else if let some pStr0 := sSl.dropSuffixLow? " spells you cast from your hand" then
          let (pStr, isPermSpell) :=
            match dropSuffixCI? pStr0 " permanent" with
            | some pre => (pre, true)
            | none => (pStr0, false)
          (parseNounPhrase (pStr ++ " spells")).map fun np =>
            let basePs : Array ObjectPred := match np.filter.pred with
              | .isKind .spell => #[]
              | .all ps => ps.filter (· != .isKind .spell)
              | other => #[other]
            let withPerm := if isPermSpell then basePs.push (.isKind .permanentCard) else basePs
            (.you, ObjectPred.andAll (withPerm.push (.castFrom .hand)))
        else if let some pStr0 := sSl.dropSuffixLow? " spells players cast" then
          let (pStr, isPermSpell) :=
            match dropSuffixCI? pStr0 " permanent" with
            | some pre => (pre, true)
            | none => (pStr0, false)
          (parseNounPhrase (pStr ++ " spells")).map fun np =>
            let basePs : Array ObjectPred := match np.filter.pred with
              | .isKind .spell => #[]
              | .all ps => ps.filter (· != .isKind .spell)
              | other => #[other]
            let withPerm := if isPermSpell then basePs.push (.isKind .permanentCard) else basePs
            (.any, if withPerm.isEmpty then .anyObject else ObjectPred.andAll withPerm)
        else if let some pStr0 := sSl.dropSuffixLow? " spells you cast" then
          let (pStr, isPermSpell) :=
            match dropSuffixCI? pStr0 " permanent" with
            | some pre => (pre, true)
            | none => (pStr0, false)
          (parseNounPhrase (pStr ++ " spells")).map fun np =>
            let basePs : Array ObjectPred := match np.filter.pred with
              | .isKind .spell => #[]
              | .all ps => ps.filter (· != .isKind .spell)
              | other => #[other]
            let withPerm := if isPermSpell then basePs.push (.isKind .permanentCard) else basePs
            (.you, if withPerm.isEmpty then .anyObject else ObjectPred.andAll withPerm)
        else if sSl.low == "spells" || sSl.low == "all spells" then
          some (.any, .anyObject)
        else if let some pStr := sSl.dropSuffixLow? " spells" then
          (parseNounPhrase (pStr ++ " spells")).map fun np =>
            let basePs : Array ObjectPred := match np.filter.pred with
              | .isKind .spell => #[]
              | .all ps => ps.filter (· != .isKind .spell)
              | other => #[other]
            (.any, if basePs.isEmpty then .anyObject else ObjectPred.andAll basePs)
        else none
      if let some (caster, sp) := casterPred? then
        let kwLow := lower (stripTrailingPeriod (cleanClause kwInner))
        if kwLow == "replicate. the replicate cost is equal to its mana cost" ||
            kwLow == "replicate. the replicate cost is equal to their mana costs" then
          return some #[.ruleModifying cond? (.play (.grantKeywordToSpells caster sp (.replicate {}) false (fromZone? := grantFromZone?) (costEqualManaCost := true)))]
        if kwLow == "emerge. the emerge cost is equal to its mana cost" ||
            kwLow == "emerge. the emerge cost is equal to their mana costs" then
          return some #[.ruleModifying cond? (.play (.grantEmerge caster sp none none))]
        if let some afterEf := dropPrefixCI? kwInner "emerge from " then
          if let some (qStr, tailStr) := splitFirstCI? afterEf ". " then
            let tLow := lower (stripTrailingPeriod (cleanClause tailStr))
            if tLow == "the emerge cost is equal to its mana cost" ||
                tLow == "the emerge cost is equal to their mana costs" then
              if let some qual := parseEmergeQuality? qStr then
                return some #[.ruleModifying cond? (.play (.grantEmerge caster sp (some qual) none))]
        if let some kw := parseKeywordAbility kwInner then
          return some #[.ruleModifying cond? (.play (.grantKeywordToSpells caster sp kw false (gainAsYouCast := isGainAsYouCast) (fromZone? := grantFromZone?) (count := kwCount)))]
  return none

@[noinline] private def parseNovelEachGrantStatic? (cond? : Option Condition) (bSl : LowerSlice) :
    Option (Array StaticAbility) := Id.run do
  -- Singular spell keyword grant (`"Each [pred] spell you cast [that's one or more colors] has <kw>"`, Amazing Spider-Man)
  if let some restEach := bSl.dropPrefixLow? "each " then
    -- Graveyard mayhem grant (`"Each <pred> card in your graveyard has mayhem..."`, Green Goblin)
    if let some (cardPart, afterMh) := splitFirstCI? restEach " in your graveyard has mayhem" then
      let cardPred? : Option ObjectPred :=
        let cLow := lower (cleanClause cardPart)
        if cLow == "card" then some .anyObject
        else (parseNounPhrase cardPart).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      if let some cardPred := cardPred? then
        let afClean := cleanClause afterMh
        let afLow := lower afClean
        if afLow.contains "the mayhem cost is equal to its mana cost" ||
            afLow.contains "the mayhem cost is equal to that card's mana cost" ||
            afLow.contains "the mayhem cost is equal to the card's mana cost" then
          return some #[.ruleModifying cond? (.play (.grantMayhem .you cardPred none))]
        else
          let costStr :=
            ((dropPrefixCI? afClean "—").orElse fun _ =>
             (dropPrefixCI? afClean "-")).getD afClean |>.trimAscii.copy
          if let some cost := parseCostSpec costStr then
            return some #[.ruleModifying cond? (.play (.grantMayhem .you cardPred (some cost)))]
    -- Graveyard flashback grant (`"Each <pred> card in your graveyard has flashback..."`, Iroh, Grand Lotus)
    if let some (cardPart, afterFb) := splitFirstCI? restEach " in your graveyard has flashback" then
      let cardPred? : Option ObjectPred :=
        let cLow := lower (cleanClause cardPart)
        if cLow == "card" then some .anyObject
        else if cLow == "non-lesson instant and sorcery card" then
          some (.all #[.not (.hasSubtype (.literal .lesson)), .any #[.hasType .instant, .hasType .sorcery]])
        else (parseNounPhrase cardPart).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      if let some cardPred := cardPred? then
        let afClean := cleanClause afterFb
        let afLow := lower afClean
        if afLow.contains "the flashback cost is equal to that card's mana cost" ||
            afLow.contains "the flashback cost is equal to the card's mana cost" ||
            afLow.contains "its flashback cost is equal to its mana cost" then
          return some #[.ruleModifying cond? (.play (.grantFlashback .you cardPred none))]
        else
          let costStr :=
            ((dropPrefixCI? afClean "—").orElse fun _ =>
             (dropPrefixCI? afClean "-")).getD afClean |>.trimAscii.copy
          if let some cost := parseCostSpec costStr then
            return some #[.ruleModifying cond? (.play (.grantFlashback .you cardPred (some cost)))]
    -- Hand foretell grant (`"Each <pred> card in your hand [without foretell] has foretell. Its foretell cost is equal to its mana cost reduced by {N}"`, `Singing Towers of Darillium`)
    if let some (cardPart0, afterFt) := (splitFirstCI? restEach " in your hand without foretell has foretell").orElse
        (fun _ => splitFirstCI? restEach " in your hand has foretell") then
      let cardPred? : Option ObjectPred :=
        let cLow := lower (cleanClause cardPart0)
        if cLow == "card" then some .anyObject
        else (parseNounPhrase cardPart0).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      if let some cardPred := cardPred? then
        let afLow := lower (cleanClause afterFt)
        if afLow.contains "its foretell cost is equal to its mana cost reduced by " then
          if let some red := firstGenericBraceNat? afterFt then
            return some #[.ruleModifying cond? (.play (.grantForetell .you cardPred red))]
    -- Hand miracle grant (`"Each <pred> card in your hand has miracle. Its miracle cost is equal to its mana cost reduced by {N}"`, Aminatou, Veil Piercer)
    if let some (cardPart, afterMir) := splitFirstCI? restEach " in your hand has miracle" then
      let cardPred? : Option ObjectPred :=
        let cLow := lower (cleanClause cardPart)
        if cLow == "card" then some .anyObject
        else (parseNounPhrase cardPart).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      if let some cardPred := cardPred? then
        let afLow := lower (cleanClause afterMir)
        if afLow.contains "its miracle cost is equal to its mana cost reduced by " then
          if let some red := firstGenericBraceNat? afterMir then
            return some #[.ruleModifying cond? (.play (.grantMiracle .you cardPred {} (some red)))]
        else
          let costStr :=
            ((dropPrefixCI? (cleanClause afterMir) "—").orElse fun _ =>
             (dropPrefixCI? (cleanClause afterMir) "-")).getD (cleanClause afterMir) |>.trimAscii.copy
          if let some cost := parseCostSpec costStr then
            return some #[.ruleModifying cond? (.play (.grantMiracle .you cardPred cost none))]
    -- Graveyard embalm grant (`"Each <pred> card in your graveyard has embalm. Its embalm cost is equal to its mana cost."`, `Naktamun`)
    if let some (cardPart, afterEmb) := splitFirstCI? restEach " in your graveyard has embalm" then
      let cardPred? : Option ObjectPred :=
        let cLow := lower (cleanClause cardPart)
        if cLow == "card" then some .anyObject
        else (parseNounPhrase cardPart).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      if let some cardPred := cardPred? then
        let afLow := lower (cleanClause afterEmb)
        if afLow.contains "its embalm cost is equal to its mana cost" ||
            afLow.contains "the embalm cost is equal to its mana cost" ||
            afLow.contains "the embalm cost is equal to that card's mana cost" ||
            afLow.contains "the embalm cost is equal to their mana costs" then
          return some #[.continuous cond? { zones := .yourGraveyard, pred := cardPred } .grantEmbalmEqualManaCost]
    -- Graveyard scavenge grant (`"Each <pred> card in your graveyard has scavenge..."`, Varolz, the Scar-Striped)
    if let some (cardPart, afterScav) := splitFirstCI? restEach " in your graveyard has scavenge" then
      let cardPred? : Option ObjectPred :=
        let cLow := lower (cleanClause cardPart)
        if cLow == "card" then some .anyObject
        else (parseNounPhrase cardPart).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      if let some cardPred := cardPred? then
        let afClean := cleanClause afterScav
        let afLow := lower afClean
        if afLow.contains "the scavenge cost is equal to its mana cost" ||
            afLow.contains "the scavenge cost is equal to that card's mana cost" ||
            afLow.contains "the scavenge cost is equal to the card's mana cost" ||
            afLow.contains "the scavenge cost is equal to their mana costs" then
          return some #[.continuous cond? { zones := .yourGraveyard, pred := cardPred } .grantScavengeEqualManaCost]
        else
          let costStr :=
            ((dropPrefixCI? afClean "—").orElse fun _ =>
             (dropPrefixCI? afClean "-")).getD afClean |>.trimAscii.copy
          if let some cost := parseCostSpec costStr then
            return some #[.continuous cond? { zones := .yourGraveyard, pred := cardPred } (.grantKeywords #[.scavenge cost])]
    -- Graveyard encore-equal-mana-value grant (`"Each <pred> card in your graveyard has encore {X}, where X is its mana value."`, `Graywater's Fixer`)
    if let some (cardPart, afterEnc) := splitFirstCI? restEach " in your graveyard has encore {x}" then
      let afLow := lower (cleanClause afterEnc)
      if afLow.contains "where x is its mana value" || afLow.contains "where x is that card's mana value" then
        let cardPred? : Option ObjectPred :=
          let cLow := lower (cleanClause cardPart)
          if cLow == "card" then some .anyObject
          else (parseNounPhrase cardPart).map fun np =>
            match np.filter.pred with
            | .isKind .card => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
            | other => other
        if let some cardPred := cardPred? then
          return some #[.continuous cond? { zones := .yourGraveyard, pred := cardPred } .grantEncoreEqualManaValue]
    -- Graveyard encore-equal-mana-cost grant (`"Each artifact creature card in your graveyard has encore. Its encore cost is equal to its mana cost."`, `Wire Surgeons`)
    if let some (cardPart, afterEnc) := splitFirstCI? restEach " in your graveyard has encore" then
      let afLow := lower (cleanClause afterEnc)
      if afLow.contains "encore cost is equal to its mana cost" || afLow.contains "encore cost is equal to their mana cost" then
        let cardPred? : Option ObjectPred :=
          let cLow := lower (cleanClause cardPart)
          if cLow == "card" then some .anyObject
          else (parseNounPhrase cardPart).map fun np =>
            match np.filter.pred with
            | .isKind .card => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
            | other => other
        if let some cardPred := cardPred? then
          return some #[.continuous cond? { zones := .yourGraveyard, pred := cardPred } .grantEncoreEqualManaCost]
    if let some (subjStr, kwStr) := splitFirstCI? restEach " has " then
      if !kwStr.contains '"' then
        let (subjCore0, grantFromZone?) : String × Option ZoneKind :=
          match dropSuffixCI? subjStr " from exile" with
          | some pre => (pre, some .exile)
          | none =>
            match dropSuffixCI? subjStr " from your graveyard" with
            | some pre => (pre, some .graveyard)
            | none => (subjStr, none)
        let (subjCore, oneOrMoreColors) :=
          match dropSuffixCI? subjCore0 " that's one or more colors" with
          | some pre => (pre, true)
          | none => (subjCore0, false)
        let scSl := LowerSlice.of subjCore
        let pred? : Option ObjectPred :=
          if scSl.low == "spell you cast" then some .anyObject
          else if let some pStr := scSl.dropSuffixLow? " spell you cast" then
            (parseNounPhrase (pStr ++ " spells")).map fun np =>
              match np.filter.pred with
              | .isKind .spell => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
              | other => other
          else none
        if let some basePred := pred? then
          let fullPred :=
            if oneOrMoreColors then
              if basePred == .anyObject then .colorCount .ge 1
              else ObjectPred.andAll #[basePred, .colorCount .ge 1]
            else basePred
          let kwLow := lower (stripTrailingPeriod (cleanClause kwStr))
          if kwLow == "replicate. the replicate cost is equal to its mana cost" ||
              kwLow == "replicate. the replicate cost is equal to their mana costs" then
            return some #[.ruleModifying cond? (.play (.grantKeywordToSpells .you fullPred (.replicate {}) false (fromZone? := grantFromZone?) (costEqualManaCost := true)))]
          if kwLow == "emerge. the emerge cost is equal to its mana cost" ||
              kwLow == "emerge. the emerge cost is equal to their mana costs" then
            return some #[.ruleModifying cond? (.play (.grantEmerge .you fullPred none none))]
          if let some afterEf := dropPrefixCI? kwStr "emerge from " then
            if let some (qStr, tailStr) := splitFirstCI? afterEf ". " then
              let tLow := lower (stripTrailingPeriod (cleanClause tailStr))
              if tLow == "the emerge cost is equal to its mana cost" ||
                  tLow == "the emerge cost is equal to their mana costs" then
                if let some qual := parseEmergeQuality? qStr then
                  return some #[.ruleModifying cond? (.play (.grantEmerge .you fullPred (some qual) none))]
          if let some kw := parseKeywordAbility kwStr then
            return some #[.ruleModifying cond? (.play (.grantKeywordToSpells .you fullPred kw false (fromZone? := grantFromZone?)))]
  return none

@[noinline] private def parseNovelPTBuffOrGoadStatic? (cond? : Option Condition)
    (bSl : LowerSlice) (cardName : String) : Option (Array StaticAbility) := Id.run do
  -- Meatsqueak: `"For every <N> <objs>, <scope> get(s) +P/+T"`
  if let some everyRest := bSl.dropPrefixLow? "for every " then
    if let some (everyPart, bodyPart) := splitFirstUnquotedCI? everyRest ", " then
      let b2Sl := LowerSlice.of bodyPart
      if let some (subjStr, ptStr) := (b2Sl.splitFirstLow? " get " false).orElse (fun _ => b2Sl.splitFirstLow? " gets " false) then
        match parseStaticScope? subjStr cardName, parsePTBonus? ptStr, parseValueExpr ("for every " ++ everyPart) with
        | some sc, some (p, t), some q =>
          let scale (k : Int) : ValueExpr :=
            if k == 0 then .const 0
            else if k == 1 then q
            else .binary .mul (.const k) q
          return some #[.continuous cond? sc (.modifyPT (scale p) (scale t))]
        | _, _, _ => pure ()

  -- Continuous `<scope> get(s) [an additional] +P/+T [and are goaded | for every N <objs> | for each <val> | and have/has <kws>]`
  let splitGets? := (bSl.splitFirstLow? " get " false).orElse (fun _ => bSl.splitFirstLow? " gets " false)
  if let some (subjStr, afterGets0) := splitGets? then
    let afterGets := (dropPrefixCI? afterGets0 "an additional ").getD afterGets0
    -- Muckslinger compound scopes: `"<scope1> and <scope2> get +P/+T"`
    if let some (sc1Str, sc2Str) := splitFirstUnquotedCI? subjStr " and " then
      if let (some sc1, some sc2, some (p, t)) :=
          (parseStaticScope? sc1Str cardName, parseStaticScope? sc2Str cardName, parsePTBonus? afterGets) then
        if sc1.zones != sc2.zones then
          return some #[
            .continuous cond? sc1 (.modifyPT (.const p) (.const t)),
            .continuous cond? sc2 (.modifyPT (.const p) (.const t))
          ]
    if let some sc := parseStaticScope? subjStr cardName then
      if let some ptStr := dropSuffixCI? afterGets " and are goaded" then
        if let some (p, t) := parsePTBonus? ptStr then
          return some #[
            .continuous cond? sc (.modifyPT (.const p) (.const t)),
            .ruleModifying cond? (.combat (.goaded (.matching sc)))
          ]
      if let some (ptStr, everyStr) := splitFirstCI? afterGets " for every " then
        if let (some (p, t), some q) := (parsePTBonus? ptStr, parseValueExpr ("for every " ++ everyStr)) then
          let scale (k : Int) : ValueExpr :=
            if k == 0 then .const 0
            else if k == 1 then q
            else .binary .mul (.const k) q
          return some #[.continuous cond? sc (.modifyPT (scale p) (scale t))]
      if let some (ptStr, eachStr0) := splitFirstCI? afterGets " for each " then
        let (eachStr, cantBlockBy?) : String × Option ObjectPred :=
          match splitFirstCI? eachStr0 " and can't be blocked by " with
          | some (ePart, blkPart) =>
            match parseNounPhrase blkPart with
            | some blkNp => (ePart, some blkNp.filter.pred)
            | none => (eachStr0, none)
          | none => (eachStr0, none)
        if let some (p, t) := parsePTBonus? ptStr then
          let val? := (parseValueExpr ("the number of " ++ eachStr)).orElse
            (fun _ => parseValueExpr ("for each " ++ eachStr))
          if let some v := val? then
            let scale (k : Int) : ValueExpr :=
              if k == 0 then .const 0
              else if k == 1 then v
              else .binary .mul (.const k) v
            let buff : StaticAbility := .continuous cond? sc (.modifyPT (scale p) (scale t))
            match cantBlockBy? with
            | some bp =>
              return some #[buff, .ruleModifying cond? (.combat (.cantBeBlockedBy (.matching sc) bp))]
            | none =>
              return some #[buff]
      let splitAndHas? := (splitFirstCI? afterGets " and have ").orElse
        (fun _ => splitFirstCI? afterGets " and has ")
      match splitAndHas? with
      | some (ptStr, kwStr) =>
        if let (some (p, t), some kws) := (parsePTBonus? ptStr, parseKeywordList? kwStr) then
          return some #[.continuous cond? sc (.all #[.modifyPT (.const p) (.const t), .grantKeywords kws])]
      | none =>
        if let some (p, t) := parsePTBonus? afterGets then
          return some #[.continuous cond? sc (.modifyPT (.const p) (.const t))]

  -- `"<scope> are/is goaded"`
  if let some subjStr := (bSl.dropSuffixLow? " are goaded").orElse
      (fun _ => bSl.dropSuffixLow? " is goaded") then
    if isSelfObjectPhrase subjStr then
      return some #[.ruleModifying cond? (.combat (.goaded .self))]
    else if let some sc := parseStaticScope? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.goaded (.matching sc)))]
  return none

@[noinline] private def parseNovelStaticFallbackCore (cond? : Option Condition) (bSl : LowerSlice)
    (cardName : String) : Option (Array StaticAbility) :=
  (parseNovelSpellCostOrGrantStatic? cond? bSl).orElse fun _ =>
  (parseNovelEachGrantStatic? cond? bSl).orElse fun _ =>
  parseNovelPTBuffOrGoadStatic? cond? bSl cardName

private def parseNovelStaticFallbackTail (cond? : Option Condition) (bSl : LowerSlice) (cardName : String) :
    Option (Array StaticAbility) := Id.run do
  -- `"<self> and <scope> have <kws>"` / `"<scope> have/has <kws>"`
  let splitHas? := (bSl.splitFirstLow? " have " false).orElse (fun _ => bSl.splitFirstLow? " has " false)
  if let some (subjStr, kwStr) := splitHas? then
    if !kwStr.contains '"' then
      if let some (s1, s2) := splitFirstCI? subjStr " and " then
        if isSelfObjectPhrase s1 then
          if let (some sc2, some kws) := (parseStaticScope? s2 cardName, parseKeywordList? kwStr) then
            return some #[
              .continuous cond? StaticAbility.scopeSelf (.grantKeywords kws),
              .continuous cond? sc2 (.grantKeywords kws)
            ]
      if let (some sc, some kws) := (parseStaticScope? subjStr cardName, parseKeywordList? kwStr) then
        return some #[.continuous cond? sc (.grantKeywords kws)]
  return none

private def parseNovelStaticFallback (cond? : Option Condition) (body : String) (cardName : String) :
    Option (Array StaticAbility) :=
  let bSl := LowerSlice.of body
  match parseNovelStaticFallbackCore cond? bSl cardName with
  | some res => some res
  | none =>
    -- Tsagan: `"<scope1> has <kws1> and <scope2> have <kws2>"`
    let tsagan? : Option (Array StaticAbility) :=
      match hsplit : bSl.splitFirstLow? " and " false with
      | some (lhsClause, rhsClause) =>
        have hlt := LowerSlice.splitFirstLow?_utf8ByteSize_lt (LowerSlice.of_valid body) hsplit
        have _hlhs : lhsClause.utf8ByteSize < body.utf8ByteSize := hlt.1
        have _hrhs : rhsClause.utf8ByteSize < body.utf8ByteSize := hlt.2
        if ((lower lhsClause).contains " has " || (lower lhsClause).contains " have ") &&
            ((lower rhsClause).contains " has " || (lower rhsClause).contains " have ") then
          match parseNovelStaticFallback cond? lhsClause cardName, parseNovelStaticFallback cond? rhsClause cardName with
          | some a, some b => some (a ++ b)
          | _, _ => none
        else none
      | none => none
    match tsagan? with
    | some res => some res
    | none => parseNovelStaticFallbackTail cond? bSl cardName
termination_by body.utf8ByteSize

/-! ### Unified `StaticAbility` Entry Point -/

private def normStaticCm : ContinuousModification → ContinuousModification
  | .applyRule (.combat (.cantBeBlocked .self)) => .grantStatic #[StaticAbility.cantBeBlocked]
  | .all ms => .all (ms.attach.map fun ⟨m, _⟩ => normStaticCm m)
  | other => other

/-- Section 0b: CR 702.87 Leveler striation (`LEVEL lo-hi\n[P/T]\n<abilities>` / `LEVEL lo+\n...`)
and MB2 playtest structured statics (`Thrusters N → ...`, `Catch of the Day`, `Secret Mission`,
`Quest checklist`, `Legacy options`, `Starting Town NPC`, `Planeswalkerificate`). -/
@[noinline] private def parseLevelAndPlaytestBlockStatic? (qp : QuotedAbilityParsers)
    (recParse : String → Option (Array StaticAbility)) (rawTrim cardName : String) :
    Option (Array StaticAbility) := Id.run do
  -- 1. CR 702.87 Leveler striation (`LEVEL lo-hi` / `LEVEL lo+`)
  if let some restLvl := dropPrefixCI? rawTrim "level " then
    let lines := restLvl.splitOn "\n" |>.map (fun l => (preprocessOracleLine l).trimAscii.copy) |>.filter (!·.isEmpty)
    if let hdr :: bodyLines := lines then
      let hdrClean := hdr.trimAscii.copy.replace "−" "-" |>.replace "–" "-"
      let cond? : Option Condition :=
        if let some loStr := dropSuffixCI? hdrClean "+" then
          (loStr.trimAscii.copy.toNat?).map fun lo =>
            .cmp .ge (.counterCount (some .level) .this) (.const (Int.ofNat lo))
        else match hdrClean.splitOn "-" with
          | [loStr, hiStr] =>
            match loStr.trimAscii.copy.toNat?, hiStr.trimAscii.copy.toNat? with
            | some lo, some hi =>
              some (.all #[
                .cmp .ge (.counterCount (some .level) .this) (.const (Int.ofNat lo)),
                .cmp .le (.counterCount (some .level) .this) (.const (Int.ofNat hi))
              ])
            | _, _ => none
          | _ => none
      if let some cond := cond? then
        let mut mods : Array ContinuousModification := #[]
        for abLine in bodyLines do
          let isPtLine : Option (Int × Int) :=
            match abLine.splitOn "/" with
            | [pStr, tStr] =>
              match pStr.trimAscii.copy.toNat?, tStr.trimAscii.copy.toNat? with
              | some pv, some tv => some (Int.ofNat pv, Int.ofNat tv)
              | _, _ => none
            | _ => none
          if let some (pv, tv) := isPtLine then
            mods := mods.push (.setBasePT (some (.const pv)) (some (.const tv)))
            continue
          let (_, abBody) := extractLeadingLabel abLine
          let abLow := lower abBody
          if !hasTopLevelColon abBody && !abBody.contains '"' then
            if let some kws := parseKeywordLine abBody then
              if !kws.isEmpty then
                mods := mods.push (.grantKeywords kws)
                continue
          if hasTopLevelColon abBody then
            match qp.parseActivated abLine cardName with
            | some ab => mods := mods.push (.grantActivated #[ab]); continue
            | none => return none
          if abLow.startsWith "when " || abLow.startsWith "whenever " || abLow.startsWith "at " then
            match qp.parseTriggeredMany abLine cardName with
            | some trs => mods := mods.push (.grantTriggered trs); continue
            | none => return none
          match recParse abLine with
          | some sas => mods := mods.push (.grantStatic sas); continue
          | none => return none
        if hmods : 0 < mods.size then
          let combined := if mods.size == 1 then mods[0] else .all mods
          return some #[.continuous (some cond) StaticAbility.scopeSelf combined]

  -- 2. Vuzzle Spaceship (`Thrusters 6 → Flying`, `Lasers 3 → Whenever ...`)
  if !rawTrim.contains '\n' then
    if let some (lhs, rhs) := splitFirstCI? rawTrim " → " then
      let ws := splitWords lhs
      if hws : ws.size ≥ 2 then
        if let some n := ws[ws.size - 1].toNat? then
          let cond : Condition := .cmp .ge (.counterCount (some .plusOnePlusOne) .this) (.const (Int.ofNat n))
          let rhsClean := rhs.trimAscii.copy
          let rLow := lower rhsClean
          if !hasTopLevelColon rhsClean && !rhsClean.contains '"' then
            if let some kws := parseKeywordLine rhsClean then
              if !kws.isEmpty then
                return some #[.continuous (some cond) StaticAbility.scopeSelf (.grantKeywords kws)]
          if rLow.startsWith "when " || rLow.startsWith "whenever " || rLow.startsWith "at " then
            if let some trs := qp.parseTriggeredMany rhsClean cardName then
              return some #[.continuous (some cond) StaticAbility.scopeSelf (.grantTriggered trs)]
          if hasTopLevelColon rhsClean then
            if let some ab := qp.parseActivated rhsClean cardName then
              return some #[.continuous (some cond) StaticAbility.scopeSelf (.grantActivated #[ab])]

  -- 3. Catch of the Day (`asEntersChooseModular`) — both Gatherer block and canonical rendered form
  let lowTrim := lower rawTrim
  if lowTrim.startsWith "as " && lowTrim.contains "choose one for each of the following" then
    let lines := rawTrim.splitOn "\n" |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    let mut kws : Array KeywordAbility := #[]
    let mut trigs : Array Effect := #[]
    let mut sizes : Array (Int × Int) := #[]
    for ln in lines.drop 1 do
      if let some (hdr, optsRaw) := splitFirstCI? ln " → " then
        let hLow := lower (cleanClause hdr)
        let items := optsRaw.splitOn ";" |>.map (fun p =>
          let c := stripTrailingPeriod (p.trimAscii.copy)
          (dropPrefixCI? c "or ").getD c |>.trimAscii.copy) |>.filter (!·.isEmpty)
        if hLow == "keyword" then
          for it in items do
            if let some kw := parseKeywordAbility it then kws := kws.push kw
        else if hLow.startsWith "whenever " then
          for it in items do
            if let some eff := qp.parseEffect it cardName then trigs := trigs.push eff
        else if hLow == "size" then
          for it in items do
            if let [pS, tS] := it.splitOn "/" then
              if let (some pv, some tv) := (pS.trimAscii.copy.toNat?, tS.trimAscii.copy.toNat?) then
                sizes := sizes.push (Int.ofNat pv, Int.ofNat tv)
    if !kws.isEmpty && !trigs.isEmpty && !sizes.isEmpty then
      return some #[.replacement none (.asEntersChooseModular kws trigs sizes)]
  if lowTrim.startsWith "as " && lowTrim.contains " enters, choose one of [" then
    if let some (_, rest1) := splitFirstCI? rawTrim "choose one of [" then
      if let some (kwPart, rest2) := splitFirstCI? rest1 "], one of [" then
        if let some (trPart, rest3) := splitFirstCI? rest2 "], and one of [" then
          if let some (szPart, _) := splitFirstCI? rest3 "]" then
            let kwItems := kwPart.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
            let kws := kwItems.filterMap parseKeywordAbility |>.toArray
            let trItems := trPart.splitOn ";" |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
            let trigs := trItems.filterMap (fun s => qp.parseEffect s cardName) |>.toArray
            let szItems := szPart.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
            let sizes := szItems.filterMap (fun s =>
              match s.splitOn "/" with
              | [pS, tS] =>
                match pS.trimAscii.copy.toNat?, tS.trimAscii.copy.toNat? with
                | some pv, some tv => some (Int.ofNat pv, Int.ofNat tv)
                | _, _ => none
              | _ => none) |>.toArray
            if kws.size == kwItems.length && trigs.size == trItems.length && sizes.size == szItems.length then
              return some #[.replacement none (.asEntersChooseModular kws trigs sizes)]

  -- 4. Marchesa's Surprise Party (`PlaytestStaticSpec.secretMission`)
  if (rawTrim.startsWith "•" && lowTrim.contains "reward — ") || lowTrim.startsWith "secret mission — " then
    let (objPart, rewPart?) : String × Option String :=
      match splitFirstCI? rawTrim "Reward — " with
      | some (a, b) => (a, some b)
      | none =>
        match splitFirstCI? rawTrim "Reward: " with
        | some (a, b) =>
          ((dropPrefixCI? a "secret mission — ").getD a, some b)
        | none => (rawTrim, none)
    if let some rewStr := rewPart? then
      let bullets := objPart.splitOn "•" |>.map (fun s => stripTrailingPeriod (s.trimAscii.copy)) |>.filter (!·.isEmpty)
      let conds := bullets.filterMap (fun s => parseStaticOrInstrCond? s cardName) |>.toArray
      if !conds.isEmpty && conds.size == bullets.length then
        if let some rewEff := qp.parseEffect rewStr cardName then
          return some #[.playtest (.secretMission conds rewEff)]

  -- 5. Map to Lorthos's Temple (`PlaytestStaticSpec.questChecklist`)
  if (lowTrim.startsWith "whenever you complete one of the following objectives" && rawTrim.contains '□') ||
      lowTrim.startsWith "quest checklist — " then
    if lowTrim.startsWith "quest checklist — " then
      if let some (objRaw, compRaw) := splitFirstCI? ((dropPrefixCI? rawTrim "quest checklist — ").getD rawTrim) " Completion: " then
        let boxes := objRaw.splitOn "□" |>.map (fun s => stripTrailingPeriod (s.trimAscii.copy)) |>.filter (!·.isEmpty)
        let pats := boxes.filterMap (fun b =>
          let trigStr := s!"Whenever {b}, draw a card."
          (qp.parseTriggered trigStr cardName).map (·.pattern)) |>.toArray
        if !pats.isEmpty && pats.size == boxes.length then
          if let some rewEff := qp.parseEffect compRaw cardName then
            return some #[.playtest (.questChecklist pats rewEff)]
    else
      let lines := rawTrim.splitOn "\n" |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
      if let hdr :: boxLines := lines then
        let rewStr :=
          match splitFirstCI? hdr "If you do, " with
          | some (_, r) => r
          | none => hdr
        let pats := boxLines.filterMap (fun bl =>
          let b0 := ((dropPrefixCI? bl "□").getD bl).trimAscii.copy
          let (_, bBody) := extractLeadingLabel b0
          let trigStr := s!"Whenever {stripTrailingPeriod bBody}, draw a card."
          (qp.parseTriggered trigStr cardName).map (·.pattern)) |>.toArray
        if !pats.isEmpty && pats.size == boxLines.length then
          if let some rewEff := qp.parseEffect rewStr cardName then
            return some #[.playtest (.questChecklist pats rewEff)]

  -- 6. Built Bear (`PlaytestStaticSpec.legacyOptions`)
  let parseLegacyOne (rawOpt : String) : Option GrantedAbility :=
    let s := stripTrailingPeriod (rawOpt.trimAscii.copy)
    if let some kw := parseKeywordAbility s then some (.keyword kw)
    else if s.startsWith "+" || s.startsWith "-" then
      match s.splitOn "/" with
      | [pS, tS] =>
        match parseSignedVal? pS, parseSignedVal? tS with
        | some pv, some tv =>
          some (.static (.continuous none StaticAbility.scopeSelf (.modifyPT pv tv)))
        | _, _ => none
      | _ => none
    else if hasTopLevelColon s then
      (qp.parseActivated s cardName).map GrantedAbility.activated
    else if (lower s).startsWith "when " || (lower s).startsWith "whenever " || (lower s).startsWith "at " then
      (qp.parseTriggered s cardName).map GrantedAbility.triggered
    else
      let sUnq := if s.startsWith "\"" && s.endsWith "\"" && s.length ≥ 2 then ((s.drop 1).copy.dropEnd 1).copy else s
      if hasTopLevelColon sUnq then (qp.parseActivated sUnq cardName).map GrantedAbility.activated
      else if (lower sUnq).startsWith "when " || (lower sUnq).startsWith "whenever " || (lower sUnq).startsWith "at " then
        (qp.parseTriggered sUnq cardName).map GrantedAbility.triggered
      else (recParse sUnq).bind fun sas => sas[0]?.map GrantedAbility.static
  if lowTrim.startsWith "legacy options: " then
    let body := stripTrailingPeriod ((dropPrefixCI? rawTrim "legacy options: ").getD rawTrim)
    let items := body.splitOn ";" |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    let mut costs : Array Nat := #[]
    let mut abs : Array GrantedAbility := #[]
    let mut ok := !items.isEmpty
    for it in items do
      if it.startsWith "[" then
        match it.splitOn "]" with
        | cRaw :: rest =>
          match ((cRaw.drop 1).copy.trimAscii.copy).toNat?, parseLegacyOne (String.intercalate "]" rest) with
          | some c, some ga => costs := costs.push c; abs := abs.push ga
          | _, _ => ok := false; break
        | [] => ok := false; break
      else if it.startsWith "(" then
        match it.splitOn ")" with
        | cRaw :: rest =>
          match ((cRaw.drop 1).copy.trimAscii.copy).toNat?, parseLegacyOne (String.intercalate ")" rest) with
          | some c, some ga => costs := costs.push c; abs := abs.push ga
          | _, _ => ok := false; break
        | [] => ok := false; break
      else ok := false; break
    if ok then return some #[.playtest (.legacyOptions costs abs)]
  if rawTrim.contains '→' && lowTrim.contains "point" then
    let lines := rawTrim.splitOn "\n" |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    let mut costs : Array Nat := #[]
    let mut abs : Array GrantedAbility := #[]
    let mut ok := !lines.isEmpty
    for ln in lines do
      match splitFirstCI? ln " → " with
      | some (lhs, rhs) =>
        let costWord := (splitWords lhs).getD 0 ""
        match parseNatWord? costWord with
        | some c =>
          let items := rhs.splitOn ";" |>.map (fun p =>
            let s := stripTrailingPeriod (p.trimAscii.copy)
            (dropPrefixCI? s "or ").getD s |>.trimAscii.copy) |>.filter (!·.isEmpty)
          for it in items do
            match parseLegacyOne it with
            | some ga => costs := costs.push c; abs := abs.push ga
            | none => ok := false; break
        | none => ok := false; break
      | none => ok := false; break
    if ok && !costs.isEmpty then return some #[.playtest (.legacyOptions costs abs)]

  -- 7. Starting Town NPC (`PlaytestStaticSpec.grantAdventureInHand`)
  if lowTrim.startsWith "each creature card in your hand has " &&
      (lowTrim.contains " adventure " || lowTrim.contains "adventure \"") then
    if let some (_, afterNamed) := splitFirstCI? rawTrim " adventure sorcery named " then
      if let some (advName, effQuote) := splitFirstCI? afterNamed " with \"" then
        let effStr := (effQuote.splitOn "\"").headD "" |>.trimAscii.copy
        if let some (_, afterA) := splitFirstCI? rawTrim " has a " then
          let mcStr := (afterA.splitOn " ").headD ""
          if let (some mc, some eff) := (parseManaCost? mcStr, qp.parseEffect effStr cardName) then
            return some #[.playtest (.grantAdventureInHand (.hasType .creature) advName.trimAscii.copy mc #[.sorcery] eff)]
    if let some (_, afterAdv) := splitFirstCI? rawTrim "has Adventure \"" then
      let inner := (afterAdv.splitOn "\"").headD "" |>.trimAscii.copy
      if let some (headPart, effStr) := splitFirstCI? inner " — " then
        if let some (nameMc, tyParen) := splitFirstCI? headPart " (" then
          let tyClean := (tyParen.splitOn ")").headD "" |>.trimAscii.copy
          if let some ty := CardType.ofOracle? (lower tyClean) then
            if let some (advName, mcTail) := splitFirstCI? nameMc " {" then
              let mcStr := "{" ++ mcTail
              if let (some mc, some eff) := (parseManaCost? mcStr, qp.parseEffect effStr cardName) then
                return some #[.playtest (.grantAdventureInHand (.hasType .creature) advName.trimAscii.copy mc #[ty] eff)]

  -- 8. Planeswalkerificate (`toughnessIsLoyalty` + planeswalker type + can't block + granted loyalty abilities)
  if lowTrim.startsWith "once on each of your odd-numbered" then
    return some #[.ruleModifying none (.playtest .eurogameProductionRule)]
  if lowTrim.startsWith "enchanted creature's toughness becomes its loyalty" ||
      lowTrim.startsWith "enchanted permanent's toughness becomes its loyalty" then
    return some #[.ruleModifying none (.playtest (.toughnessIsLoyalty StaticAbility.scopeEnchantedCreature))]
  if lowTrim.startsWith "enchanted creature is a planeswalker in addition to its other types" &&
      lowTrim.contains "toughness becomes its loyalty" && rawTrim.contains '\n' then
    let lines := rawTrim.splitOn "\n" |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    let loyLines := lines.drop 1
    let mut granted : Array ActivatedAbility := #[]
    let mut ok := !loyLines.isEmpty
    for ll in loyLines do
      match qp.parseActivated ll cardName with
      | some ab => granted := granted.push ab
      | none => ok := false; break
    if ok then
      let allMods : Array ContinuousModification := #[
        .modifyTypes { mode := .add, types := #[.planeswalker] },
        .applyRule (.combat (.cantBlock .self none))
      ] ++ granted.map (fun ab => .grantActivated #[ab])
      return some #[
        .continuous none StaticAbility.scopeEnchantedCreature (.all allMods),
        .ruleModifying none (.playtest (.toughnessIsLoyalty StaticAbility.scopeEnchantedCreature))
      ]

  return none

/-- Section 0: CR 722.2 Station striation (`N+ | [P/T] <abilities>[\n<more abilities>]`).
Returns `some res` whenever `rawTrim` has a station-striation header (preserving committed
`none` rejections without falling through), or `none` when not a station striation. -/
private def parseStationStriationStatic? (qp : QuotedAbilityParsers)
    (recParse : String → Option (Array StaticAbility)) (rawTrim cardName : String) :
    Option (Option (Array StaticAbility)) := Id.run do
  let digits := (rawTrim.takeWhile Char.isDigit).copy
  if !(!digits.isEmpty && ((rawTrim.drop digits.length).copy.startsWith "+ |")) then
    return none
  let some n := digits.toNat? | return none
  if n == 0 then return none
  let afterBar := ((rawTrim.drop (digits.length + 3)).copy).trimAscii.copy
  let rawLines := afterBar.splitOn "\n" |>.map (fun l => (preprocessOracleLine l).trimAscii.copy) |>.filter (!·.isEmpty)
  let mut mods : Array ContinuousModification := #[]
  let mut abLines : List String := rawLines
  -- Optional `[P/T]` header on the first line (CR 722.2c: becomes an artifact creature with base P/T)
  match rawLines with
  | first :: rest =>
    if first.startsWith "[" then
      match first.splitOn "]" with
      | ptInner :: tailParts =>
        let ptStr := (ptInner.drop 1).copy.trimAscii.copy
        let tailStr := (String.intercalate "]" tailParts).trimAscii.copy
        match ptStr.splitOn "/" with
        | [pStr, tStr] =>
          match parseNatWord? pStr.trimAscii.copy, parseNatWord? tStr.trimAscii.copy with
          | some pv, some tv =>
            mods := mods.push (.modifyTypes { mode := .add, types := #[.creature] })
            mods := mods.push (.setBasePT (some (.const (Int.ofNat pv))) (some (.const (Int.ofNat tv))))
            abLines := if tailStr.isEmpty then rest else tailStr :: rest
          | _, _ => return some none
        | _ => return some none
      | _ => return some none
  | [] => pure ()
  for abLine in abLines do
    let (_, abBody) := extractLeadingLabel abLine
    let abLow := lower abBody
    if !hasTopLevelColon abBody && !abBody.contains '"' then
      if let some kws := parseKeywordLine abBody then
        if !kws.isEmpty then
          mods := mods.push (.grantKeywords kws)
          continue
    if hasTopLevelColon abBody then
      match qp.parseActivated abLine cardName with
      | some ab => mods := mods.push (.grantActivated #[ab]); continue
      | none => return some none
    if abLow.startsWith "when " || abLow.startsWith "whenever " || abLow.startsWith "at " then
      match qp.parseTriggeredMany abLine cardName with
      | some trs => mods := mods.push (.grantTriggered trs); continue
      | none => return some none
    match recParse abLine with
    | some sas => mods := mods.push (.grantStatic sas); continue
    | none => return some none
  if hmods : 0 < mods.size then
    let combined := if mods.size == 1 then mods[0] else .all mods
    let cond : Condition := .cmp .ge (.counterCount (some .charge) .this) (.const (Int.ofNat n))
    return some (some #[.continuous (some cond) StaticAbility.scopeSelf combined])
  return some none

/-- CR 702.178a–b (`Max speed — [Ability]`) and CR 702.186a–b (`∞ — [Ability]`):
static ability meaning `"As long as <cond>, this object has '[Ability].'"` -/
@[noinline] private def parsePrefixedSelfGrantStatic? (cond : Condition)
    (qp : QuotedAbilityParsers)
    (recParse : String → Option (Array StaticAbility)) (body0 cardName : String) :
    Option (Array StaticAbility) := Id.run do
  let wrap (mod : ContinuousModification) : Option (Array StaticAbility) :=
    some #[.continuous (some cond) StaticAbility.scopeSelf mod]
  let (innerLbl?, innerBody) := extractLeadingLabel body0
  let innerLow := lower innerBody
  if innerLow.startsWith "equip " && !hasTopLevelColon innerBody && innerBody.contains '.' then
    if let some ab := qp.parseActivated body0 cardName then
      return wrap (.grantActivated #[ab])
  if innerLbl?.isNone && !hasTopLevelColon innerBody && !innerBody.contains '"' then
    if let some kws := parseKeywordLine innerBody then
      if !kws.isEmpty then
        return wrap (.grantKeywords kws)
  if hasTopLevelColon innerBody then
    match splitFirstCI? body0 " When that mana is spent " with
    | some (actText, trigRest) =>
      if let some ab := qp.parseActivated actText cardName then
        if let some trs := qp.parseTriggeredMany ("When that mana is spent " ++ trigRest) cardName then
          if !trs.isEmpty then
            return wrap (.all #[.grantActivated #[ab], .grantTriggered trs])
      return none
    | none =>
      if let some ab := qp.parseActivated body0 cardName then
        return wrap (.grantActivated #[ab])
      return none
  if innerLbl? == some .toSolve ||
      innerLow.startsWith "when " || innerLow.startsWith "whenever " || innerLow.startsWith "at " then
    if let some trs := qp.parseTriggeredMany body0 cardName then
      if !trs.isEmpty then
        return wrap (.grantTriggered trs)
    return none
  if let some sas := recParse body0 then
    if !sas.isEmpty then
      return wrap (.grantStatic sas)
  return none

private def parseStaticRuleSubject? (subjStr cardName : String) : Option StaticSubject :=
  if DiscourseCtx.isSelfPhrase subjStr || lower (cleanClause subjStr) == "it" then some .self
  else (parseStaticScope? subjStr cardName).map .matching

/-- Sections 3b–3c: CDAs, cast restriction, max hand size, and extra triggers. -/
@[noinline] private def parseCdaAndCastRuleStatic? (cond? : Option Condition) (b1Sl : LowerSlice)
    (cardName : String) : Option (Array StaticAbility) := Id.run do
  -- CR 604.3 subtype-addition CDA (`"~ is also a Cleric, Rogue, Warrior, and Wizard"`, e.g. Burakos / Tajuru Paragon / Stonework Packbeast)
  if cond?.isNone then
    if let some rawSubList := (b1Sl.dropPrefixLow? "this card is also ").orElse fun _ =>
        (b1Sl.dropPrefixLow? "this permanent is also ").orElse fun _ =>
        b1Sl.dropPrefixLow? "this creature is also " then
      let bodySub := ((dropPrefixCI? rawSubList "an ").orElse fun _ => dropPrefixCI? rawSubList "a ") |>.getD rawSubList
      let parts :=
        (bodySub.splitOn ",").flatMap fun seg =>
          let s := cleanClause seg
          if let some afterAnd := dropPrefixCI? s "and " then [cleanClause afterAnd]
          else
            match splitFirstCI? s " and " with
            | some (a, b) => [cleanClause a, cleanClause b]
            | none => [s]
        |>.filter (!·.isEmpty)
      if !parts.isEmpty then
        let parsed := parts.filterMap CardSubtype.ofOracle?
        if parsed.length == parts.length then
          return some #[.characteristicDefining (.setTypes { mode := .add, subtypes := parsed.toArray })]

  -- 3b. CDAs (`This power is equal to ...`, `power and toughness are each equal to ...`, Tarmogoyf/Subgoyf CDA)
  if b1Sl.startsWithLow "this permanent's power and toughness are each equal to " ||
      b1Sl.startsWithLow "this creature's power and toughness are each equal to " then
    if let some (pPart, tPart) := b1Sl.splitFirstLow? " and its toughness is equal to " then
      let pValStr := ((dropPrefixCI? pPart "this permanent's power and toughness are each equal to ").orElse fun _ =>
        dropPrefixCI? pPart "this creature's power and toughness are each equal to ") |>.getD pPart
      if lower tPart == "that number plus 1" then
        if let some pv := parseValueExpr pValStr then
          return some #[.characteristicDefining (.setPT (some pv) (some (.binary .add pv (.const 1))))]
  if let some valStr := (b1Sl.dropPrefixLow? "this permanent's power and toughness are each equal to ").orElse
      (fun _ => b1Sl.dropPrefixLow? "this creature's power and toughness are each equal to ") then
    if let some v := parseValueExpr valStr then
      return some #[.characteristicDefining (.setPT (some v) (some v))]
  if let some valStr := (b1Sl.dropPrefixLow? "this power is equal to ").orElse fun _ =>
      (b1Sl.dropPrefixLow? "this permanent's power is equal to ").orElse fun _ =>
      (b1Sl.dropPrefixLow? "this creature's power is equal to ").orElse fun _ =>
      (b1Sl.dropPrefixLow? "this vehicle's power is equal to ").orElse fun _ =>
      (b1Sl.dropPrefixLow? "this permanent's base power is equal to ").orElse fun _ =>
      b1Sl.dropPrefixLow? "this creature's base power is equal to " then
    if !valStr.contains " and its toughness is equal to " then
      if let some v := parseValueExpr valStr then
        return some #[.characteristicDefining (.setPT (some v) none)]
  if let some valStr := (b1Sl.dropPrefixLow? "this toughness is equal to ").orElse fun _ =>
      (b1Sl.dropPrefixLow? "this permanent's toughness is equal to ").orElse fun _ =>
      (b1Sl.dropPrefixLow? "this creature's toughness is equal to ").orElse fun _ =>
      (b1Sl.dropPrefixLow? "this permanent's base toughness is equal to ").orElse fun _ =>
      b1Sl.dropPrefixLow? "this creature's base toughness is equal to " then
    if let some v := parseValueExpr valStr then
      return some #[.characteristicDefining (.setPT none (some v))]
  if b1Sl.startsWithLow "this creature's power is equal to " || b1Sl.startsWithLow "this permanent's power is equal to " || b1Sl.startsWithLow "this vehicle's power is equal to " then
    if let some (pPart, tPart) := b1Sl.splitFirstLow? " and its toughness is equal to " then
      let pValStr := ((dropPrefixCI? pPart "this creature's power is equal to ").orElse fun _ =>
        (dropPrefixCI? pPart "this permanent's power is equal to ").orElse fun _ =>
        dropPrefixCI? pPart "this vehicle's power is equal to ") |>.getD pPart
      if lower tPart == "that number plus 1" then
        if let some pv := parseValueExpr pValStr then
          return some #[.characteristicDefining (.setPT (some pv) (some (.binary .add pv (.const 1))))]
      else if let some pv := parseValueExpr pValStr then
        if let some tv := parseValueExpr tPart then
          return some #[.characteristicDefining (.setPT (some pv) (some tv))]

  -- 3c. Cast restriction, max hand size, extra triggers
  if let some (whoStr, tail) := b1Sl.splitFirstLow? " can't cast spells or activate abilities of " then
    let (subjStr, unlessMana) :=
      match dropSuffixCI? tail " unless they're mana abilities" with
      | some pre => (pre, true)
      | none => (tail, false)
    let who? : Option PlayerFilter :=
      match lower (cleanClause whoStr) with
      | "your opponents" | "opponents" => some .opponent
      | "players" | "each player" => some .any
      | "you" => some .you
      | _ => parsePlayerFilter? whoStr
    if let (some who, some subj) := (who?, parseStaticRuleSubject? subjStr cardName) then
      return some #[.ruleModifying cond? (.all #[
        .player (.cantCastSpells who .anyObject),
        .game (.cantActivateAbilitiesOf subj unlessMana who)
      ])]
  if let some (whoStr, tail) := b1Sl.splitFirstLow? " can't activate abilities of " then
    let (subjStr, unlessMana) :=
      match dropSuffixCI? tail " unless they're mana abilities" with
      | some pre => (pre, true)
      | none => (tail, false)
    let who? : Option PlayerFilter :=
      match lower (cleanClause whoStr) with
      | "your opponents" | "opponents" => some .opponent
      | "players" | "each player" => some .any
      | "you" => some .you
      | _ => parsePlayerFilter? whoStr
    if let (some who, some subj) := (who?, parseStaticRuleSubject? subjStr cardName) then
      return some #[.ruleModifying cond? (.game (.cantActivateAbilitiesOf subj unlessMana who))]
  if let some uStr := b1Sl.dropPrefixLow? "you can't cast this spell unless " then
    if let some uCond := parseStaticOrInstrCond? uStr cardName then
      return some #[.ruleModifying cond? (.play (.castRestriction uCond))]
  if let some nStr := b1Sl.dropPrefixLow? "your maximum hand size is " then
    if let some n := parseNatWord? nStr then
      return some #[.ruleModifying cond? (.player (.maxHandSize .you (some n)))]
  if let some (whoPart, valStr0) := b1Sl.splitFirstLow? " maximum hand size is " then
    let whoClean := (dropSuffixCI? whoPart "'s").getD whoPart
    let who? : Option PlayerFilter :=
      if lower whoClean == "your" || lower whoClean == "you" then some .you
      else parsePlayerFilter? whoClean
    if let some who := who? then
      if let some redStr := dropPrefixCI? valStr0 "reduced by " then
        if let some n := parseNatWord? redStr then
          return some #[.ruleModifying cond? (.player (.maxHandSizeDelta who (-(Int.ofNat n))))]
      if let some incStr := dropPrefixCI? valStr0 "increased by " then
        if let some n := parseNatWord? incStr then
          return some #[.ruleModifying cond? (.player (.maxHandSizeDelta who (Int.ofNat n)))]
      let valStr := (dropPrefixCI? valStr0 "equal to ").getD valStr0
      if let some v := parseValueExpr valStr then
        return some #[.ruleModifying cond? (.player (.maxHandSizeExpr who v))]
  if let some r := b1Sl.dropPrefixLow? "if a triggered ability of " then
    if let some (scopeStr, _) := (splitFirstUnquotedCI? r " triggers, that ability triggers an additional time").orElse
        (fun _ => splitFirstUnquotedCI? r " triggers, it triggers an additional time") then
      -- Echoes of Eternity: `"a colorless spell you control or another colorless permanent you control"`
      if let some (spPart, permPart) := splitFirstCI? scopeStr " spell you control or " then
        match parseNounPhrase (spPart ++ " spell"), parseStaticScope? permPart cardName with
        | some spNp, some permScope =>
          let spPred := match spNp.filter.pred with
            | .isKind .spell => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
            | other => other
          return some #[.ruleModifying cond? (.trigger (.extraTrigger permScope 1 none false (some spPred)))]
        | _, _ => pure ()
      if let some scope := parseStaticScope? scopeStr cardName then
        return some #[.ruleModifying cond? (.trigger (.extraTrigger scope 1))]
  return none

/-- Section 3d (part 1): attack tax, max attackers/blockers, and attack-once / block-only / defender rules. -/
@[noinline] private def parseCombatLimitStatic? (cond? : Option Condition) (b1Sl : LowerSlice)
    (cardName : String) : Option (Array StaticAbility) := Id.run do
  if let some r := b1Sl.dropPrefixLow? "creatures can't attack you or planeswalkers you control unless their controller pays " then
    if let some (costForPart, wherePart) := splitFirstUnquotedCI? r ", where x is " then
      let _ := costForPart
      if let some dynV := parseValueExpr wherePart then
        return some #[.ruleModifying cond? (.combat (.attackTax (.hasType .creature) .you {} true false (some dynV)))]
    let costStr := (splitFirstUnquotedCI? r " for each").map Prod.fst |>.getD r
    if let some cs := parseCostSpec costStr then
      return some #[.ruleModifying cond? (.combat (.attackTax (.hasType .creature) .you cs true false))]
  if let some r := b1Sl.dropPrefixLow? "creatures can't attack planeswalkers you control unless their controller pays " then
    let costStr := (splitFirstUnquotedCI? r " for each").map Prod.fst |>.getD r
    if let some cs := parseCostSpec costStr then
      return some #[.ruleModifying cond? (.combat (.attackPlaneswalkerTax (.hasType .creature) (.all #[.hasType .planeswalker, .controlledBy .you]) cs))]
  if let some (subjStr, blkTail) := b1Sl.splitFirstLow? " can block " false then
    if let some cntPart := dropSuffixCI? blkTail " each combat" then
      let n? : Option Nat :=
        let cLow := lower (cleanClause cntPart)
        if cLow == "an additional creature" then some 1
        else (dropSuffixCI? cntPart " additional creatures").bind parseNatWord?
      if let (some subj, some n) := (parseStaticRuleSubject? subjStr cardName, n?) then
        return some #[.ruleModifying cond? (.combat (.canBlockAdditional subj n))]
  if let some subjStr := b1Sl.dropSuffixLow? " can't be blocked unless all creatures defending player controls block it" then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.cantBeBlockedUnlessAllBlock subj))]
  if let some restLethal := b1Sl.dropPrefixLow? "lethal damage dealt to " then
    if let some scopeStr := (dropSuffixCI? restLethal " is determined by their power rather than their toughness").orElse
        (fun _ => dropSuffixCI? restLethal " is determined by its power rather than its toughness") then
      if let some scope := parseStaticScope? scopeStr cardName then
        return some #[.ruleModifying cond? (.game (.lethalDamageByPower scope))]
  if let some r := b1Sl.dropPrefixLow? "creatures can't attack you unless their controller pays " then
    if let some (costForPart, wherePart) := splitFirstUnquotedCI? r ", where x is " then
      let _ := costForPart
      if let some dynV := parseValueExpr wherePart then
        return some #[.ruleModifying cond? (.combat (.attackTax (.hasType .creature) .you {} false false (some dynV)))]
    let costStr := (splitFirstUnquotedCI? r " for each").map Prod.fst |>.getD r
    if let some cs := parseCostSpec costStr then
      return some #[.ruleModifying cond? (.combat (.attackTax (.hasType .creature) .you cs))]
  if let some r := b1Sl.dropPrefixLow? "creatures can't block unless their controller pays " then
    let costStr := (splitFirstUnquotedCI? r " for each").map Prod.fst |>.getD r
    if let some cs := parseCostSpec costStr then
      return some #[.ruleModifying cond? (.combat (.blockTax (.hasType .creature) cs))]
  if let some (bpStr, r) := b1Sl.splitFirstLow? " can't block unless their controller pays " then
    let costStr := (splitFirstUnquotedCI? r " for each").map Prod.fst |>.getD r
    match parseNounPhrase bpStr, parseCostSpec costStr with
    | some np, some cs =>
      return some #[.ruleModifying cond? (.combat (.blockTax np.filter.pred cs))]
    | _, _ => pure ()
  if let some subjStr := b1Sl.dropSuffixLow? " can't attack you or planeswalkers you control unless its controller pays {x}, where x is the number of counters on that creature" then
    if let some np := parseNounPhrase subjStr then
      return some #[.ruleModifying cond? (.combat (.attackTax np.filter.pred .you (CostSpec.ofItem (.mana { symbols := #[.generic 1] })) true true))]
  if let some rest := b1Sl.dropPrefixLow? "no more than " then
    if let some (nPart, tail) := (splitFirstUnquotedCI? rest " creatures can block ").orElse
        (fun _ => splitFirstUnquotedCI? rest " creature can block ") then
      if let some n := parseNatWord? nPart then
        let tLow := lower (cleanClause tail)
        if tLow == "each combat" || tLow.isEmpty then
          return some #[.ruleModifying cond? (.combat (.maxBlockersEachCombat n))]
    if let some (nPart, tail) := (splitFirstUnquotedCI? rest " creatures can attack ").orElse
        (fun _ => splitFirstUnquotedCI? rest " creature can attack ") then
      if let some n := parseNatWord? nPart then
        let tLow := lower (cleanClause tail)
        if tLow == "each combat" || tLow.isEmpty then
          return some #[.ruleModifying cond? (.combat (.maxAttackersEachCombat n))]
        let subjStr := (dropSuffixCI? tail " each combat").getD tail
        let sLow := lower subjStr
        if sLow == "you" then
          return some #[.ruleModifying cond? (.combat (.maxAttackersAtPlayer .you n))]
        if let some pf := parsePlayerFilter? subjStr then
          return some #[.ruleModifying cond? (.combat (.maxAttackersAtPlayer pf n))]
        let subj : StaticSubject :=
          if DiscourseCtx.isSelfPhrase subjStr then .self
          else match parseNounPhrase subjStr with | some np => .matching np.filter | none => .self
        return some #[.ruleModifying cond? (.combat (.maxAttackersPerPermanent subj n))]
  if let some subjStr := b1Sl.dropSuffixLow? " can't attack a player it has already attacked this turn" then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.cantAttackPlayerAlreadyAttackedThisTurn subj))]
  if let some (subjStr, onlyStr) := b1Sl.splitFirstLow? " can block only " then
    if DiscourseCtx.isSelfPhrase subjStr then
      if let some np := parseNounPhrase onlyStr then
        let stripCreature : ObjectPred → ObjectPred
          | .hasType .creature => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .hasType .creature))
          | other => other
        let inner := stripCreature np.filter.pred
        if inner != .anyObject then
          return some #[.ruleModifying cond? (.combat (.cantBlockMatching (.sameAs .this) (.not inner)))]
  if let some subjStr := (b1Sl.dropSuffixLow? " attacks each combat if able, can't be sacrificed, and can't attack its owner").orElse
      (fun _ => b1Sl.dropSuffixLow? " attacks each combat if able, can't be sacrificed, and can't attack this permanent's owner") then
    if DiscourseCtx.isSelfPhrase subjStr then
      return some #[
        .ruleModifying cond? (.combat (.attacksEachCombatIfAble .self)),
        .ruleModifying cond? (.player (.cantSacrifice .any (.sameAs .this))),
        .ruleModifying cond? (.combat (.cantAttackOwner .self))
      ]
  if let some subjStr := (b1Sl.dropSuffixLow? " can't attack its owner").orElse
      (fun _ => b1Sl.dropSuffixLow? " can't attack this permanent's owner") then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.cantAttackOwner subj))]
  if let some subjStr := (b1Sl.dropSuffixLow? " attacks each combat if able and can't attack its owner or planeswalkers its owner controls").orElse
      (fun _ => b1Sl.dropSuffixLow? " attacks each combat if able and can't attack this permanent's owner or planeswalkers this permanent's owner controls") then
    if DiscourseCtx.isSelfPhrase subjStr then
      let ownerPf : PlayerFilter := .ofExpr (.ownerOf .this)
      return some #[
        .ruleModifying cond? (.combat (.attacksEachCombatIfAble .self)),
        .ruleModifying cond? (.combat (.cantAttackPlayer (.sameAs .this) ownerPf (some (.all #[.hasType .planeswalker, .controlledBy ownerPf])) true))
      ]
  if let some subjStr := (b1Sl.dropSuffixLow? " can't attack its owner or planeswalkers its owner controls").orElse
      (fun _ => b1Sl.dropSuffixLow? " can't attack this permanent's owner or planeswalkers this permanent's owner controls") then
    if DiscourseCtx.isSelfPhrase subjStr then
      let ownerPf : PlayerFilter := .ofExpr (.ownerOf .this)
      return some #[
        .ruleModifying cond? (.combat (.cantAttackPlayer (.sameAs .this) ownerPf (some (.all #[.hasType .planeswalker, .controlledBy ownerPf])) true))
      ]
  if let some subjStr := (b1Sl.dropSuffixLow? " attacks each combat if able").orElse
      (fun _ => b1Sl.dropSuffixLow? " attack each combat if able") then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.attacksEachCombatIfAble subj))]
  if let some (subjStr, restAtk) := b1Sl.splitFirstLow? " attacks " then
    if let some (tgtStr, afterAble) := splitFirstUnquotedCI? restAtk " each combat if able" then
      if let some subj := parseStaticRuleSubject? subjStr cardName then
        let tgt? : Option PlayerExpr :=
          (parsePlayerExpr? tgtStr).orElse fun _ =>
            (parsePlayerFilter? tgtStr).map fun pf => .matching pf.relation pf.pred
        let unlessCond? : Option Condition :=
          if afterAble.isEmpty then none
          else match dropPrefixCI? afterAble "unless " with
            | some uStr => parseStaticOrInstrCond? uStr cardName
            | none => none
        let unlessOk := afterAble.isEmpty || unlessCond?.isSome
        if let some tgt := tgt? then
          if unlessOk then
            return some #[.ruleModifying cond? (.combat (.attacksEachCombatIfAble subj (some tgt) unlessCond?))]
  if let some subjStr := (b1Sl.dropSuffixLow? " can attack players who attacked you during their last turn as though it didn't have defender").orElse
      (fun _ => b1Sl.dropSuffixLow? " can attack players who attacked you during their last turn as though they didn't have defender") then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.attackDespiteDefender subj true))]
  if let some subjStr := (b1Sl.dropSuffixLow? " can attack as though it didn't have defender").orElse
      (fun _ => b1Sl.dropSuffixLow? " can attack as though they didn't have defender") then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.attackDespiteDefender subj))]
  if let some scopeStr := (b1Sl.dropSuffixLow? " assigns combat damage equal to its toughness rather than its power").orElse
      (fun _ => b1Sl.dropSuffixLow? " assign combat damage equal to their toughness rather than their power") then
    if let some scope := parseStaticScope? scopeStr cardName then
      return some #[.ruleModifying cond? (.combat (.assignCombatDamageByToughness scope false))]
  if let some scopeStr := (b1Sl.dropSuffixLow? " assigns combat damage equal to its mana value rather than its power").orElse
      (fun _ => b1Sl.dropSuffixLow? " assign combat damage equal to their mana value rather than their power") then
    if let some scope := parseStaticScope? scopeStr cardName then
      return some #[.ruleModifying cond? (.combat (.assignCombatDamageByManaValue scope))]
  return none

/-- Sections 3d (part 2)–3e: blocking restrictions, untap rules, and ability cost modifiers. -/
@[noinline] private def parseBlockUntapAndAbilityCostStatic? (cond? : Option Condition)
    (b1Sl : LowerSlice) (cardName : String) : Option (Array StaticAbility) := Id.run do
  if let some (whoStr, untapRest) := b1Sl.splitFirstLow? " can't untap more than " then
    if let some permPart := (dropSuffixCI? untapRest " during their untap steps").orElse
        (fun _ => dropSuffixCI? untapRest " during their untap step") then
      let ws := splitWordsRaw permPart
      if hws : ws.size ≥ 2 then
        if let some n := parseNatWord? (ws[0]'(by omega)) then
          let who? : Option PlayerFilter :=
            match lower whoStr with
            | "players" | "each player" => some .any
            | "your opponents" | "each opponent" => some .opponent
            | "you" => some .you
            | _ => parsePlayerFilter? whoStr
          if let some who := who? then
            return some #[.ruleModifying cond? (.game (.maxUntapsDuringUntapStep who n))]
  if let some subjStr := b1Sl.dropSuffixLow? " must be blocked if able" then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.mustBeBlockedIfAble subj))]
  if let some subjStr := b1Sl.dropSuffixLow? " can't be blocked" then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.cantBeBlocked subj))]
  if let some subjStr := b1Sl.dropSuffixLow? " can't become untapped and can't have counters put on it" then
    if let (some subj, some scope) := (parseStaticRuleSubject? subjStr cardName, parseStaticScope? subjStr cardName) then
      return some #[
        .ruleModifying cond? (.game (.cantBecomeUntapped subj)),
        .ruleModifying cond? (.game (.cantHaveCountersPutOn scope none))
      ]
  if let some subjStr := b1Sl.dropSuffixLow? " can't be turned face up" then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.game (.cantBeTurnedFaceUp subj))]
  if let some subjStr := b1Sl.dropSuffixLow? " can't become untapped" then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.game (.cantBecomeUntapped subj))]
  if let some subjStr := b1Sl.dropSuffixLow? " can't become suspected" then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.game (.cantBecomeSuspected subj))]
  if let some (ctrHead, scopeStr) := b1Sl.splitFirstLow? " can't be removed from " then
    if (lower ctrHead).endsWith "counters" || (lower ctrHead).endsWith "counter" then
      if let some scope := parseStaticScope? scopeStr cardName then
        let kCore := (dropSuffixCI? ctrHead " counters").orElse (fun _ => dropSuffixCI? ctrHead " counter") |>.getD ""
        let kWords := (splitWords kCore).toList.map lower
        let k? : Option CounterKind :=
          if kWords.isEmpty then none else (CounterKind.ofPrefix kWords).map Prod.fst
        if kWords.isEmpty || k?.isSome then
          return some #[.ruleModifying cond? (.game (.cantRemoveCounters scope k?))]
  if let some (subjStr, kwTail) := b1Sl.splitFirstLow? " lose " then
    if let some (kw1, kw2) := splitFirstUnquotedCI? kwTail " and can't have or gain " then
      if let (some scope, some kws1, some kws2) :=
          (parseStaticScope? subjStr cardName, parseKeywordList? (kw1.replace " or " ", "), parseKeywordList? (kw2.replace " or " ", ")) then
        if !kws1.isEmpty && !kws2.isEmpty then
          return some #[
            .continuous cond? scope (.loseKeywords kws1),
            .ruleModifying cond? (.game (.cantHaveKeywords scope kws2))
          ]
  if let some (subjStr, moreTail) := b1Sl.splitFirstLow? " can't have more than " then
    let cntCore? : Option String :=
      (dropSuffixCI? moreTail " on it").orElse fun _ => dropSuffixCI? moreTail " on them"
    if let some cntCore := cntCore? then
      let numKind? : Option String :=
        (dropSuffixCI? cntCore " counters").orElse fun _ => dropSuffixCI? cntCore " counter"
      if let some numKind := numKind? then
        match (splitWords numKind).toList with
        | nWord :: kRest =>
          if !kRest.isEmpty then
            if let some lim := parseNatWord? nWord then
              let kWords := kRest.map lower
              if let some (k, nameLen) := CounterKind.ofPrefix kWords then
                if nameLen == kWords.length then
                  if let some subj := parseStaticRuleSubject? subjStr cardName then
                    return some #[.ruleModifying cond? (.game (.maxCounters subj k lim))]
        | [] => pure ()
  if let some (subjStr, ctrTail) := b1Sl.splitFirstLow? " can't have " then
    let ctrCore? : Option String :=
      (dropSuffixCI? ctrTail " put on them").orElse fun _ => dropSuffixCI? ctrTail " put on it"
    if let some ctrCore := ctrCore? then
      if (lower ctrCore).endsWith "counters" || (lower ctrCore).endsWith "counter" then
        if let some scope := parseStaticScope? subjStr cardName then
          let kWords := (splitWords ((dropSuffixCI? ctrCore " counters").orElse (fun _ => dropSuffixCI? ctrCore " counter") |>.getD ctrCore)).toList.map lower
          let k? : Option CounterKind :=
            if kWords.isEmpty then none else (CounterKind.ofPrefix kWords).map Prod.fst
          return some #[.ruleModifying cond? (.game (.cantHaveCountersPutOn scope k?))]
  if let some (subjStr, kwStr) := b1Sl.splitFirstLow? " can't have " then
    if let some scope := parseStaticScope? subjStr cardName then
      if let some kws := parseKeywordList? (kwStr.replace " or " ", ") then
        if !kws.isEmpty then
          return some #[.ruleModifying cond? (.game (.cantHaveKeywords scope kws))]
  if let some (subjStr, byStr) := b1Sl.splitFirstLow? " can't be blocked by " then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      if let some np := parseNounPhrase byStr then
        return some #[.ruleModifying cond? (.combat (.cantBeBlockedBy subj np.filter.pred))]
  if let some (subjStr, excStr) := b1Sl.splitFirstLow? " can't be blocked except by " then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      let nWord := (splitWordsRaw excStr).getD 0 ""
      if let some n := parseNatWord? nWord then
        return some #[.ruleModifying cond? (.combat (.minBlockers subj n))]
      if let some np := parseNounPhrase excStr then
        return some #[.ruleModifying cond? (.combat (.cantBeBlockedBy subj (.not np.filter.pred)))]
  if let some (subjStr, uStr) := b1Sl.splitFirstLow? " can't attack or block unless " then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      if let some uCond := parseStaticOrInstrCond? uStr cardName then
        return some #[.ruleModifying cond? (.all #[.combat (.cantAttackUnless subj uCond), .combat (.cantBlock subj (some uCond))])]
  if let some (subjStr, uStr) := b1Sl.splitFirstLow? " can't attack alone unless " then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      if let some uCond := parseStaticOrInstrCond? uStr cardName then
        let fullCond : Option Condition :=
          match cond? with
          | none => some (.not uCond)
          | some c => some (.all #[c, .not uCond])
        return some #[.ruleModifying fullCond (.combat (.cantAttackAlone subj))]
  if let some (subjStr, uStr) := b1Sl.splitFirstLow? " can't attack unless " then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      if let some uCond := parseStaticOrInstrCond? uStr cardName then
        return some #[.ruleModifying cond? (.combat (.cantAttackUnless subj uCond))]
  if let some atkStr := b1Sl.dropSuffixLow? " can't be attacked" then
    if DiscourseCtx.isSelfPhrase atkStr then
      return some #[.ruleModifying cond? (.combat (.cantAttackPlayer (.hasType .creature) .you (some (.sameAs .this)) false))]
  if let some atkStr := b1Sl.dropSuffixLow? " can't attack you or planeswalkers you control" then
    if let some np := parseNounPhrase atkStr then
      return some #[.ruleModifying cond? (.combat (.cantAttackPlayer np.filter.pred .you (some (.all #[.hasType .planeswalker, .controlledBy .you])) true))]
  if let some atkStr := b1Sl.dropSuffixLow? " can't attack you" then
    if let some np := parseNounPhrase atkStr then
      return some #[.ruleModifying cond? (.combat (.cantAttackPlayer np.filter.pred .you none true))]
  if let some blkStr := (b1Sl.dropSuffixLow? " can't block it").orElse
      (fun _ => (b1Sl.dropSuffixLow? " can't block this creature").orElse
        (fun _ => b1Sl.dropSuffixLow? " can't block this permanent")) then
    if let some np := parseNounPhrase blkStr then
      return some #[.ruleModifying cond? (.combat (.cantBeBlockedBy .self np.filter.pred))]
  if let some (blkStr, atkStr) := b1Sl.splitFirstLow? " can't block " then
    if !(lower atkStr).startsWith "unless " then
      let bLow := lower (cleanClause blkStr)
      if bLow == "enchanted creature" || bLow == "enchanted permanent" || bLow == "equipped creature" then
        if let some aNp := parseNounPhrase atkStr then
          return some #[.ruleModifying cond? (.combat (.cantBlockMatching (.sameAs .attachedHost) aNp.filter.pred))]
      match parseNounPhrase blkStr, parseNounPhrase atkStr with
      | some bNp, some aNp =>
        return some #[.ruleModifying cond? (.combat (.cantBlockMatching bNp.filter.pred aNp.filter.pred))]
      | _, _ => pure ()
  if let some (subjStr, uStr) := b1Sl.splitFirstLow? " can't block unless " then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      if let some uCond := parseStaticOrInstrCond? uStr cardName then
        return some #[.ruleModifying cond? (.combat (.cantBlock subj (some uCond)))]
  if let some subjStr := b1Sl.dropSuffixLow? " can't attack or block alone" then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.all #[.combat (.cantAttackAlone subj), .combat (.cantBlockAlone subj)])]
  if let some subjStr := b1Sl.dropSuffixLow? " can only attack alone" then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.canOnlyAttackAlone subj))]
  if let some subjStr := b1Sl.dropSuffixLow? " can't attack alone" then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.cantAttackAlone subj))]
  if let some subjStr := b1Sl.dropSuffixLow? " can't block alone" then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.cantBlockAlone subj))]
  if let some subjStr := b1Sl.dropSuffixLow? " can't attack or block" then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.all #[.combat (.cantAttack subj), .combat (.cantBlock subj none)])]
  if let some subjStr := b1Sl.dropSuffixLow? " can't block" then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      return some #[.ruleModifying cond? (.combat (.cantBlock subj none))]
  if let some (subjStr, tail) := (b1Sl.splitFirstLow? " doesn't untap during ").orElse
      (fun _ => b1Sl.splitFirstLow? " don't untap during ") then
    if let some subj := parseStaticRuleSubject? subjStr cardName then
      let tailLow := lower tail
      let hasNoBeam := tailLow.contains " and can't be beamed up"
      let hasNoAct := tailLow.contains " and its activated abilities can't be activated" ||
        tailLow.contains " and their activated abilities can't be activated"
      let tailClean := (splitFirstUnquotedCI? tail " and can't be beamed up").map Prod.fst |>.getD tail
      let tailClean := (splitFirstUnquotedCI? tailClean " and its activated abilities can't be activated").map Prod.fst |>.getD tailClean
      let tailClean := (splitFirstUnquotedCI? tailClean " and their activated abilities can't be activated").map Prod.fst |>.getD tailClean
      let uCond? : Option Condition :=
        match splitFirstUnquotedCI? tailClean " unless " with
        | some (_, cStr) => parseStaticOrInstrCond? cStr cardName
        | none => none
      let untapRule : RuleModification := .game (.doesntUntapDuringUntapStep subj uCond?)
      let mut rules : Array RuleModification := #[untapRule]
      if hasNoBeam then rules := rules.push (.game (.cantBeBeamedUp subj))
      if hasNoAct then rules := rules.push (.game (.cantActivateAbilitiesOf subj))
      if hasNoAct && !hasNoBeam then
        return some #[.ruleModifying cond? untapRule, .ruleModifying cond? (.game (.cantActivateAbilitiesOf subj))]
      if h1 : rules.size == 1 then
        return some #[.ruleModifying cond? untapRule]
      else
        return some #[.ruleModifying cond? (.all rules)]

  -- 3e. Ability cost modifiers (`Equip abilities ...`, `Power-up abilities ...`)
  if let some restEq := (b1Sl.dropPrefixLow? "this equipment's equip abilities cost ").orElse
      (fun _ => (b1Sl.dropPrefixLow? "this permanent's equip abilities cost ").orElse
        (fun _ => (b1Sl.dropPrefixLow? "equip abilities of this permanent cost ").orElse
          (fun _ => (b1Sl.dropPrefixLow? "equip abilities of this creature cost ").orElse
            (fun _ => b1Sl.dropPrefixLow? "equip abilities of this equipment cost ")))) then
    if let some amtStr := dropSuffixCI? restEq " less to activate" then
      if let some mc := parseManaCost? amtStr then
        return some #[.costModifier cond? (.abilities .you (some (.equip none)) StaticAbility.scopeSelf none none) (.reduceGeneric (.const (Int.ofNat mc.genericCount)))]
  if let some r := b1Sl.dropPrefixLow? "equip abilities you activate cost " then
    if let some amtStr := dropSuffixCI? r " less to activate" then
      if let some mc := parseManaCost? amtStr then
        return some #[.costModifier cond? (.abilities .you (some (.equip none)) { zones := .battlefield, pred := .anyObject } none none) (.reduceGeneric (.const (Int.ofNat mc.genericCount)))]
  if let some r := b1Sl.dropPrefixLow? "equip abilities you activate of other equipment cost " then
    if let some amtStr := dropSuffixCI? r " less to activate" then
      if let some mc := parseManaCost? amtStr then
        return some #[.costModifier cond? (.abilities .you (some (.equip none)) { zones := .battlefield, pred := .all #[.otherThan .this, .hasSubtype (.literal .equipment)] } none none) (.reduceGeneric (.const (Int.ofNat mc.genericCount)))]
  if let some r := b1Sl.dropPrefixLow? "equip abilities you activate that target " then
    if let some (subjStr, rest) := splitFirstUnquotedCI? r " cost " then
      if let some amtStr := dropSuffixCI? rest " less to activate" then
        if let some mc := parseManaCost? amtStr then
          let subjNorm := replaceCardNameOutsideQuotes subjStr cardName "this creature"
          if DiscourseCtx.isSelfPhrase subjNorm then
            return some #[StaticAbility.equipAbilitiesTargetingThisCostLess mc.genericCount]
          else if lower subjNorm == "enchanted creature" || lower subjNorm == "enchanted permanent" then
            return some #[.costModifier cond? (.abilities .you (some (.equip none)) { zones := .battlefield, pred := .anyObject } (some (.sameAs .attachedHost)) none) (.reduceGeneric (.const (Int.ofNat mc.genericCount)))]
  if let some r := b1Sl.dropPrefixLow? "power-up abilities of " then
    if let some (scopeStr, rest) := splitFirstUnquotedCI? r " cost " then
      if let some amtStr := dropSuffixCI? rest " less to activate" then
        if let some mc := parseManaCost? amtStr then
          if let some scope := parseStaticScope? scopeStr cardName then
            return some #[.costModifier cond? (.abilities .you (some .powerUp) scope none none) (.reduceGeneric (.const (Int.ofNat mc.genericCount)))]
  if let some r := b1Sl.dropPrefixLow? "exhaust abilities of " then
    if let some (scopeStr, rest) := splitFirstUnquotedCI? r " cost " then
      if let some amtStr := dropSuffixCI? rest " less to activate" then
        if let some mc := parseManaCost? amtStr then
          if let some scope := parseStaticScope? scopeStr cardName then
            return some #[.costModifier cond? (.abilities .you (some .exhaust) scope none none) (.reduceGeneric (.const (Int.ofNat mc.genericCount)))]
  if let some r := b1Sl.dropPrefixLow? "activated abilities of " then
    if let some (scopeStr, rest) := splitFirstUnquotedCI? r " cost " then
      if let some (amtPart, minPart) := splitFirstUnquotedCI? rest " less to activate. this effect can't reduce the mana in that cost to less than " then
        if let some minWord := dropSuffixCI? minPart " mana" then
          if let (some minN, some scope) := (parseNatWord? minWord, parseStaticScope? scopeStr cardName) then
            if let some mc := parseManaCost? amtPart then
              return some #[.costModifier cond? (.abilities .you none scope none none) (.reduceGenericMin (.const (Int.ofNat mc.genericCount)) minN)]
            if let some xValStr := dropPrefixCI? amtPart "{x}, where x is " then
              if let some v := parseValueExpr (replaceCardNameOutsideQuotes xValStr cardName "this creature") then
                return some #[.costModifier cond? (.abilities .you none scope none none) (.reduceGenericMin v minN)]
      if let some (valPre, minPart) := splitFirstUnquotedCI? rest ". this effect can't reduce the mana in that cost to less than " then
        if let some minWord := dropSuffixCI? minPart " mana" then
          if let some xValStr := dropPrefixCI? valPre "{x} less to activate, where x is " then
            if let (some minN, some scope, some v) :=
                (parseNatWord? minWord, parseStaticScope? scopeStr cardName,
                 parseValueExpr (replaceCardNameOutsideQuotes xValStr cardName "this creature")) then
              return some #[.costModifier cond? (.abilities .you none scope none none) (.reduceGenericMin v minN)]
      if let some amtStr := dropSuffixCI? rest " less to activate" then
        if let some mc := parseManaCost? amtStr then
          if let some scope := parseStaticScope? scopeStr cardName then
            return some #[.costModifier cond? (.abilities .you none scope none none) (.reduceGeneric (.const (Int.ofNat mc.genericCount)))]
      if let some amtStr := dropSuffixCI? rest " more to activate" then
        if let some mc := parseManaCost? amtStr then
          if let some scope := parseStaticScope? scopeStr cardName then
            return some #[.costModifier cond? (.abilities .any none scope none none) (.increaseGeneric (.const (Int.ofNat mc.genericCount)))]
  let parseSimpleAbilityCostMod? (abSl : LowerSlice) : Option (Array StaticAbility) := Id.run do
    for (abPfx, actPf, pfxExMana) in #[
                            ("abilities your opponents activate that aren't mana abilities cost ", PlayerFilter.opponent, true),
                            ("abilities you activate that aren't mana abilities cost ", PlayerFilter.you, true),
                            ("abilities players activate that aren't mana abilities cost ", PlayerFilter.any, true),
                            ("abilities your opponents activate cost ", PlayerFilter.opponent, false),
                            ("abilities you activate cost ", PlayerFilter.you, false),
                            ("abilities players activate cost ", PlayerFilter.any, false)] do
      if let some rest0 := abSl.dropPrefixLow? abPfx then
        let (restBeforeMin, minMana?) : String × Option Nat :=
          match splitFirstUnquotedCI? rest0 ". this effect can't reduce the mana in that cost to less than " with
          | some (pre, minPart) =>
            match (dropSuffixCI? (stripTrailingPeriod minPart) " mana").bind parseNatWord? with
            | some minN => (pre, some minN)
            | none => (rest0, none)
          | none => (rest0, none)
        let (rest, sfxExMana) : String × Bool :=
          match dropSuffixCI? restBeforeMin " unless they're mana abilities" with
          | some pre => (pre, true)
          | none => (restBeforeMin, false)
        let exMana := pfxExMana || sfxExMana
        if let some amtStr := dropSuffixCI? rest " more to activate" then
          if let some mc := parseManaCost? amtStr then
            return some #[.costModifier cond?
              (.abilities actPf none { zones := .allZones, pred := .anyObject } none none false exMana)
              (.increaseGeneric (.const (Int.ofNat mc.genericCount)))]
        if let some amtStr := dropSuffixCI? rest " less to activate" then
          if let some mc := parseManaCost? amtStr then
            let cmod : CostModification :=
              match minMana? with
              | some minN => .reduceGenericMin (.const (Int.ofNat mc.genericCount)) minN
              | none => .reduceGeneric (.const (Int.ofNat mc.genericCount))
            return some #[.costModifier cond?
              (.abilities actPf none { zones := .allZones, pred := .anyObject } none none false exMana)
              cmod]
    return none
  -- `Tithe Taker`: compound `"spells your opponents cast cost {N} more to cast and abilities your opponents activate cost {M} more to activate[ unless they're mana abilities]"`
  if let some (spPart, abPart) := b1Sl.splitFirstLow? " and abilities " false then
    if let some spSas := parseCdaAndCastRuleStatic? cond? (LowerSlice.of spPart) cardName then
      if let some abSas := parseSimpleAbilityCostMod? (LowerSlice.of ("abilities " ++ abPart)) then
        return some (spSas ++ abSas)
  -- Standalone `"abilities <who> activate cost {N} more/less to activate[ unless they're mana abilities]"`
  if let some abSas := parseSimpleAbilityCostMod? b1Sl then
    return some abSas
  return none

/-- Sections 3b–3e: CDAs, cast/hand/trigger rules, combat & untap rules, and ability cost modifiers. -/
@[noinline] private def parseCdaAndRuleStatic? (cond? : Option Condition) (b1Sl : LowerSlice)
    (cardName : String) : Option (Array StaticAbility) :=
  (parseCdaAndCastRuleStatic? cond? b1Sl cardName).orElse fun _ =>
  (parseCombatLimitStatic? cond? b1Sl cardName).orElse fun _ =>
  parseBlockUntapAndAbilityCostStatic? cond? b1Sl cardName

@[noinline] private def parseExtendedDamageExertCopyRepl? (qp : QuotedAbilityParsers)
    (cond? : Option Condition) (normSl b1Sl : LowerSlice) (cardName : String) :
    Option (Array StaticAbility) := Id.run do
  let low := normSl.low
  let bLow := b1Sl.low
  if bLow.contains "would deal noncombat damage to an opponent or a permanent an opponent controls" then
    if bLow.contains "plus x" && bLow.contains "power" then
      return some #[StaticAbility.noncombatDamagePlusSourcePower]
    else if bLow.contains "plus 1" then
      return some #[StaticAbility.noncombatDamagePlusOne]
  if bLow.contains "all other damage already dealt to it is healed" ||
      bLow.contains "all other damage already dealt to them is healed" then
    if let some afterTo := (b1Sl.splitFirstLow? "would be dealt to ").map Prod.snd then
      if let some (subjRaw, _) := splitFirstUnquotedCI? afterTo ", instead" then
        if let some subj := parseStaticRuleSubject? subjRaw cardName then
          return some #[.replacement cond? (.healOtherDamageWhenDealt subj)]
    return some #[.replacement cond? (.healOtherDamageWhenDealt .self)]
  if b1Sl.startsWithLow "as " then
    if let some (_, chTail) := splitFirstCI? b1Sl.orig " enters, choose " then
      if let some (c1Raw, c2Raw) := splitFirstCI? (stripTrailingPeriod chTail) " or " then
        let tarkirClans : List (String × String) :=
          [("abzan", "Abzan"), ("jeskai", "Jeskai"), ("mardu", "Mardu"), ("sultai", "Sultai"), ("temur", "Temur"),
           ("khans", "Khans"), ("dragons", "Dragons"), ("believe", "Believe"), ("doubt", "Doubt"),
           ("ncr", "NCR"), ("legion", "Legion"), ("brotherhood", "Brotherhood"), ("enclave", "Enclave")]
        match tarkirClans.lookup (lower c1Raw.trimAscii.copy), tarkirClans.lookup (lower c2Raw.trimAscii.copy) with
        | some a1, some a2 =>
          return some #[StaticAbility.asEntersChooseNamedAnchors #[a1, a2]]
        | _, _ => pure ()
  if b1Sl.startsWithLow "if " && bLow.contains " hasn't been exerted this turn, you may exert it as it attacks" then
    if let some rest := b1Sl.dropPrefixLow? "if " then
      if let some (subjStr, _) := splitFirstUnquotedCI? rest " hasn't been exerted this turn" then
        if let some subj := parseStaticRuleSubject? subjStr cardName then
          return some #[.ruleModifying cond? (.combat (.mayExertAsItAttacks subj true))]
  if let some rest := b1Sl.dropPrefixLow? "you may exert " then
    if let some subjStr := dropSuffixCI? rest " as it attacks" then
      if let some subj := parseStaticRuleSubject? subjStr cardName then
        return some #[.ruleModifying cond? (.combat (.mayExertAsItAttacks subj false))]
  if (normSl.startsWithLow "as " && low.contains " enters, you may have it become a copy of ") ||
      (normSl.startsWithLow "you may have this " &&
        (low.contains " enter as a copy of " || low.contains " enter tapped as a copy of ")) ||
      (normSl.startsWithLow "as this " && low.contains " you may have it enter tapped as a copy of ") then
    let entersTapped : Bool := low.contains " enter tapped as a copy of "
    let afterCopy0? :=
      (normSl.splitFirstLow? " enter tapped as a copy of ").map Prod.snd
      |>.orElse fun _ => (normSl.splitFirstLow? " become a copy of ").map Prod.snd
      |>.orElse fun _ => (normSl.splitFirstLow? " enter as a copy of ").map Prod.snd
    if let some afterCopy0 := afterCopy0? then
      let copyCtrs := (lower afterCopy0).contains "same number and kinds of counters"
      let exileCopied := (lower afterCopy0).contains "when you do, exile that card"
      let copySents := splitTopLevelSentences afterCopy0
      let afterCopy := copySents.getD 0 afterCopy0 |>.trimAscii.copy
      let (refAndDur, excStr?, modsOnlyIfEmbalmed) :=
        match splitFirstUnquotedCI? afterCopy ", except if this creature was embalmed, " with
        | some (a, b) => (a, some b, true)
        | none =>
          match splitFirstUnquotedCI? afterCopy ", except if it was embalmed, " with
          | some (a, b) => (a, some b, true)
          | none =>
            match splitFirstUnquotedCI? afterCopy ", except " with
            | some (a, b) => (a, some b, false)
            | none => (afterCopy, none, false)
      let (filterStr, dur?) :=
        if let some b := dropSuffixCI? refAndDur " until end of turn" then (b, some DurationExpr.untilEndOfTurn)
        else (refAndDur, none)
      let fClean := ((dropPrefixCI? filterStr "any ").orElse fun _ =>
        (dropPrefixCI? filterStr "a ").orElse fun _ => dropPrefixCI? filterStr "an ") |>.getD filterStr
      if let some np := parseNounPhrase fClean then
        let mut enterCtrsIf : Array (ObjectPred × CounterKind × ValueExpr) := #[]
        let parseEnterCtrClause? (rawCl : String) : Option (ObjectPred × CounterKind × ValueExpr) :=
          let cl := cleanClause rawCl
          match splitFirstUnquotedCI? cl " on it if it's " with
          | some (ctrPart0, predPart) =>
            let ctrPart1 := (dropPrefixCI? ctrPart0 "it enters with ").getD ctrPart0
            let ctrPart := (dropPrefixCI? ctrPart1 "an additional ").map ("a " ++ ·)
              |>.orElse (fun _ => (dropPrefixCI? ctrPart1 "additional ").map ("a " ++ ·))
              |>.getD (ctrPart1.replace " additional " " ")
            match parseCounterSpec? ctrPart, parseNounPhrase predPart with
            | some (k, v), some pNp => some (pNp.filter.pred, k, v)
            | _, _ => none
          | none =>
            match dropPrefixCI? cl "it enters with " with
            | some ctrTail =>
              let ctrPart1 := (dropSuffixCI? ctrTail " on it").getD ctrTail
              let ctrPart := (dropPrefixCI? ctrPart1 "an additional ").map ("a " ++ ·)
                |>.orElse (fun _ => (dropPrefixCI? ctrPart1 "additional ").map ("a " ++ ·))
                |>.getD (ctrPart1.replace " additional " " ")
              (parseCounterSpec? ctrPart).map fun (k, v) => (.anyObject, k, v)
            | none => none
        let mut keptExcParts : Array String := #[]
        if let some ex := excStr? then
          -- Split inline `"it enters with ... on it if it's ..."` clauses from regular copy mods
          let exClauses := ex.splitOn ", " |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
          let mut anyEnterCtr := false
          for ec0 in exClauses do
            let ec := (dropPrefixCI? ec0 "and ").getD ec0
            if let some tri := parseEnterCtrClause? ec then
              enterCtrsIf := enterCtrsIf.push tri
              anyEnterCtr := true
            else
              keptExcParts := keptExcParts.push ec0
          if !anyEnterCtr then
            keptExcParts := #[ex]
        -- Also parse trailing `"If it's <pred>, it enters with <ctr> on it"` sentences (canonical round-trip)
        for sIdx in [1 : copySents.size] do
          if hs : sIdx < copySents.size then
            let sClean := cleanClause copySents[sIdx]
            if let some ifRest := dropPrefixCI? sClean "if it's " then
              if let some (predPart, entPart) := splitFirstUnquotedCI? ifRest ", it enters with " then
                let ctrPart0 := (dropSuffixCI? entPart " on it").getD entPart
                let ctrPart := (dropPrefixCI? ctrPart0 "an additional ").map ("a " ++ ·)
                  |>.getD (ctrPart0.replace " additional " " ")
                match parseCounterSpec? ctrPart, parseNounPhrase predPart with
                | some (k, v), some pNp => enterCtrsIf := enterCtrsIf.push (pNp.filter.pred, k, v)
                | _, _ => pure ()
            else if let some tri := parseEnterCtrClause? sClean then
              enterCtrsIf := enterCtrsIf.push tri
        let remExc := String.intercalate ", " keptExcParts.toList |>.trimAscii.copy
        let remExcClean := (dropPrefixCI? remExc "and ").getD remExc
        let copyMods? :=
          if remExcClean.isEmpty then some #[]
          else parseCopyModifications? qp remExcClean cardName
        if let some copyMods := copyMods? then
          return some #[.replacement none (.asEntersMayCopy np.filter (dur?.getD .indefinite) copyMods copyCtrs enterCtrsIf exileCopied entersTapped modsOnlyIfEmbalmed)]
  -- `The Mimeoplasm`: `"As <self> enters, you may exile two creature cards from graveyards. If you do, it enters as a copy of one of those cards with a number of additional +1/+1 counters on it equal to the power of the other card."`
  if normSl.low.contains "enters, you may exile two " &&
      normSl.low.contains "enters as a copy of one of those cards with a number of additional +1/+1 counters on it equal to the power of the other card" then
    if let some (_, afterExTwo) := normSl.splitFirstLow? "you may exile two " then
      if let some (fltStr, _) := splitFirstCI? afterExTwo ". " then
        let fLow := lower (cleanClause fltStr)
        let cardFlt? : Option ObjectFilter :=
          if fLow == "creature cards from graveyards" || fLow == "creature cards in graveyards" ||
              fLow == "creature cards in all graveyards" then
            some { zones := .anyGraveyard, pred := .all #[.hasType .creature, .isKind .card] }
          else (parseNounPhrase fltStr).map (·.filter)
        if let some cardFlt := cardFlt? then
          return some #[.replacement none (.asEntersExileTwoCopyAndCounters cardFlt)]
  return none

@[noinline] private def parseExtendedDieAndTokenRepl? (qp : QuotedAbilityParsers)
    (cond? : Option Condition) (normSl b1Sl : LowerSlice) (cardName : String) :
    Option (Array StaticAbility) := Id.run do
  if let some ifRest := normSl.dropPrefixLow? "if " then
    let dieExileSplit? :=
      (splitFirstUnquotedCI? ifRest " would die, exile it instead").orElse fun _ =>
      (splitFirstUnquotedCI? ifRest " would die, instead exile that card").orElse fun _ =>
      splitFirstUnquotedCI? ifRest " would die, instead exile it"
    if let some (scopeStr, afterDie) := dieExileSplit? then
      let scopeFilter? : Option ObjectFilter :=
        if isSelfObjectPhrase scopeStr then
          some { zones := .battlefield, pred := .sameAs .this }
        else (parseNounPhrase scopeStr).map (·.filter)
      if let some scFlt := scopeFilter? then
        let bonusTok? : Option TokenSpec :=
          match splitFirstUnquotedCI? afterDie "create " with
          | some (_, tokRest) =>
            let ws := splitWordsRaw tokRest
            if ws.size >= 2 then
              let desc := String.intercalate " " (ws.extract 1 ws.size).toList
              (parseTokenDesc? qp { cardName } desc parseObjWithCtx).map Prod.fst
            else none
          | none => none
        let bonusReflexive := bonusTok?.isNone || (lower afterDie).contains "when you do"
        return some #[.replacement none (.exileInsteadOfDying scFlt bonusTok? 0 bonusReflexive)]
  if let some ifRest := normSl.dropPrefixLow? "if one or more " then
    if let some afterPlus := dropPrefixCI? ifRest "tokens would be created under your control, those tokens plus that many " then
      if let some tokStr := dropSuffixCI? afterPlus " are created instead" then
        if let some (tok, _, _) := parseTokenDesc? qp { cardName } tokStr parseObjWithCtx then
          return some #[.replacement cond? (.extraTokenWith .you .anyObject tok 1 (perEvent := false))]
    if let some (fromStr, afterPlus) := splitFirstUnquotedCI? ifRest " tokens would be created under your control, those tokens plus an additional " then
      if let some tokStr := dropSuffixCI? afterPlus " are created instead" then
        if let some fromP := parseTokenReplFromPred? fromStr then
          if let some (tok, _, _) := parseTokenDesc? qp { cardName } tokStr parseObjWithCtx then
            return some #[.replacement cond? (.extraTokenWith .you fromP tok 1 (perEvent := true))]
    if let some afterCtrl := dropPrefixCI? ifRest "tokens would be created under your control, that many " then
      if let some replStr := dropSuffixCI? afterCtrl " are created instead" then
        if let some (tok, _, _) := parseTokenDesc? qp { cardName } replStr parseObjWithCtx then
          return some #[.replacement none (.replaceTokens .you .anyObject tok)]
    if let some (fromStr, afterCtrl) := splitFirstUnquotedCI? ifRest " tokens would be created under your control, that many " then
      if let some replStr := dropSuffixCI? afterCtrl " are created instead" then
        if let some fromP := parseTokenReplFromPred? fromStr then
          if let some (tok, _, _) := parseTokenDesc? qp { cardName } replStr parseObjWithCtx then
            return some #[.replacement none (.replaceTokens .you fromP tok)]
  if let some ftRest := (normSl.dropPrefixLow? "the first time you would create one or more ").orElse
      (fun _ => (b1Sl.dropPrefixLow? "the first time you would create one or more ")) then
    if let some afterTok := ftRest.splitOn "tokens each turn, you may instead create that many " |> fun
        | [pre, post] => some (pre.trimAscii.copy, post.trimAscii.copy)
        | _ => none then
      let (fromStr, replStr) := afterTok
      let fromPred? : Option ObjectPred :=
        if fromStr.isEmpty then some .anyObject
        else parseTokenReplFromPred? fromStr
      let replTok? : Option TokenSpec :=
        if lower replStr == "tokens that are copies of equipped creature" then
          some (.copyOf .attachedHost #[])
        else (parseTokenDesc? qp { cardName } replStr parseObjWithCtx).map Prod.fst
      if let (some fromP, some tok) := (fromPred?, replTok?) then
        return some #[.replacement cond? (.replaceTokens .you fromP tok true true)]
  if let some ifRest := normSl.dropPrefixLow? "if you would create one or more " then
    if let some afterTok := dropPrefixCI? ifRest "tokens, you may create that many " then
      if let some replStr := dropSuffixCI? afterTok " instead" then
        if let some (tok, _, _) := parseTokenDesc? qp { cardName } replStr parseObjWithCtx then
          return some #[.replacement cond? (.replaceTokens .you .anyObject tok true)]
    if let some (fromStr, afterTok) := splitFirstUnquotedCI? ifRest " tokens, you may create that many " then
      if let some replStr := dropSuffixCI? afterTok " instead" then
        if let some fromP := parseTokenReplFromPred? fromStr then
          if let some (tok, _, _) := parseTokenDesc? qp { cardName } replStr parseObjWithCtx then
            return some #[.replacement cond? (.replaceTokens .you fromP tok true)]
  if let some ifRest := normSl.dropPrefixLow? "if you would create " then
    if let some afterPlus := dropPrefixCI? ifRest "one or more tokens, instead create those tokens plus an additional " then
      if let some (tok, _, _) := parseTokenDesc? qp { cardName } afterPlus parseObjWithCtx then
        return some #[.replacement cond? (.extraTokenWith .you .anyObject tok 1 (perEvent := true))]
    if let some oneOrMoreRest := dropPrefixCI? ifRest "one or more " then
      if let some (fromStr, afterPlus) := splitFirstUnquotedCI? oneOrMoreRest " tokens, instead create those tokens plus an additional " then
        if let some fromP := parseTokenReplFromPred? fromStr then
          if let some (tok, _, _) := parseTokenDesc? qp { cardName } afterPlus parseObjWithCtx then
            return some #[.replacement cond? (.extraTokenWith .you fromP tok 1 (perEvent := true))]
    -- `Academy Manufactor`: `"If you would create a Clue, Food, or Treasure token, instead create one of each."`
    if let some listStr0 := dropSuffixCI? ifRest " token, instead create one of each" then
      let listStr := ((dropPrefixCI? listStr0 "an ").orElse fun _ => dropPrefixCI? listStr0 "a ") |>.getD listStr0
      let rawItems := (listStr.splitOn ",").map (fun p =>
        let p1 := p.trimAscii.copy
        ((dropPrefixCI? p1 "or ").getD p1).trimAscii.copy) |>.filter (!·.isEmpty)
      let mut toks : Array TokenSpec := #[]
      let mut preds : Array ObjectPred := #[]
      let mut allPredef : Bool := decide (rawItems.length ≥ 2)
      for item in rawItems do
        match parsePredefinedTokenWord? item with
        | some pt =>
          toks := toks.push (.predefined pt #[])
          preds := preds.push (predefinedTokenObjectPred pt)
        | none => allPredef := false
      if allPredef && !toks.isEmpty then
        return some #[.replacement cond? (.replaceTokensWithSet .you (.any preds) toks)]
    -- `Fisher's Talent` Levels 2–3: `"If you would create a <Sub> token, create <tok> instead."`
    if let some (fromStr0, afterCreate) := splitFirstUnquotedCI? ifRest ", create " then
      if let some replStr0 := dropSuffixCI? afterCreate " instead" then
        let fClean0 := ((dropPrefixCI? fromStr0 "an ").orElse fun _ => dropPrefixCI? fromStr0 "a ") |>.getD fromStr0
        if let some fHead := dropSuffixCI? fClean0 " token" then
          let fromPred? := parseTokenReplFromPred? fHead (tryBareSubtype := true)
          let replStr := ((dropPrefixCI? replStr0 "an ").orElse fun _ => dropPrefixCI? replStr0 "a ") |>.getD replStr0
          if let (some fromP, some (tok, _, _)) := (fromPred?, parseTokenDesc? qp { cardName } replStr parseObjWithCtx) then
            return some #[.replacement cond? (.replaceTokens .you fromP tok)]
    if let some (fromStr, afterCreate) := splitFirstUnquotedCI? ifRest ", create " then
      if let some tokPart := dropSuffixCI? afterCreate " in addition" then
        if let some fPred := parseTokenReplFromPred? fromStr then
          let tws := splitWordsRaw tokPart
          if htws : tws.size >= 2 then
            let cnt := (parseNatWord? tws[0]).getD 1
            let desc := String.intercalate " " (tws.extract 1 tws.size).toList
            if let some (tok, _, _) := parseTokenDesc? qp { cardName } desc parseObjWithCtx then
              return some #[.replacement cond? (.extraTokenWith .you fPred tok cnt)]
  return none

/-- Section 3f: Extended replacements (damage mods, exert, as-enters copy, die-exile, token replacements). -/
@[noinline] private def parseExtendedReplacementStatic? (qp : QuotedAbilityParsers)
    (cond? : Option Condition) (normSl b1Sl : LowerSlice) (cardName : String) :
    Option (Array StaticAbility) :=
  (parseExtendedDamageExertCopyRepl? qp cond? normSl b1Sl cardName).orElse fun _ =>
  parseExtendedDieAndTokenRepl? qp cond? normSl b1Sl cardName

/-- Sections 3g–4: paired hexproof, graveyard-ability copy, general `<scope> <ContinuousMod>`,
and novel fallback rules. -/
private def parseContinuousTailStatic? (qp : QuotedAbilityParsers) (cond? : Option Condition)
    (normSl b1Sl : LowerSlice) (body1 cardName : String) : Option (Array StaticAbility) := Id.run do
  -- 3g. `"You and <scope> have hexproof"` (`Captain America`) and `"You, <scope1>, and <scope2> have hexproof"` (`Shalai`)
  if let some r := b1Sl.dropPrefixLow? "you, " then
    if let some scopesStr := dropSuffixCI? r " have hexproof" then
      if let some (s1Str, s2Str) := splitFirstCI? scopesStr ", and " then
        match parseStaticScope? s1Str cardName, parseStaticScope? s2Str cardName with
        | some sc1, some sc2 =>
          return some #[
            .ruleModifying cond? (.player (.hexproof .you none)),
            .continuous cond? sc1 (.grantKeywords #[Keyword.hexproof]),
            .continuous cond? sc2 (.grantKeywords #[Keyword.hexproof])
          ]
        | _, _ => pure ()
  if let some r := b1Sl.dropPrefixLow? "you and " then
    if let some scopeStr := dropSuffixCI? r " have hexproof" then
      if let some scope := parseStaticScope? scopeStr cardName then
        return some #[
          .ruleModifying cond? (.player (.hexproof .you none)),
          .continuous cond? scope (.grantKeywords #[Keyword.hexproof])
        ]

  -- 3h. `"<This>/<Scope> has/have all activated [and triggered ]abilities of all <filter>."` (`Thranduil`, `Koh`, `Steward of the Harvest`, `Nicol Bolas, Dragon-God`)
  if let some (subjStr, srcStr) := (normSl.splitFirstLow? " has all loyalty abilities of ").orElse
      (fun _ => normSl.splitFirstLow? " have all loyalty abilities of ") then
    if let some scope := parseStaticScope? subjStr cardName then
      let srcClean := (dropPrefixCI? srcStr "all ").getD srcStr
      if let some np := parseNounPhrase srcClean then
        return some #[.continuous cond? scope (.copyActivatedFrom np.filter false true)]
  if let some (subjStr, srcStr) := (normSl.splitFirstLow? " has all activated and triggered abilities of ").orElse
      (fun _ => normSl.splitFirstLow? " have all activated and triggered abilities of ") then
    if let some scope := parseStaticScope? subjStr cardName then
      let srcClean := (dropPrefixCI? srcStr "all ").getD srcStr
      if lower srcClean == "the last chosen card" then
        return some #[.continuous none scope (.copyActivatedFrom { zones := .exile, pred := .isKind .lastChosenBySource } true)]
      if let some np := parseNounPhrase srcClean then
        return some #[.continuous none scope (.copyActivatedFrom np.filter true)]
  if let some (subjStr, srcStr0) := (normSl.splitFirstLow? " has each activated ability of ").orElse
      (fun _ => normSl.splitFirstLow? " have each activated ability of ") then
    if let some scope := parseStaticScope? subjStr cardName then
      let (srcStr, onceEachTurn) : String × Bool :=
        match splitFirstCI? srcStr0 ". you may activate each of those abilities only once each turn" with
        | some (pre, _) => (pre, true)
        | none => (srcStr0, false)
      if let some srcObj := parseObjectExpr? srcStr then
        return some #[.continuous cond? scope (.copyActivatedFromExpr srcObj onceEachTurn)]
  -- `Phyrexian Vindicator`: `"If [combat] damage would be dealt to <self>, prevent that damage. When damage is prevented this way, <eff>."`
  if let some (headPrev, reflRest) := normSl.splitFirstLow? ". when damage is prevented this way, " false then
    let hSl := LowerSlice.of headPrev
    let (combatOnly, subjTail?) :=
      if let some r := hSl.dropPrefixLow? "if combat damage would be dealt to " then (true, some r)
      else if let some r := hSl.dropPrefixLow? "if damage would be dealt to " then (false, some r)
      else (false, none)
    if let some subjTail := subjTail? then
      if let some subjStr := dropSuffixCI? subjTail ", prevent that damage" then
        if isSelfObjectPhrase subjStr then
          if let some reflEff := qp.parseEffect reflRest cardName then
            return some #[.replacement cond? (.preventDamageToPermanentReflexive .self combatOnly none reflEff)]
  -- `Viral Spawning`: `"As long as <cond> and this card is in your graveyard, it has flashback <cost>."` / `"As long as <cond>, this card in your graveyard has flashback <cost>."`
  if let some (condPart, fbCostRaw) := normSl.splitFirstLow? " and this card is in your graveyard, it has flashback " false then
    if let some cStr := dropPrefixCI? condPart "as long as " then
      if let (some c, some cost) := (parseStaticCondition? cStr, parseCostSpec (cleanClause fbCostRaw)) then
        return some #[.ruleModifying (some c) (.play (.grantFlashback .you (.sameAs .this) (some cost)))]
  if let some fbCostRaw := b1Sl.dropPrefixLow? "this card in your graveyard has flashback " then
    if let some cost := parseCostSpec (cleanClause fbCostRaw) then
      return some #[.ruleModifying cond? (.play (.grantFlashback .you (.sameAs .this) (some cost)))]
  if let some (subjStr, srcStr00) := (normSl.splitFirstLow? " has all activated abilities of ").orElse
      (fun _ => normSl.splitFirstLow? " have all activated abilities of ") then
    let subjClean :=
      ((dropPrefixCI? subjStr "as long as this artifact is on the battlefield, ").orElse fun _ =>
       (dropPrefixCI? subjStr "as long as this permanent is on the battlefield, ").orElse fun _ =>
       dropPrefixCI? subjStr "as long as this creature is on the battlefield, ").getD subjStr
    if let some scope := parseStaticScope? subjClean cardName then
      let (srcStr0, spendAnyForThose) : String × Bool :=
        match splitFirstCI? srcStr00 ". you may spend mana as though it were mana of any color to activate those abilities" with
        | some (pre, _) => (pre, true)
        | none => (srcStr00, false)
      let (srcStr, exclMana) :=
        match dropSuffixCI? srcStr0 " except mana abilities" with
        | some pre => (pre, true)
        | none => (srcStr0, false)
      let srcClean := (dropPrefixCI? srcStr "all ").getD srcStr
      let srcLow := lower srcClean
      if srcLow == "the exiled card" || srcLow == "the exiled cards" ||
          srcLow == "cards exiled with this permanent" || srcLow == "cards exiled with this artifact" ||
          srcLow == "card exiled with this permanent" || srcLow == "card exiled with this artifact" ||
          srcLow == "cards exiled with it" || srcLow == "the card exiled with this permanent" ||
          srcLow == "the card exiled with this artifact" then
        return some #[.continuous cond? scope (.copyActivatedFrom { zones := .exile, pred := .isKind .exiledWithSource } false false exclMana spendAnyForThose)]
      if let some np := parseNounPhrase srcClean then
        return some #[.continuous none scope (.copyActivatedFrom np.filter false false exclMana spendAnyForThose)]

  -- 3h5. Graveyard encore-equal-mana-value grant (`"Each outlaw creature card in your graveyard has encore {X}, where X is its mana value."`, `Graywater's Fixer`)
  if let some (scopeStr, afterEnc) := (b1Sl.splitFirstLow? " has encore {x}" false).orElse
      (fun _ => b1Sl.splitFirstLow? " have encore {x}" false) then
    let afLow := lower (cleanClause afterEnc)
    if afLow.contains "where x is its mana value" || afLow.contains "where x is that card's mana value" ||
        afLow.contains "where x is their mana value" then
      if let some scope := parseStaticScope? scopeStr cardName then
        return some #[.continuous cond? scope .grantEncoreEqualManaValue]

  -- 3i. General `cond?` + `<scope> <ContinuousMod>` fallback (with optional `", where x is <val>"`)
  let (bodyMain, staticBoundX?, boundXUsesAmongIt) : String × Option ValueExpr × Bool :=
    match b1Sl.splitLastLow? ", where x is " with
    | some (mainPart, valStr) =>
      match parseValueExpr valStr with
      | some v => (mainPart, some v, (lower valStr).contains "among it")
      | none => (body1, none, false)
    | none => (body1, none, false)
  let bmSl := LowerSlice.of bodyMain
  for (sepLow, verbW) in #[
    (" gets ", "gets"), (" get ", "get"), (" has ", "has"), (" have ", "have"),
    (" loses ", "loses"), (" lose ", "lose"), (" isn't ", "isn't"), (" aren't ", "aren't"),
    (" is ", "is"), (" are ", "are"), (" can't ", "can't")
  ] do
    if let some (scopeStr, modRest) := bmSl.splitFirstLow? sepLow then
      let scope? : Option ObjectFilter :=
        let sLow := lower (cleanClause scopeStr)
        if cond? == some (.thisMatches .isPaired) &&
            (sLow == "both creatures" || sLow == "each of those creatures" || sLow == "those creatures") then
          some { zones := .battlefield, pred := .any #[.sameAs .this, .pairedWith .this] }
        else parseStaticScope? scopeStr cardName
      if let some scope := scope? then
        if let some (cm0, _) := parseContinuousMod? qp { cardName, boundX? := staticBoundX? } (verbW ++ " " ++ modRest) then
          let cm := match staticBoundX? with
            | some v =>
              let v' :=
                if scope != StaticAbility.scopeSelf && boundXUsesAmongIt then
                  ({ onValueExpr := fun
                      | .subtypeCount cat .this => .subtypeCount cat .candidate
                      | other => other } : ExprTransform).mapValueExpr v
                else v
              substXContinuousMod v' cm0
            | none => cm0
          let cmNorm := normStaticCm cm
          match cmNorm with
          | .all #[m1, .applyRule (.combat (.cantBeBlockedBy .self bp))] =>
            return some #[
              .continuous cond? scope m1,
              .ruleModifying cond? (.combat (.cantBeBlockedBy (.matching scope) bp))
            ]
          | .all #[m1, .applyRule (.player (.cantSacrifice .any (.sameAs .this)))] =>
            return some #[
              .continuous cond? scope m1,
              .ruleModifying cond? (.player (.cantSacrifice .any scope.pred))
            ]
          | _ =>
            return some #[.continuous cond? scope cmNorm]

  -- 4. Novel fallback rules (spell cost modifiers, additional lands, player protection, compound lord buffs)
  if let some sas := parseNovelStaticFallback cond? body1 cardName then
    if !sas.isEmpty then return some sas

  return none

/-- Unified Stage-4c compositional parser for `StaticAbility` lines
(CR 113.3d / 604 / 613 / 614–616 / 722.2), accepting `QuotedAbilityParsers` for
recursive quoted `"..."` granted abilities and CR 722.2 Station striations. -/
partial def parseStaticAbilityWith (qp : QuotedAbilityParsers) (raw : String)
    (cardName : String := "") : Option (Array StaticAbility) := Id.run do
  -- 0. CR 722.2 Station striation (`N+ | [P/T] <abilities>[\n<more abilities>]`),
  -- CR 702.87 Leveler striations, and structured MB2 playtest statics.
  let rawTrim := raw.trimAscii.copy
  if let some stationRes := parseStationStriationStatic? qp
      (fun abLine => parseStaticAbilityWith qp abLine cardName) rawTrim cardName then
    return stationRes
  if let some blkRes := parseLevelAndPlaytestBlockStatic? qp
      (fun abLine => parseStaticAbilityWith qp abLine cardName) rawTrim cardName then
    return some blkRes

  -- Bolshack Dragon: `"While attacking, this creature gets +1 power for each red card in your graveyard."`
  if let some whileRest := dropPrefixCI? rawTrim "while attacking, " then
    let normWhile := whileRest.replace " +1 power " " +1/+0 "
    let atkCond : Condition := .exists (.filter .this (.combatRole .attacking))
    if let some sas := parseStaticAbilityWith qp normWhile cardName then
      return some (sas.map fun
        | .continuous none sc m => .continuous (some atkCond) sc m
        | .continuous (some c) sc m => .continuous (some (.all #[atkCond, c])) sc m
        | other => other)

  let pre := (preprocessOracleLine raw).trimAscii.copy
  if pre.isEmpty then return none
  let (lbl?, body0) := extractLeadingLabel pre
  let wrapLabelCond (extraCond : Condition) : StaticAbility → StaticAbility :=
    let conjoinC : Option Condition → Option Condition
      | none => some extraCond
      | some c => some (.all #[extraCond, c])
    fun
      | .continuous c? sc m => .continuous (conjoinC c?) sc m
      | .ruleModifying c? r => .ruleModifying (conjoinC c?) r
      | .costModifier c? t m => .costModifier (conjoinC c?) t m
      | .replacement c? s => .replacement (conjoinC c?) s
      | other => other
  if let some (.anchor name) := lbl? then
    let anchorCond : Condition := .exists (.filter .this (.chosenAnchorIs name))
    return (parseStaticAbilityWith qp body0 cardName).map (·.map (wrapLabelCond anchorCond))
  if lbl? == some .maxSpeed then
    return parsePrefixedSelfGrantStatic? StaticAbility.condMaxSpeed qp
      (fun s => parseStaticAbilityWith qp s cardName) body0 cardName
  if lbl? == some .solved then
    let solvedCond : Condition := Condition.thisMatches (.hasDesignation .solved)
    return (parseStaticAbilityWith qp body0 cardName).map (·.map (wrapLabelCond solvedCond))
  if lbl? == some .infinity then
    return parsePrefixedSelfGrantStatic? (Condition.thisMatches (.hasDesignation .harnessed)) qp
      (fun s => parseStaticAbilityWith qp s cardName) body0 cardName

  -- Guard against triggered/activated lines (colon before first quote)
  let b0Low := lower body0
  if b0Low.startsWith "when " || b0Low.startsWith "whenever " || b0Low.startsWith "at the beginning" then
    return none
  let body0NoCard := replaceCardNameOutsideQuotes body0 cardName "this permanent"
  let beforeQuote := (body0NoCard.splitOn "\"").headD body0NoCard
  if beforeQuote.contains ':' then
    return none

  -- 1. Quoted `"..."` granted abilities (`<scope> have "..."` or
  -- `Equipped/Enchanted creature gets ... and has "..."`), parsed recursively via `qp`!
  if body0.contains '"' then
    if b0Low.startsWith "as " &&
        (b0Low.contains " transforms into " || b0Low.contains " converts into ") &&
        b0Low.contains ", you get " then
      if let some (_, embStr) := splitFirstUnquotedCI? body0 ", you get " then
        if let some emb := parseEmblemSpec? qp embStr then
          return some #[.replacement none (.asTransformsCreateEmblem emb)]
    let (cond?, body1Raw) := peelStaticCond body0 cardName
    let b0Sl := LowerSlice.of body0
    let condAboutAttachedHost : Bool :=
      b0Sl.startsWithLow "as long as equipped creature " ||
      b0Sl.startsWithLow "as long as fortified land " ||
      b0Sl.startsWithLow "as long as enchanted creature " ||
      b0Sl.startsWithLow "as long as enchanted permanent " ||
      match cond? with
      | some (.exists (.filter .attachedHost _)) => true
      | _ => false
    let attachedHostLabel :=
      if b0Sl.startsWithLow "as long as enchanted creature " || b0Sl.low.contains "enchanted creature" then
        "enchanted creature "
      else if b0Sl.startsWithLow "as long as fortified land " || b0Sl.low.contains "fortified land" then
        "fortified land "
      else if b0Sl.low.contains "enchanted permanent" then
        "enchanted permanent "
      else "equipped creature "
    let body1 :=
      if condAboutAttachedHost then
        if let some rest := dropPrefixCI? body1Raw "it's " then attachedHostLabel ++ "is " ++ rest
        else if let some rest := dropPrefixCI? body1Raw "it " then attachedHostLabel ++ rest
        else body1Raw
      else body1Raw
    let b1Sl := LowerSlice.of body1
    if let some (subjStr, hasRest) := b1Sl.splitFirstLow? " can't be attacked and has " then
      let subjNorm := replaceCardNameOutsideQuotes subjStr cardName "this permanent"
      if DiscourseCtx.isSelfPhrase subjNorm then
        if let some (cm, _) := parseContinuousMod? qp { cardName } ("has " ++ hasRest) then
          return some #[
            .ruleModifying cond? (.combat (.cantAttackPlayer (.hasType .creature) .you (some (.sameAs .this)) false)),
            .continuous cond? StaticAbility.scopeSelf cm
          ]
    for (sepLow, verbW) in #[(" have ", "have"), (" has ", "has"), (" gets ", "gets"), (" get ", "get"), (" is ", "is"), (" are ", "are"), (" loses ", "loses"), (" lose ", "lose")] do
      if let some (scopeStr, modRest0) := b1Sl.splitFirstLow? sepLow then
        if let some scope := parseStaticScope? scopeStr cardName then
          -- Split trailing non-quoted sentence after closing quote (`Draconic Destiny`:
          -- `Enchanted creature gets +1/+1 and has flying, haste, and "{1}: ...". It's a Dragon in addition to its other types.`)
          let (modRest, trailingSent?) : String × Option String :=
            match splitLastCI? modRest0 "\"" with
            | some (preQ, afterQ) =>
              let tail := cleanClause afterQ
              if !tail.isEmpty && !tail.startsWith "and " && !tail.startsWith "or " && !tail.startsWith "," then
                (preQ ++ "\"", some tail)
              else (modRest0, none)
            | none => (modRest0, none)
          let (modStr, ctxCardName) :=
            if scope != StaticAbility.scopeSelf && !cardName.isEmpty && modRest.contains '"' then
              let replaced :=
                match modRest.splitOn cardName with
                | [] => modRest
                | first :: rest =>
                  rest.foldl (fun acc seg =>
                    let repl := if (lower acc).endsWith "named " then cardName else "the permanent that granted this ability"
                    acc ++ repl ++ seg) first
              (replaced, "")
            else (modRest, cardName)
          if let some (cm, _) := parseContinuousMod? qp { cardName := ctxCardName } (verbW ++ " " ++ modStr) then
            match trailingSent? with
            | none => return some #[.continuous cond? scope cm]
            | some tSent =>
              let scopePfx := scopeStr.trimAscii.copy ++ " "
              let tExpanded :=
                if let some r := dropPrefixCI? tSent "it's " then scopePfx ++ "is " ++ r
                else if let some r := dropPrefixCI? tSent "they're " then scopePfx ++ "are " ++ r
                else if let some r := dropPrefixCI? tSent "it " then scopePfx ++ r
                else if let some r := dropPrefixCI? tSent "they " then scopePfx ++ r
                else tSent
              if let some extraSas := parseStaticAbilityWith qp tExpanded cardName then
                if !extraSas.isEmpty then
                  let extraWrapped := match cond? with
                    | some c => extraSas.map (wrapLabelCond c)
                    | none => extraSas
                  return some (#[.continuous cond? scope cm] ++ extraWrapped)

  -- 2. Core unconditional rules (Enchant, cost modifiers, rules, ETB, scaling buffs)
  if let some sas := parseCoreStaticRules pre cardName then
    if !sas.isEmpty then return some sas
  if body0 != pre then
    if let some sas := parseCoreStaticRules body0 cardName then
      if !sas.isEmpty then return some sas

  -- 3. Conditional & extended compositional static forms:
  let norm := cleanClause (replaceCardNameOutsideQuotes body0 cardName "this permanent")
  let normSl := LowerSlice.of norm
  -- Flickering Ward: `"<Aura buff>. This effect doesn't remove this Aura."`
  if let some preKeep := normSl.dropSuffixLow? ". this effect doesn't remove this aura" then
    if let some sas := parseStaticAbilityWith qp preKeep cardName then
      let rec setKeepAura : ContinuousModification → ContinuousModification
        | .grantKeywords ks _ => .grantKeywords ks true
        | .all ms => .all (ms.attach.map fun ⟨m, _⟩ => setKeepAura m)
        | other => other
      let updated := sas.map fun
        | .continuous c? sc m => .continuous c? sc (setKeepAura m)
        | other => other
      return some updated
  -- Eidolon of Countless Battles: `"This creature and enchanted creature each get +1/+1 for each <A> and +1/+1 for each <B>"`
  if let some restEach := (normSl.dropPrefixLow? "this creature and enchanted creature each get +1/+1 for each ").orElse
      (fun _ => normSl.dropPrefixLow? "this permanent and enchanted creature each get +1/+1 for each ") then
    if let some (aStr, bStr) := splitFirstCI? restEach " and +1/+1 for each " then
      let va? := (parseValueExpr ("the number of " ++ aStr)).orElse (fun _ => parseValueExpr ("for each " ++ aStr))
      let vb? := (parseValueExpr ("the number of " ++ bStr)).orElse (fun _ => parseValueExpr ("for each " ++ bStr))
      if let (some va, some vb) := (va?, vb?) then
        let sum := ValueExpr.binary .add va vb
        return some #[
          .continuous none StaticAbility.scopeSelf (.modifyPT sum sum),
          .continuous none StaticAbility.scopeEnchantedCreature (.modifyPT sum sum)
        ]
  -- Muckslinger / Intrepid Ace: `"<scope> gets +P/+T as long as it's not / it isn't attacking or blocking"`
  if let some preNotCombat := (normSl.dropSuffixLow? " as long as it's not attacking or blocking").orElse
      (fun _ => (normSl.dropSuffixLow? " as long as they're not attacking or blocking").orElse
        (fun _ => (normSl.dropSuffixLow? " as long as it isn't attacking or blocking").orElse
          (fun _ => normSl.dropSuffixLow? " as long as they aren't attacking or blocking"))) then
    if let some sas := parseStaticAbilityWith qp preNotCombat cardName then
      let extraPred : ObjectPred := .not (.any #[.combatRole .attacking, .combatRole .blocking])
      let addNotCombat : StaticAbility → StaticAbility
        | .continuous c? sc m =>
          let flat := match sc.pred with | .all ps => ps | p => #[p]
          let pred' := ObjectPred.andAll (rankObjectPreds (flat.push extraPred))
          .continuous c? { sc with pred := pred' } m
        | other => other
      return some (sas.map addNotCombat)
  -- Arcades Sabboth: `"Each <scope> gets +P/+T as long as it's not attacking"` (per-creature predicate, not global `.this` condition)
  if let some preNotAtk := (normSl.dropSuffixLow? " as long as it's not attacking").orElse
      (fun _ => (normSl.dropSuffixLow? " as long as they're not attacking").orElse
        (fun _ => (normSl.dropSuffixLow? " as long as it isn't attacking").orElse
          (fun _ => normSl.dropSuffixLow? " as long as they aren't attacking"))) then
    let preLow := lower preNotAtk
    if !preLow.startsWith "this " && !preLow.startsWith "equipped " &&
        !preLow.startsWith "enchanted " && !preLow.startsWith "fortified " then
      if let some sas := parseStaticAbilityWith qp preNotAtk cardName then
        let extraPred : ObjectPred := .not (.combatRole .attacking)
        let addNotAtk : StaticAbility → StaticAbility
          | .continuous c? sc m =>
            let flat := match sc.pred with | .all ps => ps | p => #[p]
            let pred' := ObjectPred.andAll (rankObjectPreds (flat.push extraPred))
            .continuous c? { sc with pred := pred' } m
          | other => other
        return some (sas.map addNotAtk)
  -- Conditional Aura/Equipment alternate-buff sentences (`Gift of Fangs`, `Relic Axe`)
  if let some (s1, s2) := normSl.splitFirstLow? ". otherwise, it " then
    if let some (buff1, condStr0) := splitFirstUnquotedCI? s1 " as long as it's " then
      let b1Low := lower buff1
      if b1Low.startsWith "enchanted creature " || b1Low.startsWith "equipped creature " || b1Low.startsWith "enchanted permanent " then
        let scope :=
          if b1Low.startsWith "equipped creature " then StaticAbility.scopeEquippedCreature
          else if b1Low.startsWith "enchanted permanent " then StaticAbility.scopeEnchantedPermanent
          else StaticAbility.scopeEnchantedCreature
        let mod1Str := (buff1.drop (if b1Low.startsWith "enchanted permanent " then 20 else if b1Low.startsWith "equipped creature " then 18 else 19)).copy
        match parseNounPhrase condStr0, parseContinuousMod? qp { cardName } mod1Str, parseContinuousMod? qp { cardName } s2 with
        | some np, some (cm1, _), some (cm2, _) =>
          let cond := Condition.exists (.filter .attachedHost np.filter.pred)
          let remapLeaf : RuleModification → RuleModification
            | .combat (.cantAttack .self) => .combat (.cantAttack (.matching scope))
            | .combat (.cantBlock .self u?) => .combat (.cantBlock (.matching scope) u?)
            | other => other
          let sa2 : StaticAbility :=
            match normStaticCm cm2 with
            | .applyRule (.all rs) => .ruleModifying (some (.not cond)) (.all (rs.map remapLeaf))
            | .applyRule r => .ruleModifying (some (.not cond)) (remapLeaf r)
            | other => .continuous (some (.not cond)) scope other
          return some #[
            .continuous (some cond) scope (normStaticCm cm1),
            sa2
          ]
        | some np, some (cm1, _), none =>
          -- Burden of Proof: `"Enchanted creature gets +2/+2 as long as it's a Detective you control. Otherwise, it has base power and toughness 1/1 and can't block Detectives."`
          if let some (s2Base, blkPredStr) := splitFirstUnquotedCI? s2 " and can't block " then
            match parseContinuousMod? qp { cardName } s2Base, parseNounPhrase blkPredStr with
            | some (cm2, _), some blkNp =>
              let cond := Condition.exists (.filter .attachedHost np.filter.pred)
              return some #[
                .continuous (some cond) scope (normStaticCm cm1),
                .continuous (some (.not cond)) scope (normStaticCm cm2),
                .ruleModifying (some (.not cond)) (.combat (.cantBlockMatching (.sameAs .attachedHost) blkNp.filter.pred))
              ]
            | _, _ => pure ()
        | _, _, _ => pure ()
  -- So Tiny: `"Enchanted creature gets -2/-0. It gets -6/-0 instead as long as its controller has seven or more cards in their graveyard."`
  if let some (s1, s2) := normSl.splitFirstLow? ". it " then
    if let some (mod2Str, condStr) := splitFirstUnquotedCI? s2 " instead as long as " then
      let s1Low := lower s1
      if s1Low.startsWith "enchanted creature " || s1Low.startsWith "equipped creature " || s1Low.startsWith "enchanted permanent " then
        let scope :=
          if s1Low.startsWith "equipped creature " then StaticAbility.scopeEquippedCreature
          else if s1Low.startsWith "enchanted permanent " then StaticAbility.scopeEnchantedPermanent
          else StaticAbility.scopeEnchantedCreature
        let mod1Str := (s1.drop (if s1Low.startsWith "enchanted permanent " then 20 else if s1Low.startsWith "equipped creature " then 18 else 19)).copy
        match parseStaticOrInstrCond? condStr cardName, parseContinuousMod? qp { cardName } mod1Str, parseContinuousMod? qp { cardName } mod2Str with
        | some cond, some (cm1, _), some (cm2, _) =>
          return some #[
            .continuous (some (.not cond)) scope (normStaticCm cm1),
            .continuous (some cond) scope (normStaticCm cm2)
          ]
        | _, _, _ => pure ()
  if let some (s1, s2) := normSl.splitFirstLow? ". if it's " then
    if let some (predStr, mod2Tail) := splitFirstUnquotedCI? s2 ", it " then
      if let some mod2Str := dropSuffixCI? mod2Tail " instead" then
        let s1Low := lower s1
        if s1Low.startsWith "enchanted creature " || s1Low.startsWith "equipped creature " || s1Low.startsWith "enchanted permanent " then
          let scope :=
            if s1Low.startsWith "equipped creature " then StaticAbility.scopeEquippedCreature
            else if s1Low.startsWith "enchanted permanent " then StaticAbility.scopeEnchantedPermanent
            else StaticAbility.scopeEnchantedCreature
          let mod1Str := (s1.drop (if s1Low.startsWith "enchanted permanent " then 20 else if s1Low.startsWith "equipped creature " then 18 else 19)).copy
          match parseNounPhrase predStr, parseContinuousMod? qp { cardName } mod1Str, parseContinuousMod? qp { cardName } mod2Str with
          | some np, some (cm1, _), some (cm2, _) =>
            let cond := Condition.exists (.filter .attachedHost np.filter.pred)
            return some #[
              .continuous (some cond) scope (normStaticCm cm2),
              .continuous (some (.not cond)) scope (normStaticCm cm1)
            ]
          | _, _, _ => pure ()
  -- Multi-sentence conditional self-buff (`Elenda, Saint of Dusk`: `"As long as ..., <self> gets ... . <self> gets an additional ... as long as ..."`)
  if !norm.contains '"' then
    if let some (s1, s2) := normSl.splitFirstLow? ". " then
      if !s1.contains '.' && !s2.contains '.' &&
          ((lower s1).contains "as long as " || (lower s2).contains "as long as ") &&
          ((lower s2).startsWith "this permanent gets " || (lower s2).startsWith "this creature gets ") then
        match parseStaticAbilityWith qp s1 cardName, parseStaticAbilityWith qp s2 cardName with
        | some sas1, some sas2 => return some (sas1 ++ sas2)
        | _, _ => pure ()
  -- `Wretched Bonemass`: `"<subj> has <kw1> as long as <src> has <kw1>[. The same is true for <kw2, ...>]"`
  if normSl.low.contains " as long as " && (normSl.low.contains " used to craft " || normSl.low.contains ". the same is true for ") then
    let (firstSent, restKwsStr?) : String × Option String :=
      match normSl.splitFirstLow? ". the same is true for " with
      | some (a, b) => (a, some b)
      | none => (norm, none)
    if let some (lhs, rhs) := splitFirstCI? firstSent " as long as " then
      let lhsSplit? := (splitFirstCI? lhs " has ").orElse fun _ => splitFirstCI? lhs " have "
      let rhsSplit? := (splitFirstCI? rhs " has ").orElse fun _ => splitFirstCI? rhs " have "
      match lhsSplit?, rhsSplit? with
      | some (subjStr, kw1Str), some (srcStr, _) =>
        match parseStaticScope? subjStr cardName, parseObjectExpr? srcStr, KeywordTag.ofOracle? (cleanClause kw1Str) with
        | some scope, some srcObj, some kw1 =>
          let mut kws : Array KeywordTag := #[kw1]
          let mut ok := true
          if let some rStr := restKwsStr? then
            for part in splitTopLevelList rStr do
              match KeywordTag.ofOracle? (cleanClause part) with
              | some k => kws := kws.push k
              | none => ok := false; break
          if ok then
            return some #[.continuous none scope (.shareKeywordsFrom srcObj kws)]
        | _, _, _ => pure ()
      | _, _ => pure ()
  -- `Radiant Destiny`: `"<scope> <mod1>. As long as <cond>, they/it [also] <mod2>"`
  if let some (s1, s2) := normSl.splitFirstLow? ". as long as " then
    if !s1.contains '.' && !s2.contains '.' then
      let splitCondMod? : Option (String × String) :=
        (splitFirstCI? s2 ", they also ").orElse fun _ =>
        (splitFirstCI? s2 ", it also ").orElse fun _ =>
        (splitFirstCI? s2 ", they ").orElse fun _ =>
        splitFirstCI? s2 ", it "
      if let some (condStr, mod2Str) := splitCondMod? then
        if let some sas1 := parseStaticAbilityWith qp s1 cardName then
          if hs1 : sas1.size = 1 then
            match sas1[0]'(by omega) with
            | .continuous c1 scope cm1 =>
              match parseStaticOrInstrCond? condStr cardName, parseContinuousMod? qp { cardName } mod2Str with
              | some cond, some (cm2, _) =>
                return some #[.continuous c1 scope cm1, .continuous (some cond) scope (normStaticCm cm2)]
              | _, _ => pure ()
            | _ => pure ()
  -- Multi-sentence Aura/permanent static ability (`"<scope> is <mod>. It <mod2>"`, e.g. `Retro-Mutation`)
  if let some (s1, s2) := (normSl.splitFirstLow? ". it ").orElse (fun _ => normSl.splitFirstLow? ". they ") then
    if !s1.contains '.' && !s2.contains '.' then
      if let some sas1 := parseStaticAbilityWith qp s1 cardName then
        if hs1 : sas1.size = 1 then
          match sas1[0]'(by omega) with
          | .continuous c1 scope cm1 =>
            if let some (cm2, _) := parseContinuousMod? qp { cardName } s2 then
              let cm2Items := match cm2 with | .all ms => ms | m => #[m]
              let mut contExtras : Array ContinuousModification := #[]
              let mut ruleExtras : Array StaticAbility := #[]
              for m in cm2Items do
                match m with
                | .applyRule (.combat (.cantAttack .self)) =>
                  ruleExtras := ruleExtras.push (.continuous c1 scope (.applyRule (.combat (.cantAttack .self))))
                | .applyRule (.combat (.cantBlock .self u?)) =>
                  ruleExtras := ruleExtras.push (.ruleModifying c1 (.combat (.cantBlock (.matching scope) u?)))
                | other => contExtras := contExtras.push other
              let mergedCm : ContinuousModification :=
                if contExtras.isEmpty then cm1
                else
                  let cm1Items := match cm1 with | .all ms => ms | m => #[m]
                  .all (cm1Items ++ contExtras)
              return some (#[.continuous c1 scope mergedCm] ++ ruleExtras)
          | _ => pure ()
  -- `Rootpath Purifier`: `"Lands you control and land cards in your library are basic."`
  if let some (lhsScope, rhsRest) := normSl.splitFirstLow? " and " then
    if let some (rhsScope, supStr) := splitFirstCI? rhsRest " are " then
      if let some sup := Supertype.ofOracle? (cleanClause supStr) then
        if let (some sc1, some sc2) := (parseStaticScope? lhsScope cardName, parseStaticScope? rhsScope cardName) then
          let mod : ContinuousModification := .modifyTypes { mode := .add, supertypes := #[sup] }
          return some #[.continuous none sc1 mod, .continuous none sc2 mod]

  -- `Secret Arcade // Dusty Parlor`: `"<scope1> and permanent spells you control are <type> in addition to their other types"`
  if let some (lhsScope, rhsRest) := normSl.splitFirstLow? " and permanent spells you control are " then
    if let some tyStr0 := dropSuffixCI? rhsRest " in addition to their other types" then
      let tyStr := (dropSuffixCI? tyStr0 "s").getD tyStr0
      if let (some sc1, some ct) := (parseStaticScope? lhsScope cardName, CardType.ofOracle? (lower tyStr)) then
        let sc2 : ObjectFilter := { zones := .stack, pred := .all #[.isKind .permanentCard, .controlledBy .you] }
        let mod : ContinuousModification := .modifyTypes { mode := .add, types := #[ct] }
        return some #[.continuous none sc1 mod, .continuous none sc2 mod]
  -- `Arvinox, the Mind Flail`: `"<self> isn't a creature unless <cond>"`
  if let some (subjStr, unlessCondStr) := normSl.splitFirstLow? " isn't a creature unless " then
    if DiscourseCtx.isSelfPhrase subjStr then
      if let some uCond := parseStaticOrInstrCond? unlessCondStr cardName then
        return some #[.continuous (some (.not uCond)) StaticAbility.scopeSelf
          (.modifyTypes { mode := .add, removeTypes := #[.creature] })]
  -- `Tromokratis`: `"<self> has <kws> unless <cond>"`
  if let some (lhsStr, unlessCondStr) := normSl.splitFirstLow? " unless " then
    if let some (subjStr, kwStr) := splitFirstCI? lhsStr " has " then
      if DiscourseCtx.isSelfPhrase subjStr && !kwStr.contains '"' then
        if let (some kws, some uCond) := (parseKeywordList? kwStr, parseStaticOrInstrCond? unlessCondStr cardName) then
          return some #[.continuous (some (.not uCond)) StaticAbility.scopeSelf (.grantKeywords kws)]
  -- `Grist, the Hunger Tide`: `"As long as <self> isn't on the battlefield, it's a P/T <Subtype> creature in addition to its other types"`
  if let some (condPart, bodyPart) := normSl.splitFirstLow? " isn't on the battlefield, " then
    if let some subjStr := dropPrefixCI? condPart "as long as " then
      if DiscourseCtx.isSelfPhrase subjStr then
        let bClean :=
          if let some r := dropPrefixCI? bodyPart "it's " then "is " ++ r
          else if let some r := dropPrefixCI? bodyPart "this permanent is " then "is " ++ r
          else if let some r := dropPrefixCI? bodyPart "this planeswalker is " then "is " ++ r
          else bodyPart
        if let some (cm, _) := parseContinuousMod? qp { cardName } bClean then
          let offBfCond : Condition := .not (.exists (.inZones .battlefield (.sameAs .this)))
          return some #[.continuous (some offBfCond) { zones := .allZones, pred := .sameAs .this } cm]
  -- `Encroaching Mycosynth`: `"Nonland permanents you control are artifacts in addition to their other types. The same is true for permanent spells you control and nonland permanent cards you own that aren't on the battlefield."`
  if normSl.low == "nonland permanents you control are artifacts in addition to their other types. the same is true for permanent spells you control and nonland permanent cards you own that aren't on the battlefield" then
    return some #[.continuous none
      { zones := .allZones, pred := .all #[.not (.hasType .land), .controlledBy .you] }
      (.modifyTypes { mode := .add, types := #[.artifact] })]
  -- `Maskwood Nexus`: `"Creatures you control are every creature type. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."`
  if normSl.low == "creatures you control are every creature type. the same is true for creature spells you control and creature cards you own that aren't on the battlefield" then
    return some #[.continuous none { zones := .allZones, pred := .all #[.hasType .creature, .controlledBy .you] } .addAllCreatureTypes]
  -- `Leyline of Transformation`: `"Creatures you control are the chosen type in addition to their other types. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."`
  if normSl.low == "creatures you control are the chosen type in addition to their other types. the same is true for creature spells you control and creature cards you own that aren't on the battlefield" then
    return some #[.continuous none { zones := .allZones, pred := .all #[.hasType .creature, .controlledBy .you] } .addChosenCreatureType]
  -- `Rukarumel, Biologist`: `"<Sub>s you control and nontoken creatures you control are the chosen type in addition to their other [creature ]types. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."`
  if let some preRuka := (normSl.dropSuffixLow? " and nontoken creatures you control are the chosen type in addition to their other creature types. the same is true for creature spells you control and creature cards you own that aren't on the battlefield").orElse
      (fun _ => normSl.dropSuffixLow? " and nontoken creatures you control are the chosen type in addition to their other types. the same is true for creature spells you control and creature cards you own that aren't on the battlefield") then
    if let some subStr := dropSuffixCI? preRuka " you control" then
      if let some sub := CardSubtype.ofOracle? subStr then
        return some #[.continuous none
          { zones := .allZones
            pred := .any #[.all #[.hasSubtype (.literal sub), .controlledBy .you],
                           .all #[.isToken false, .hasType .creature, .controlledBy .you]] }
          .addChosenCreatureType]
  -- `Conspiracy`: `"Creatures you control are the chosen type. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."`
  if normSl.low == "creatures you control are the chosen type. the same is true for creature spells you control and creature cards you own that aren't on the battlefield" then
    return some #[.continuous none { zones := .allZones, pred := .all #[.hasType .creature, .controlledBy .you] } .setChosenCreatureType]
  -- `Roshan, Hidden Magister` / subtype-grant across battlefield + spells + off-battlefield cards
  if let some preSame := normSl.dropSuffixLow? " in addition to their other types. the same is true for creature spells you control and creature cards you own that aren't on the battlefield" then
    let pSl := LowerSlice.of preSame
    let (isOther, subStr?) :=
      if let some r := pSl.dropPrefixLow? "other creatures you control are " then (true, some r)
      else if let some r := pSl.dropPrefixLow? "creatures you control are " then (false, some r)
      else (false, none)
    if let some subStr := subStr? then
      if let some sub := CardSubtype.ofOracle? subStr then
        let pred := if isOther then ObjectPred.all #[.otherThan .this, .hasType .creature, .controlledBy .you]
          else ObjectPred.all #[.hasType .creature, .controlledBy .you]
        return some #[.continuous none { zones := .allZones, pred } (.modifyTypes { mode := .add, subtypes := #[sub] })]
  -- `Dune Chanter`: `"Lands you control and land cards you own that aren't on the battlefield are Deserts in addition to their other types."`
  if let some preLandAdd := normSl.dropSuffixLow? " in addition to their other types" then
    if let some subStr := dropPrefixCI? preLandAdd "lands you control and land cards you own that aren't on the battlefield are " then
      if let some sub := CardSubtype.ofOracle? subStr then
        return some #[.continuous none
          { zones := { zones := #[.battlefield, .hand, .library, .graveyard, .exile, .command], owner := .any }
            pred := .all #[.hasType .land, .controlledBy .you] }
          (.modifyTypes { mode := .add, subtypes := #[sub] })]
  -- `Duplicant`: `"As long as a card exiled with this creature is a creature card, this creature has the power, toughness, and creature types of the last creature card exiled with it. It's still a Shapeshifter."`
  if normSl.low.contains "has the power, toughness, and creature types of the last creature card exiled with it" then
    if let some (_, afterEx) := normSl.splitFirstLow? "has the power, toughness, and creature types of the last creature card exiled with it" then
      let keepSubs : Array CardSubtype :=
        match splitFirstUnquotedCI? afterEx "it's still " with
        | some (_, subPart0) =>
          let subPart1 := cleanClause subPart0
          let subPart := ((dropPrefixCI? subPart1 "an ").orElse fun _ => dropPrefixCI? subPart1 "a ") |>.getD subPart1
          match CardSubtype.ofOracle? subPart with
          | some s => #[s]
          | none => #[]
        | none => #[]
      let dupCond : Condition := .exists (.filter (.linkedExile .this) (.hasType .creature))
      return some #[.continuous (some dupCond) StaticAbility.scopeSelf (.copyLinkedCreatureStatsAndTypes keepSubs)]
  if let some extraRest := normSl.dropPrefixLow? "if one or more tokens would be created under your control, those tokens plus " then
    if let some tokStr0 := dropSuffixCI? extraRest " are created instead" then
      let tokStr1 := ((dropPrefixCI? tokStr0 "an additional ").orElse fun _ =>
        (dropPrefixCI? tokStr0 "a additional ").orElse fun _ =>
        (dropPrefixCI? tokStr0 "an ").orElse fun _ => dropPrefixCI? tokStr0 "a ") |>.getD tokStr0
      if let some (tokSpec, _, _) := parseTokenDesc? qp { cardName } tokStr1 (fun c _ => some (.this, c)) then
        return some #[.replacement none (.extraTokenWith .you .anyObject tokSpec 1 (perEvent := true))]
  if let some oneMoreRest := normSl.dropPrefixLow? "if one or more " then
    if let some (fromStr, afterPlus) := splitFirstUnquotedCI? oneMoreRest " tokens would be created under your control, those tokens plus an additional " then
      if let some tokStr := dropSuffixCI? afterPlus " are created instead" then
        if let some np := (parseNounPhrase fromStr).orElse fun _ => parseNounPhrase ("a " ++ fromStr) then
          if let some (tokSpec, _, _) := parseTokenDesc? qp { cardName } tokStr (fun c _ => some (.this, c)) then
            return some #[.replacement none (.extraTokenWith .you np.filter.pred tokSpec 1 (perEvent := true))]
  -- Two-sentence `"As long as <cond>, <s1>. Otherwise, <s2>"` static abilities (e.g. `Dog Umbra`, `Hunter's Blowgun`)
  if let some (s1, s2Raw) := normSl.splitFirstLow? ". otherwise, " then
    if !s1.contains '.' && !s2Raw.contains '.' then
      let s1Low := lower s1
      let s2 :=
        let hostPrefix? : Option String :=
          if s1Low.startsWith "equipped creature " || s1Low.contains "equipped creature" then some "equipped creature "
          else if s1Low.startsWith "enchanted creature " || s1Low.contains "enchanted creature" then some "enchanted creature "
          else if s1Low.startsWith "enchanted permanent " || s1Low.contains "enchanted permanent" then some "enchanted permanent "
          else if s1Low.startsWith "fortified land " || s1Low.contains "fortified land" then some "fortified land "
          else none
        match hostPrefix? with
        | some hp =>
          if let some r := dropPrefixCI? s2Raw "it's " then hp ++ "is " ++ r
          else if let some r := dropPrefixCI? s2Raw "it " then hp ++ r
          else s2Raw
        | none => s2Raw
      let (cond1?, _) := peelStaticCond s1 cardName
      if let some c1 := cond1? then
        if let (some sas1, some sas2) :=
            (parseStaticAbilityWith qp s1 cardName, parseStaticAbilityWith qp s2 cardName) then
          if !sas1.isEmpty && !sas2.isEmpty then
            let addNegCond : StaticAbility → StaticAbility
              | .continuous none sc m => .continuous (some (.not c1)) sc m
              | .continuous (some c2) sc m => .continuous (Condition.andAll #[.not c1, c2]) sc m
              | .ruleModifying none r => .ruleModifying (some (.not c1)) r
              | .ruleModifying (some c2) r => .ruleModifying (Condition.andAll #[.not c1, c2]) r
              | .replacement none r => .replacement (some (.not c1)) r
              | .replacement (some c2) r => .replacement (Condition.andAll #[.not c1, c2]) r
              | other => other
            return some (sas1 ++ sas2.map addNegCond)
  let normForPeel :=
    if let some rest := (normSl.dropPrefixLow? "as long as this permanent is on the battlefield, ").orElse
        (fun _ => (normSl.dropPrefixLow? "as long as this creature is on the battlefield, ").orElse
          (fun _ => (normSl.dropPrefixLow? "as long as this artifact is on the battlefield, ").orElse
            (fun _ => normSl.dropPrefixLow? "as long as ~ is on the battlefield, "))) then
      rest
    else if (normSl.startsWithLow "equipped creature " || normSl.startsWithLow "enchanted creature " ||
        normSl.startsWithLow "enchanted permanent ") && !norm.contains '"' && normSl.low.contains " attached to it" then
      norm.replace " attached to it" " attached to enchanted or equipped permanent"
    else norm
  let (cond?, body1Raw) := peelStaticCond normForPeel cardName
  let condAboutAttachedHost : Bool :=
    normSl.startsWithLow "as long as equipped creature " ||
    normSl.startsWithLow "as long as fortified land " ||
    normSl.startsWithLow "as long as enchanted creature " ||
    normSl.startsWithLow "as long as enchanted permanent " ||
    match cond? with
    | some (.exists (.filter .attachedHost _)) => true
    | _ => false
  let attachedHostLabel :=
    if normSl.startsWithLow "as long as enchanted creature " || normSl.low.contains "enchanted creature" then
      "enchanted creature "
    else if normSl.startsWithLow "as long as fortified land " || normSl.low.contains "fortified land" then
      "fortified land "
    else if normSl.low.contains "enchanted permanent" then
      "enchanted permanent "
    else "equipped creature "
  let body1 :=
    if condAboutAttachedHost then
      if let some rest := dropPrefixCI? body1Raw "it's " then attachedHostLabel ++ "is " ++ rest
      else if let some rest := dropPrefixCI? body1Raw "it " then attachedHostLabel ++ rest
      else body1Raw
    else if let some rest := dropPrefixCI? body1Raw "it's " then "this permanent is " ++ rest
    else if let some rest := dropPrefixCI? body1Raw "it " then "this permanent " ++ rest
    else body1Raw
  let b1Sl := LowerSlice.of body1
  if b1Sl.low == "if a triggered ability of this permanent or an equipment attached to it triggers, that ability triggers an additional time" ||
      b1Sl.low == "if a triggered ability of this creature or an equipment attached to it triggers, that ability triggers an additional time" then
    let sc : ObjectFilter := { zones := .battlefield, pred := .any #[.sameAs .this, .all #[.hasSubtype (.literal .equipment), .attachedTo .this]] }
    return some #[.ruleModifying cond? (.trigger (.extraTrigger sc 1 none))]

  -- 3a. O(1) exact conditional/fixed rules
  if let some mk := exactCondStaticMap.get? b1Sl.low then
    return some (mk cond?)

  -- 3b–3e. CDAs, cast/hand/trigger rules, combat & untap rules, ability cost modifiers
  if let some sas := parseCdaAndRuleStatic? cond? b1Sl cardName then
    return some sas

  -- 3f. Extended replacements (damage mods, exert, as-enters copy, die-exile, token replacements)
  if let some sas := parseExtendedReplacementStatic? qp cond? normSl b1Sl cardName then
    return some sas

  -- 3f2. Conditional board/replacement/cost-modifier statics (`"As long as <cond>, ..."`, `"During turns other than yours, this spell costs {3} more to cast"`)
  if let some c := cond? then
    let attachC : StaticAbility → StaticAbility
      | .continuous none sc m => .continuous (some c) sc m
      | .continuous (some c0) sc m => .continuous (Condition.andAll #[c, c0]) sc m
      | .ruleModifying none r => .ruleModifying (some c) r
      | .ruleModifying (some c0) r => .ruleModifying (Condition.andAll #[c, c0]) r
      | .costModifier none t m => .costModifier (some c) t m
      | .costModifier (some c0) t m => .costModifier (Condition.andAll #[c, c0]) t m
      | .replacement none s => .replacement (some c) s
      | .replacement (some c0) s => .replacement (Condition.andAll #[c, c0]) s
      | other => other
    if let some sas := parseStaticBoardReplRules body1 b1Sl cardName then
      if !sas.isEmpty then
        return some (sas.map attachC)
    if let some (some sas) := parseStaticPlayCostRules body1 b1Sl b1Sl cardName then
      if !sas.isEmpty then
        return some (sas.map attachC)

  -- 3g–4. Paired hexproof, graveyard-ability copy, general continuous mod, novel fallback
  if let some sas := parseContinuousTailStatic? qp cond? normSl b1Sl body1 cardName then
    return some sas
  -- Conditional multi-subject conjunction: `"As long as <cond>, <staticA> and <staticB>"` (e.g. `Angelic Field Marshal`, `Mothers Yamazaki`)
  if let some c := cond? then
    let splitConjunction? : Option (String × String) :=
      (splitFirstUnquotedCI? body1 ", and ").orElse fun _ => splitFirstUnquotedCI? body1 " and "
    if let some (partA0, partB) := splitConjunction? then
      let partA :=
        if !cardName.isEmpty && (lower partA0).endsWith " doesn't apply to them" then
          ((partA0.dropEnd 4).copy) ++ s!"permanents named {cardName}"
        else partA0
      let partBEff :=
        let pbl := lower partB
        let isBareVerb :=
          pbl.startsWith "can't " || pbl.startsWith "cannot " || pbl.startsWith "has " ||
          pbl.startsWith "is " || pbl.startsWith "gets " || pbl.startsWith "attacks " ||
          pbl.startsWith "gains " || pbl.startsWith "loses "
        if isBareVerb then
          let subjPfx? := #["this permanent ", "this creature ", "equipped creature ", "fortified land ", "enchanted creature ", "enchanted permanent "].find? fun p =>
            (lower partA).startsWith p
          match subjPfx? with
          | some p => p ++ partB
          | none => partB
        else partB
      if let (some sasA, some sasB) := (parseStaticAbilityWith qp partA cardName,
          (parseStaticAbilityWith qp partB cardName).orElse fun _ => parseStaticAbilityWith qp partBEff cardName) then
        if !sasA.isEmpty && !sasB.isEmpty then
          let attachCond : StaticAbility → StaticAbility
            | .continuous none sc m => .continuous (some c) sc m
            | .continuous (some c0) sc m => .continuous (Condition.andAll #[c, c0]) sc m
            | .ruleModifying none r => .ruleModifying (some c) r
            | .ruleModifying (some c0) r => .ruleModifying (Condition.andAll #[c, c0]) r
            | .costModifier none t m => .costModifier (some c) t m
            | .costModifier (some c0) t m => .costModifier (Condition.andAll #[c, c0]) t m
            | .replacement none s => .replacement (some c) s
            | .replacement (some c0) s => .replacement (Condition.andAll #[c, c0]) s
            | other => other
          return some ((sasA ++ sasB).map attachCond)
  return none

/-- Standalone static-ability line parser using `QuotedAbilityParsers.empty`. -/
def parseStaticAbilityLine (raw : String) (cardName : String := "") : Option (Array StaticAbility) :=
  parseStaticAbilityWith QuotedAbilityParsers.empty raw cardName

/-- Standalone compositional static-ability parser (alias of `parseStaticAbilityLine`). -/
def parseNovelStaticAbilityLine (raw : String) (cardName : String := "") : Option (Array StaticAbility) :=
  parseStaticAbilityWith QuotedAbilityParsers.empty raw cardName

end Mtg.Engine.Parser
