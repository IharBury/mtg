import Mtg.Engine.Card.Parser.StaticTables
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.KeywordGrammar

/-!
# Stage-4c-ii Enchant, Cost-Modifier & Play-Rule Static Rules (`StaticPlayCostRules`)

Compositional parser for Aura Enchant restrictions, self spell cost reductions /
free casts, multi-spell/Eminence/not-from-hand cost modifiers & flash, and play
rules, importing `StaticTables` + `TargetGrammar` (off `CostGrammar`) and
compiling in parallel with `StaticBoardReplRules`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

private def parseEnchantStatic? (cleanSl : LowerSlice) : Option (Array StaticAbility) := Id.run do
  -- 1. Aura Enchant restrictions (CR 303.4a) — skip plain `"Enchant creature"` (default Aura target)
  if let some rest := cleanSl.dropPrefixLow? "enchant " then
    let rLow := lower rest
    if rLow == "creature" then return none
    if rLow == "zone" then return some #[.enchantRestriction { domain := .gameZone }]
    if rLow == "card in your hand" then
      return some #[.enchantRestriction { domain := .object .yourHand (.isKind .card) }]
    if rLow == "artifact or non-aura enchantment" then
      return some #[StaticAbility.enchantArtifactOrNonAuraEnchantment]
    if rLow == "creature you control" then
      return some #[StaticAbility.enchantCreatureYouControl]
    let restCore := ((dropPrefixCI? rest "a ").orElse fun _ => dropPrefixCI? rest "an ") |>.getD rest
    if let some slot := parseTargetSlot ("target " ++ restCore) then
      return some #[.enchantRestriction { slot with count := .exact 1 }]
    return none
  return none

private def parseSpellCostModStaticCore? (cleaned : String) (sl : LowerSlice) (cardName : String) :
    Option (Option (Array StaticAbility)) := Id.run do
  let selfLow := sl.low
  -- 2. Self spell cost reductions / free casts (CR 601.2f)
  if let some rest := sl.dropPrefixLow? "this spell costs {x} less to cast this way, where x is " then
    if let some v := parseValueExpr rest then
      return some (some #[.costModifier (some (.castPred (.flashbackPaid .this))) .thisSpell (.reduceGeneric v)])
    return some none
  if let some rest := sl.dropPrefixLow? "this spell costs {x} less to cast if " then
    if let some (condStr, valStr) := splitFirstCI? rest ", where x is " then
      match parseStaticCondition? condStr cardName, parseValueExpr valStr with
      | some cond, some v =>
        return some (some #[.costModifier (some cond) .thisSpell (.reduceGeneric v)])
      | _, _ => pure ()

  if let some rest := sl.dropPrefixLow? "this spell costs {x} less to cast, where x is " then
    let rLow := lower rest
    if rLow == "the total power of creatures you control with flying" then
      return some (some #[StaticAbility.costReductionEqualFlyingPower])
    if rLow == "the greatest number of artifacts an opponent controls" then
      return some (some #[StaticAbility.costReductionEqualOppArtifacts])
    if rLow == "the greatest power among creatures you control" then
      return some (some #[StaticAbility.costReductionGreatestPower])
    if rLow == "the greatest toughness among creatures you control" then
      return some (some #[StaticAbility.costReductionGreatestToughness])
    if let some v := parseValueExpr rest then
      return some (some #[.costModifier none .thisSpell (.reduceGeneric v)])
    return some none

  if sl.startsWithLow "this spell costs " && selfLow.contains " less to cast" then
    let costMod? : Option CostModification :=
      match splitFirstCI? cleaned " less to cast" with
      | some (lhsCost, _) =>
        match dropPrefixCI? lhsCost "this spell costs " with
        | some manaStr =>
          match parseManaCost? manaStr with
          | some mc =>
            if mc.symbols.any (fun | .generic _ => false | _ => true) then
              some (.reduceMana mc)
            else some (.reduceGeneric (.const (Int.ofNat mc.genericCount)))
          | none => (firstGenericBraceNat? cleaned).map fun k => .reduceGeneric (.const k)
        | none => (firstGenericBraceNat? cleaned).map fun k => .reduceGeneric (.const k)
      | none => (firstGenericBraceNat? cleaned).map fun k => .reduceGeneric (.const k)
    let some cm := costMod? | return some none
    let k : Nat := (firstGenericBraceNat? cleaned).getD 1
    if selfLow.contains "less to cast for each permanent sacrificed this way and " &&
        selfLow.contains "less to cast for each " then
      if let some (_, tailAnd) := splitFirstCI? cleaned "less to cast for each permanent sacrificed this way and " then
        if let some (_, otherPart) := splitFirstCI? tailAnd "less to cast for each " then
          if let some vOther := parseValueExpr ("for each " ++ otherPart) then
            let k2 := (firstGenericBraceNat? tailAnd).getD k
            let term1 := if k == 1 then ValueExpr.aggregate .count .one .costPaidObjects
              else .binary .mul (.const (Int.ofNat k)) (.aggregate .count .one .costPaidObjects)
            let term2 := if k2 == 1 then vOther
              else .binary .mul (.const (Int.ofNat k2)) vOther
            return some (some #[.costModifier none .thisSpell (.reduceGeneric (.binary .add term1 term2))])
    if let some (_, eachStr) := splitFirstCI? cleaned " less to cast for each " then
      if lower (cleanClause eachStr) == "permanent sacrificed this way" ||
          lower (cleanClause eachStr) == "creature sacrificed this way" then
        let cnt := ValueExpr.aggregate .count .one .costPaidObjects
        let amt := if k == 1 then cnt else ValueExpr.binary .mul (.const (Int.ofNat k)) cnt
        return some (some #[.costModifier none .thisSpell (.reduceGeneric amt)])
      if let some v := parseValueExpr ("for each " ++ eachStr) then
        let amt := if k == 1 then v else ValueExpr.binary .mul (.const (Int.ofNat k)) v
        return some (some #[.costModifier none .thisSpell (.reduceGeneric amt)])
      if let some np := parseNounPhrase eachStr then
        let cnt := ValueExpr.aggregate .count .one np.filter.toExpr
        let amt := if k == 1 then cnt else ValueExpr.binary .mul (.const (Int.ofNat k)) cnt
        return some (some #[.costModifier none .thisSpell (.reduceGeneric amt)])
      return some none
    let isPlainGeneric : Bool := match cm with | .reduceGeneric _ => true | _ => false
    if isPlainGeneric && selfLow.contains "targets" && selfLow.contains "dealt damage this turn" then
      return some (some #[StaticAbility.costReductionIfTargetDamaged k])
    if isPlainGeneric && selfLow.contains "targets" && selfLow.contains "attacking or tapped creature" then
      return some (some #[.costModifier (some (.exists (.filter (.target 0)
        (.all #[.hasType .creature, .any #[.combatRole .attacking, .tapped true]])))) .thisSpell cm])
    if isPlainGeneric && selfLow.contains "targets" && selfLow.contains "tapped creature" then
      return some (some #[StaticAbility.costReductionIfTargetTapped k])
    if isPlainGeneric && selfLow.contains "targets" && selfLow.contains "attacking nontoken" then
      return some (some #[StaticAbility.costReductionIfTargetAttackingNontoken k])
    if isPlainGeneric && selfLow.contains "targets" && selfLow.contains "attacking creature" then
      return some (some #[StaticAbility.costReductionIfTargetAttacking k])
    if isPlainGeneric && selfLow.contains "if a creature died this turn" then
      return some (some #[StaticAbility.costReductionIfCreatureDied k])
    if isPlainGeneric && selfLow.contains "if you've cast a noncreature spell this turn" then
      return some (some #[StaticAbility.costsLessIfCastNoncreature k])
    if let some (_, condStr) := (splitFirstCI? cleaned " less to cast if ").orElse
        (fun _ => splitFirstCI? cleaned " less to cast as long as ") then
      if let some tgtPredStr := dropPrefixCI? condStr "it targets " then
        if let some objTgtStr := (dropPrefixCI? tgtPredStr "a spell or ability that targets ").orElse
            (fun _ => dropPrefixCI? tgtPredStr "a spell or an ability that targets ") then
          if let some objNp := parseNounPhrase objTgtStr then
            let spPred : ObjectPred := .all #[
              .any #[.isKind .spell, .isKind .stackAbility],
              .targets (.object objNp.filter.toExpr)
            ]
            return some (some #[.costModifier (some (.exists (.filter (.target 0) spPred))) .thisSpell cm])
        if let some np := parseNounPhrase tgtPredStr then
          return some (some #[.costModifier (some (.exists (.filter (.target 0) np.filter.pred))) .thisSpell cm])
      if let some cond := parseStaticCondition? condStr cardName then
        return some (some #[.costModifier (some cond) .thisSpell cm])
      return some none
    if sl.endsWithLow " less to cast during your turn" then
      return some (some #[.costModifier (some .isYourTurn) .thisSpell cm])
    if sl.endsWithLow " less to cast" then
      return some (some #[.costModifier none .thisSpell cm])
    return some none

  if sl.low == "this spell costs {1} more to cast for each target beyond the first" then
    return some (some #[.costModifier none .thisSpell (.increaseGeneric (.binary .sub .targetCount (.const 1)))])
  if let some rest := sl.dropPrefixLow? "this spell costs " then
    if let some manaStr := dropSuffixCI? rest " more to cast for each target beyond the first" then
      if let some mc := parseManaCost? manaStr then
        return some (some #[.costModifier none .thisSpell (.increaseManaPerExtraTarget mc)])
    if let some (manaStr, condStr) := splitFirstCI? rest " more to cast if " then
      if let some k := firstGenericBraceNat? manaStr then
        let cm := CostModification.increaseGeneric (.const (Int.ofNat k))
        if let some tgtPredStr := dropPrefixCI? condStr "it targets " then
          if let some np := parseNounPhrase tgtPredStr then
            return some (some #[.costModifier (some (.exists (.filter (.target 0) np.filter.pred))) .thisSpell cm])
        if let some cond := parseStaticCondition? condStr cardName then
          return some (some #[.costModifier (some cond) .thisSpell cm])
    if let some manaStr := dropSuffixCI? rest " more to cast" then
      if let some k := firstGenericBraceNat? manaStr then
        return some (some #[.costModifier none .thisSpell (.increaseGeneric (.const (Int.ofNat k)))])

  if sl.low == "enchanted card costs {1} less to cast" ||
      sl.low == "attached to this permanent spells you cast cost {1} less to cast" then
    return some (some #[.costModifier none (.spells .you (.attachedTo .this)) (.reduceGeneric (.const 1))])
  if selfLow.contains "without paying its mana cost" && selfLow.contains "commander" then
    return some (some #[StaticAbility.freeCastIfControlCommander])

  -- 3. Multi-spell / Eminence / first-creature / not-from-hand / power-up cost modifiers & flash
  -- Primal Prayers: `"You may cast <pred> spells by paying <cost> rather than paying their mana costs. If you cast a spell this way, you may cast it as though it had flash."`
  if let some castRest0 := sl.dropPrefixLow? "you may cast " then
    let (castRest, asFlash) : String × Bool :=
      match (dropSuffixCI? castRest0 ". if you cast a spell this way, you may cast it as though it had flash").orElse
          (fun _ => dropSuffixCI? castRest0 ". if you cast a spell this way, you may cast it as though it had flash.") with
      | some pre => (pre, true)
      | none => (castRest0, false)
    if asFlash then
      if let some (spPart, byTail) := splitFirstCI? castRest " by paying " then
        if let some costStr := (dropSuffixCI? byTail " rather than paying their mana costs").orElse
            (fun _ => dropSuffixCI? byTail " rather than pay their mana costs") then
          if let some altCost := parseCostSpec ("pay " ++ costStr) then
            let pred? : Option ObjectPred :=
              let spLow := lower (cleanClause spPart)
              if spLow == "spells" || spLow == "a spell" then some .anyObject
              else (parseNounPhrase spPart).map fun np =>
                match np.filter.pred with
                | .isKind .spell => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                | other => other
            if let some pred := pred? then
              return some (some #[.costModifier none (.spells .you pred) (.alternativeCost altCost (asFlash := true))])
  if let some altRest := sl.dropPrefixLow? "you may " then
    if let some (costStr, spellTail) := splitFirstCI? altRest " rather than pay the mana cost for " then
      if let some spellPart := dropSuffixCI? spellTail " you cast" then
        if let some altCost := parseCostSpec costStr then
          let spLow := lower (cleanClause spellPart)
          let pred? : Option ObjectPred :=
            if spLow == "spells" || spLow == "a spell" then some .anyObject
            else if spLow == "permanent spells" || spLow == "a permanent spell" then some (.isKind .permanentCard)
            else
              let normSp := (dropSuffixCI? spellPart " spells").orElse (fun _ => dropSuffixCI? spellPart " spell") |>.getD spellPart
              (parseNounPhrase normSp).map fun np =>
                match np.filter.pred with
                | .isKind .spell => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                | other => other
          if let some pred := pred? then
            return some (some #[.costModifier none (.spells .you pred) (.alternativeCost altCost)])
  if sl.low == "you may pay {0} rather than pay the power-up cost of the first power-up ability you activate during each of your turns" then
    return some (some #[.costModifier none (.abilities .you (some .powerUp) { zones := .battlefield, pred := .anyObject } none (some 1) true) .alternativeFree])
  if sl.low == "you may pay {0} rather than pay the equip cost of the first equip ability you activate during each of your turns" then
    return some (some #[.costModifier none (.abilities .you (some (.equip none)) { zones := .battlefield, pred := .anyObject } none (some 1) true) .alternativeFree])
  if let some restAct := sl.dropPrefixLow? "the first activated ability you activate during your turn that targets " then
    if let some (tgtPart, costPart) := splitFirstCI? restAct " costs " then
      if (lower costPart).endsWith " less to activate" then
        if let (some np, some k) := (parseNounPhrase tgtPart, firstGenericBraceNat? costPart) then
          return some (some #[.costModifier none
            (.abilities .you none { zones := .battlefield, pred := .anyObject } (some np.filter.pred) (some 1) true)
            (.reduceGeneric (.const (Int.ofNat k)))])
  if let some restAct := sl.dropPrefixLow? "the first activated ability of " then
    if let some (srcPart, costPart) := splitFirstCI? restAct " you activate each turn costs " then
      if (lower costPart).endsWith " less to activate" then
        if let (some np, some k) := (parseNounPhrase srcPart, firstGenericBraceNat? costPart) then
          return some (some #[.costModifier none
            (.abilities .you none np.filter none (some 1) false)
            (.reduceGeneric (.const (Int.ofNat k)))])
  if let some restX := sl.dropPrefixLow? "the first spell you cast with {x} in its mana cost each turn costs " then
    if let some (_, afterWhere) := splitFirstCI? restX " less to cast, where x is " then
      if let some v := parseValueExpr afterWhere then
        return some (some #[.costModifier none (.spells .you (.isKind .hasXInManaCost) (nthEachTurn? := some 1)) (.reduceGeneric v)])
    if let some (amtPart, eachPart) := splitFirstCI? restX " less to cast for each " then
      let k := (firstGenericBraceNat? amtPart).getD 1
      let val? := (parseValueExpr ("the number of " ++ eachPart)).orElse
        (fun _ => (parseValueExpr ("for each " ++ eachPart)).orElse fun _ => parseValueExpr eachPart)
      if let some v := val? then
        let total := if k == 1 then v else .binary .mul (.const (Int.ofNat k)) v
        return some (some #[.costModifier none (.spells .you (.isKind .hasXInManaCost) (nthEachTurn? := some 1)) (.reduceGeneric total)])
  if let some restCost := sl.dropPrefixLow? "aura that targets enchanted or equipped permanent spells you cast cost " then
    if let some amtPart := dropSuffixCI? restCost " less to cast" then
      if let some k := firstGenericBraceNat? amtPart then
        return some (some #[.costModifier none (.spells .you (.all #[.hasSubtype (.literal .aura), .targets (.object .attachedHost)])) (.reduceGeneric (.const (Int.ofNat k)))])
  for (pfx, caster) in #[("spells you cast that target ", PlayerFilter.you), ("spells your opponents cast that target ", PlayerFilter.opponent)] do
    let prefMatch? : Option (Option ObjectPred × String) :=
      match sl.dropPrefixLow? pfx with
      | some r => some (none, r)
      | none =>
        match sl.splitFirstLow? (" " ++ pfx) false with
        | some (spHead, r) =>
          (parseNounPhrase (spHead ++ " spells")).map fun np =>
            let cleanP := match np.filter.pred with
              | .isKind .spell => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
              | other => other
            (some cleanP, r)
        | none => none
    if let some (spellPred?, restTgt) := prefMatch? then
      if let some (objPart, costPart) := splitFirstCI? restTgt " cost " then
        let (amtPart?, isMore) : Option String × Bool :=
          match dropSuffixCI? costPart " less to cast" with
          | some a => (some a, false)
          | none =>
            match dropSuffixCI? costPart " more to cast" with
            | some a => (some a, true)
            | none => (none, false)
        let parseTgtExpr (s : String) : Option ObjectOrPlayerExpr :=
          let objNorm := cleanClause (replaceCardNameOutsideQuotes s cardName "this permanent")
          if lower objNorm == "enchanted player" then some (.player .enchantedPlayer)
          else if isSelfObjectPhrase objNorm then some (.object .this)
          else if lower objNorm == "enchanted creature" || lower objNorm == "enchanted permanent" ||
              lower objNorm == "equipped creature" then some (.object .attachedHost)
          else (parseNounPhrase objNorm).map (fun np => .object np.filter.toExpr)
        let combinePred (tgtP : ObjectPred) : ObjectPred :=
          match spellPred? with
          | none | some .anyObject => tgtP
          | some sp => ObjectPred.andAll (rankObjectPreds #[sp, tgtP])
        if let some amtPart := amtPart? then
          if let (some tgtExpr, some k) := (parseTgtExpr objPart, firstGenericBraceNat? amtPart) then
            let cm := if isMore then CostModification.increaseGeneric (.const (Int.ofNat k)) else .reduceGeneric (.const (Int.ofNat k))
            return some (some #[.costModifier none (.spells caster (combinePred (.targets tgtExpr))) cm])
        else if let some lifeRest := dropPrefixCI? costPart "an additional " then
          if let some amtStr := dropSuffixCI? lifeRest " life to cast" then
            if let (some tgtExpr, some v) := (parseTgtExpr objPart, parseValueExpr amtStr) then
              return some (some #[.costModifier none (.spells caster (combinePred (.targets tgtExpr))) (.increaseLife v)])
  for (pfx, activator) in #[("abilities you activate that target ", PlayerFilter.you), ("abilities your opponents activate that target ", PlayerFilter.opponent)] do
    if let some restTgt := sl.dropPrefixLow? pfx then
      if let some (objPart, costPart) := splitFirstCI? restTgt " cost " then
        let (amtPart?, isMore) : Option String × Bool :=
          match dropSuffixCI? costPart " less to activate" with
          | some a => (some a, false)
          | none =>
            match dropSuffixCI? costPart " more to activate" with
            | some a => (some a, true)
            | none => (none, false)
        let parseTgtPred (s : String) : Option ObjectPred :=
          let objNorm := cleanClause (replaceCardNameOutsideQuotes s cardName "this permanent")
          if isSelfObjectPhrase objNorm then some (.sameAs .this)
          else (parseNounPhrase objNorm).map (·.filter.pred)
        if let some amtPart := amtPart? then
          if let (some tgtPred, some k) := (parseTgtPred objPart, firstGenericBraceNat? amtPart) then
            let cm := if isMore then CostModification.increaseGeneric (.const (Int.ofNat k)) else .reduceGeneric (.const (Int.ofNat k))
            return some (some #[.costModifier none (.abilities activator none { zones := .allZones, pred := .anyObject } (some tgtPred)) cm])
  if sl.startsWithLow "the first creature spell you cast each turn costs " then
    let some k := firstGenericBraceNat? cleaned | return some none
    if selfLow.contains "as though it had flash" then
      return some (some #[StaticAbility.firstCreatureCostsLess k, StaticAbility.firstCreatureHasFlash])
    else
      return some (some #[StaticAbility.firstCreatureCostsLess k])
  if sl.low == "the first spell each player casts during each of their turns may be cast without paying its mana cost" then
    return some (some #[.costModifier none (.spells .any .anyObject (nthEachTurn? := some 1) (duringYourTurnOnly := true)) .alternativeFree])
  for (ordPfx, nth) in #[("the first ", 1), ("the second ", 2), ("the third ", 3)] do
    if let some ordRest := sl.dropPrefixLow? ordPfx then
      if let some (spellTurnPart, costTail) := splitFirstCI? ordRest " costs " then
        let stSl := LowerSlice.of spellTurnPart
        let (spellPart?, yourTurn) : Option String × Bool :=
          if let some pre := stSl.dropSuffixLow? " you cast during each of your turns" then (some pre, true)
          else if let some pre := stSl.dropSuffixLow? " you cast each turn" then (some pre, false)
          else (none, false)
        if let some spellPart := spellPart? then
          let spellPartNorm :=
            if let some pre := dropSuffixCI? spellPart " spell" then
              if (lower pre).contains " with " then pre else spellPart
            else spellPart
          if let some (amtPart, eachPart) := splitFirstCI? costTail " less to cast for each " then
            let amtLow := lower (cleanClause amtPart)
            let col? : Option Color :=
              match amtLow with
              | "{w}" | "{w} (or {1})" => some .white
              | "{u}" | "{u} (or {1})" => some .blue
              | "{b}" | "{b} (or {1})" => some .black
              | "{r}" | "{r} (or {1})" => some .red
              | "{g}" | "{g} (or {1})" => some .green
              | _ => none
            let val? := (parseValueExpr ("for each " ++ eachPart)).orElse fun _ => parseValueExpr ("the number of " ++ eachPart)
            if let (some col, some v, some np) := (col?, val?, parseNounPhrase spellPartNorm) then
              let sp := match np.filter.pred with
                | .isKind .spell => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                | other => other
              return some (some #[.costModifier none (.spells .you sp (nthEachTurn? := some nth) (duringYourTurnOnly := yourTurn)) (.reduceColorOrGeneric col v)])
          if (lower costTail).contains " less to cast" then
            if let some k := firstGenericBraceNat? costTail then
              if let some np := parseNounPhrase spellPartNorm then
                let sp := match np.filter.pred with
                  | .isKind .spell => .anyObject
                  | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                  | other => other
                return some (some #[.costModifier none (.spells .you sp (nthEachTurn? := some nth) (duringYourTurnOnly := yourTurn)) (.reduceGeneric (.const (Int.ofNat k)))])
  if let some rest := sl.dropPrefixLow? "unlock costs you pay cost " then
    if let some amtStr := dropSuffixCI? rest " less" then
      if let some k := firstGenericBraceNat? amtStr then
        return some (some #[.costModifier none (.unlockDoors .you) (.reduceGeneric (.const (Int.ofNat k)))])
  if let some rest := sl.dropPrefixLow? "plotting cards from your hand costs " then
    if let some amtStr := dropSuffixCI? rest " less" then
      if let some k := firstGenericBraceNat? amtStr then
        return some (some #[.costModifier none (.plotFromHand .you) (.reduceGeneric (.const (Int.ofNat k)))])
  for pfx in #["this permanent's disguise cost is reduced by ", "this creature's disguise cost is reduced by ", "this cost is reduced by "] do
    if let some rest := sl.dropPrefixLow? pfx then
      if let some (amtStr, eachStr) := splitFirstCI? rest " for each " then
        if let some k := firstGenericBraceNat? amtStr then
          if let some v := parseValueExpr ("for each " ++ eachStr) then
            let scaled := if k == 1 then v else .binary .mul (.const (Int.ofNat k)) v
            return some (some #[.costModifier none .thisDisguise (.reduceGeneric scaled)])
      if let some valStr := dropPrefixCI? rest "{x}, where x is " then
        if let some v := parseValueExpr valStr then
          return some (some #[.costModifier none .thisDisguise (.reduceGeneric v)])
      if let some k := firstGenericBraceNat? rest then
        return some (some #[.costModifier none .thisDisguise (.reduceGeneric (.const (Int.ofNat k)))])
  if selfLow.contains "from anywhere other than your hand cost" then
    let some k := firstGenericBraceNat? cleaned | return some none
    return some (some #[StaticAbility.costReductionNotFromHand k])
  if let some restNoOwn := sl.dropPrefixLow? "spells you cast but don't own cost " then
    if let some amtStr := dropSuffixCI? restNoOwn " less to cast" then
      if let some k := firstGenericBraceNat? amtStr then
        return some (some #[.costModifier none (.spells .you (.not (.ownedBy .you))) (.reduceGeneric (.const (Int.ofNat k)))])
  if selfLow.contains " spells you cast cost " &&
      (selfLow.contains "command zone" || sl.startsWithLow "eminence") then
    let some k := firstGenericBraceNat? cleaned | return some none
    let afterSubAnchor? :=
      (splitFirstCI? cleaned "other ").map Prod.snd
      |>.orElse fun _ => (splitFirstCI? cleaned "on the battlefield, ").map Prod.snd
    if let some afterAnchor := afterSubAnchor? then
      if let some (subStr, _) := splitFirstCI? afterAnchor " spells you cast" then
        if let some sub := CardSubtype.ofOracle? subStr then
          return some (some #[StaticAbility.eminenceSubtypeSpellsCostLess sub k])

  return none

private def parseSpellCostModStatic? (cleaned : String) (sl : LowerSlice) (cardName : String) :
    Option (Option (Array StaticAbility)) := Id.run do
  -- Multi-sentence `"This spell costs ... It also costs ..."` (`Geistlight Snare`)
  if sl.startsWithLow "this spell costs " && sl.low.contains ". it also costs " then
    if let some (s1, s2Tail) := splitFirstCI? cleaned ". it also costs " then
      let s2 := "This spell costs " ++ s2Tail
      match parseSpellCostModStaticCore? s1 (LowerSlice.of s1) cardName,
            parseSpellCostModStaticCore? s2 (LowerSlice.of s2) cardName with
      | some (some a1), some (some a2) => return some (some (a1 ++ a2))
      | _, _ => pure ()
  return parseSpellCostModStaticCore? cleaned sl cardName

@[noinline] private def parseCastEscapeGraveyardPlayRule? (cleaned : String) (sl : LowerSlice)
    (cardName : String) : Option (Array StaticAbility) := Id.run do
  let selfLow := sl.low
  if sl.low == "players can't cast spells from graveyards or libraries" then
    return some #[.ruleModifying none (.player (.cantCastSpells .any .anyObject (fromZones := #[.graveyard, .library])))]
  if sl.low == "players can't cast noncreature spells from graveyards or exile" then
    return some #[.ruleModifying none (.player (.cantCastSpells .any (.not (.hasType .creature)) (fromZones := #[.graveyard, .exile])))]
  if let some maxLRest := sl.dropPrefixLow? "your life total can't be greater than " then
    if let some n := parseNatWord? maxLRest then
      return some #[.ruleModifying none (.player (.maxLifeTotal .you n))]
  if sl.low == "cast this spell only during your turn" then
    return some #[.ruleModifying none (.play (.castRestriction .isYourTurn))]
  if sl.low == "cast this spell only during an opponent's turn after their upkeep step" then
    return some #[.ruleModifying none (.play (.castRestriction (.all #[.not .isYourTurn, .afterStep .upkeep])))]
  if let some maxXRest := sl.dropPrefixLow? "x can't be greater than " then
    if let some v := parseValueExpr maxXRest then
      return some #[.ruleModifying none (.play (.maxXValue v))]
  if selfLow == "your opponents can't cast spells from anywhere other than their hands" ||
      selfLow == "each opponent can't cast spells from anywhere other than their hand" ||
      selfLow == "each opponent can't cast spells from anywhere other than their hands" then
    return some #[.ruleModifying none (.player (.cantCastSpells .opponent .anyObject (onlyOutsideZone? := some .hand)))]
  if selfLow == "you may cast the first creature spell you cast each turn as though it had flash" ||
      selfLow == "the first creature spell you cast each turn can be cast as though it had flash" then
    return some #[StaticAbility.firstCreatureHasFlash]
  if let some restCant := sl.dropPrefixLow? "your opponents can't cast " then
    let rNorm := cleanClause (replaceCardNameOutsideQuotes restCant cardName "this permanent")
    let rLow := lower rNorm
    if rLow == "spells" then
      return some #[.ruleModifying none (.player (.cantCastSpells .opponent .anyObject))]
    else if rLow == "spells during combat" then
      return some #[.ruleModifying (some (.duringPhase .combat)) (.player (.cantCastSpells .opponent .anyObject))]
    else if rLow == "spells with the same name as a card exiled with this permanent" ||
        rLow == "spells with the same name as a card exiled with this artifact" ||
        rLow == "spells with the same name as a card exiled with this creature" ||
        rLow == "spells with the same name as a card exiled with this" then
      return some #[.ruleModifying none (.player (.cantCastSpells .opponent (.shares .name (.linkedExile .this))))]
    else if let some np := parseNounPhrase rNorm then
      let sp : ObjectPred := match np.filter.pred with
        | .isKind .spell => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
        | other => other
      return some #[.ruleModifying none (.player (.cantCastSpells .opponent sp))]
  if let some whoStr := sl.dropSuffixLow? " can't cast spells" then
    if let some pf := parsePlayerFilter? whoStr then
      return some #[.ruleModifying none (.player (.cantCastSpells pf .anyObject))]
  if sl.startsWithLow "each " && selfLow.contains "you own that isn't on the battlefield has madness" then
    if let some (cardPart, afterMad) := splitFirstCI? cleaned " you own that isn't on the battlefield has madness" then
      let cBody := (dropPrefixCI? cardPart "each ").getD cardPart
      let pred : ObjectPred :=
        if lower cBody == "card" then .anyObject
        else match parseNounPhrase cBody with
          | some np => match np.filter.pred with
            | .isKind .card => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
            | other => other
          | none => .anyObject
      let madLow := lower (cleanClause afterMad)
      if madLow.contains "the madness cost is equal to its mana cost" || madLow.isEmpty then
        return some #[.ruleModifying none (.play (.grantMadness .you pred none))]
      else
        let costStr := ((dropPrefixCI? (cleanClause afterMad) "—").orElse fun _ =>
          dropPrefixCI? (cleanClause afterMad) "-").getD (cleanClause afterMad)
        if let some cs := parseCostSpec costStr then
          return some #[.ruleModifying none (.play (.grantMadness .you pred (some cs)))]
  if let some restCant := sl.dropPrefixLow? "you can't cast " then
    let rLow := lower restCant
    if rLow == "permanent spells" then
      return some #[.ruleModifying none (.player (.cantCastSpells .you (.isKind .permanentCard)))]
    if let some stem := dropSuffixCI? restCant " spells" then
      if let some np := parseNounPhrase (stem ++ " spells") then
        let sp : ObjectPred := match np.filter.pred with
          | .isKind .spell => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
          | other => other
        return some #[.ruleModifying none (.player (.cantCastSpells .you sp))]
  if sl.startsWithLow "each " && selfLow.contains "in your graveyard has escape" &&
      selfLow.contains "the escape cost is equal to the card's mana cost plus " then
    if let some (cardPart, afterEsc) := splitFirstCI? cleaned " in your graveyard has escape" then
      if let some (_, afterPlus) := splitFirstCI? afterEsc "the escape cost is equal to the card's mana cost plus " then
        let extraCost? : Option CostSpec := parseCostSpec afterPlus
        if let some extraCost := extraCost? then
          let cBody := (dropPrefixCI? cardPart "each ").getD cardPart
          let pred : ObjectPred :=
            if lower cBody == "card" then .anyObject
            else match parseNounPhrase cBody with
              | some np => match np.filter.pred with
                | .isKind .card => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
                | other => other
              | none => .anyObject
          return some #[.ruleModifying none (.play (.grantEscape .you pred extraCost))]
  if sl.startsWithLow "you may cast this spell as though it had flash. if you cast it any time a sorcery couldn't have been cast, " &&
      selfLow.contains "sacrifices it at the beginning of the next cleanup step" then
    return some #[.ruleModifying none (.play (.castAsThoughFlash .you .anyObject true none false none true))]
  if let some (_, condStr) := splitFirstCI? cleaned "you may cast this spell as though it had flash if " then
    if let some costClause := (dropSuffixCI? condStr " as an additional cost to cast it").orElse
        (fun _ => dropSuffixCI? condStr " more to cast it") then
      let costClause := (dropPrefixCI? costClause "you ").getD costClause
      if let some extraCost := parseCostSpec costClause then
        return some #[.ruleModifying none (.play (.castAsThoughFlash .you .anyObject true none false (some extraCost)))]
    if let some tgtPredStr := dropPrefixCI? condStr "it targets " then
      if let some np := parseNounPhrase tgtPredStr then
        return some #[.ruleModifying (some (.exists (.filter (.target 0) np.filter.pred))) (.play (.castAsThoughFlash .you .anyObject true none))]
    if let some cond := parseStaticCondition? condStr cardName then
      return some #[.ruleModifying (some cond) (.play (.castAsThoughFlash .you .anyObject true none))]
  if let some (_, byRest) := splitFirstCI? cleaned "you may cast this spell as though it had flash by " then
    if let some costClause := (dropSuffixCI? byRest " in addition to paying its other costs").orElse
        (fun _ => dropSuffixCI? byRest " as an additional cost to cast it") then
      let normCost :=
        if let some r := dropPrefixCI? costClause "tapping " then "tap " ++ r
        else if let some r := dropPrefixCI? costClause "sacrificing " then "sacrifice " ++ r
        else if let some r := dropPrefixCI? costClause "paying " then "pay " ++ r
        else if let some r := dropPrefixCI? costClause "discarding " then "discard " ++ r
        else if let some r := dropPrefixCI? costClause "exiling " then "exile " ++ r
        else costClause
      if let some extraCost := parseCostSpec normCost then
        return some #[.ruleModifying none (.play (.castAsThoughFlash .you .anyObject true none false (some extraCost)))]
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some condStr := dropSuffixCI? ifRest ", you may cast this spell as though it had flash" then
      if let some cond := parseStaticCondition? condStr cardName then
        return some #[.ruleModifying (some cond) (.play (.castAsThoughFlash .you .anyObject true none))]
  if let some condStr := (sl.dropPrefixLow? "this spell has flash as long as ").orElse
      (fun _ => (sl.dropPrefixLow? "this spell has flash if ").orElse
        (fun _ => (sl.dropPrefixLow? "this permanent has flash as long as ").orElse
          (fun _ => sl.dropPrefixLow? "this permanent has flash if "))) then
    if let some cond := parseStaticCondition? condStr cardName then
      return some #[.ruleModifying (some cond) (.play (.castAsThoughFlash .you .anyObject true none))]
  if selfLow == "the top card of your library has plot. the plot cost is equal to its mana cost" then
    return some #[.ruleModifying none (.play (.grantPlotTopOfLibrary .you))]
  if let some plotRest := sl.dropPrefixLow? "you may plot " then
    if let some (cardPart, zPart) := splitFirstCI? plotRest " from " then
      let z? : Option ZoneKind :=
        match lower (cleanClause zPart) with
        | "the top of your library" | "top of your library" => some .library
        | "your graveyard" => some .graveyard
        | "exile" => some .exile
        | "your hand" => some .hand
        | _ => none
      let pred? : Option ObjectPred :=
        let cl := lower (cleanClause cardPart)
        if cl == "cards" || cl == "a card" then some .anyObject
        else if cl == "nonland cards" || cl == "a nonland card" then some (.not (.hasType .land))
        else (parseNounPhrase cardPart).map fun np =>
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
      if let (some z, some pred) := (z?, pred?) then
        return some #[.ruleModifying none (.play (.mayPlotFrom .you z pred))]
  if let some rest := sl.dropPrefixLow? "as long as there are " then
    if let some (numStr, tail) :=
        splitFirstCI? rest " or more cards in your graveyard, you may cast the exiled card" then
      if let some n := parseNatWord? numStr then
        if n == 7 then
          return some #[StaticAbility.castExiledWithSevenInGraveyard]
        else
          return some #[.ruleModifying (some (StaticAbility.condGraveyardAtLeast n))
            (.play (.mayPlayFrom .you .exile .anyObject (linkedExile := true)
              (castAnyColorMana := (lower tail).contains "mana of any type")))]
  if selfLow == "you can't cast this spell during your first, second, or third turns of the game" ||
      selfLow == "you can't cast this permanent during your first, second, or third turns of the game" then
    return some #[.ruleModifying none (.play (.castRestriction (.any #[.not .isYourTurn, .cmp .gt (.playerMetric .turnsTakenThisGame .you) (.const 3)])))]
  if let some condStr := (sl.dropPrefixLow? "you can't cast this spell unless ").orElse
      (fun _ => (sl.dropPrefixLow? "you can't cast this permanent unless ").orElse
        (fun _ => sl.dropPrefixLow? "you can't cast this creature unless ")) then
    if let some cond := parseStaticCondition? condStr cardName then
      let cond :=
        match cond with
        | .cmp .ge (.playerMetric .graveyardSize .you) (.const n) =>
          StaticAbility.condOtherCardsInGraveyardAtLeast n.toNat
        | other => other
      return some #[.ruleModifying none (.play (.castRestriction cond))]
  if let some onlyRest := sl.dropPrefixLow? "cast this spell only " then
    let oSl := LowerSlice.of onlyRest
    if let some beforeRest := oSl.dropPrefixLow? "before " then
      match parseStepOrPhase? beforeRest with
      | some (.step st) =>
        return some #[.ruleModifying none (.play (.castRestriction (.beforeStep st)))]
      | _ => pure ()
    if let some duringRest := oSl.dropPrefixLow? "during " then
      if let some spStr := dropSuffixCI? duringRest " on your turn" then
        match parseStepOrPhase? spStr with
        | some (.step st) =>
          return some #[.ruleModifying none (.play (.castRestriction (.all #[.duringStep st, .isYourTurn])))]
        | some (.phase ph) =>
          return some #[.ruleModifying none (.play (.castRestriction (.all #[.duringPhase ph, .isYourTurn])))]
        | none => pure ()
      if let some spStr := dropSuffixCI? duringRest " on an opponent's turn" then
        match parseStepOrPhase? spStr with
        | some (.step st) =>
          return some #[.ruleModifying none (.play (.castRestriction (.all #[.duringStep st, .not .isYourTurn])))]
        | some (.phase ph) =>
          return some #[.ruleModifying none (.play (.castRestriction (.all #[.duringPhase ph, .not .isYourTurn])))]
        | none => pure ()
      match parseStepOrPhase? duringRest with
      | some (.step st) =>
        return some #[.ruleModifying none (.play (.castRestriction (.duringStep st)))]
      | some (.phase ph) =>
        return some #[.ruleModifying none (.play (.castRestriction (.duringPhase ph)))]
      | none => pure ()
    if let some cond := parseStaticCondition? onlyRest cardName then
      return some #[.ruleModifying none (.play (.castRestriction cond))]
  if let some flashRest := sl.dropPrefixLow? "any player may cast " then
    if lower (cleanClause flashRest) == "spells as though they had flash" then
      return some #[.ruleModifying none (.play (.castAsThoughFlash .any .anyObject false none false))]
    if let some spStr := dropSuffixCI? flashRest " spells as though they had flash" then
      let wc := cleanClause spStr
      let pred? : Option ObjectPred :=
        if let some sub := CardSubtype.ofOracle? wc then some (.hasSubtype (.literal sub))
        else if let some ty := CardType.ofOracle? (lower wc) then some (.hasType ty)
        else (parseNounPhrase (wc ++ " spells")).map fun np =>
          match np.filter.pred with
          | .isKind .spell => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
          | other => other
      if let some pred := pred? then
        return some #[.ruleModifying none (.play (.castAsThoughFlash .any pred false none false))]
  if let some loyRest := (sl.dropPrefixLow? "you may activate the loyalty abilities of ").orElse
      (fun _ => sl.dropPrefixLow? "you may activate loyalty abilities of ") then
    if let some scopeStr := (dropSuffixCI? loyRest " on any player's turn any time you could cast an instant").orElse
        (fun _ => dropSuffixCI? loyRest " any time you could cast an instant") then
      let scClean := (dropSuffixCI? scopeStr " you control").getD scopeStr
      let scClean := (dropSuffixCI? scClean " planeswalkers").getD scClean
      let pred : ObjectPred :=
        if lower (cleanClause scClean) == "planeswalkers" || scClean.trimAscii.isEmpty then .hasType .planeswalker
        else match CardSubtype.ofOracle? scClean with
          | some sub => .hasSubtype (.literal sub)
          | none => (parseNounPhrase scopeStr).map (·.filter.pred) |>.getD (.hasType .planeswalker)
      return some #[.ruleModifying none (.play (.activateLoyaltyAsInstant .you pred))]
    if let some scopeStr := dropSuffixCI? loyRest " twice each turn rather than only once" then
      let scopeNorm := cleanClause (replaceCardNameOutsideQuotes scopeStr cardName "this permanent")
      if isSelfObjectPhrase scopeNorm then
        return some #[.ruleModifying none (.player (.extraAbilityActivation .loyalty StaticAbility.scopeSelf 2 true))]
      if let some np := parseNounPhrase scopeStr then
        return some #[.ruleModifying none (.player (.extraAbilityActivation .loyalty np.filter 2 true))]
    if let some preOnly := dropSuffixCI? loyRest " times each turn rather than only once" then
      if let some (scopeStr, nWord) := splitLastCI? preOnly " " then
        match parseNounPhrase scopeStr, parseNatWord? nWord with
        | some np, some n =>
          return some #[.ruleModifying none (.player (.extraAbilityActivation .loyalty np.filter n true))]
        | _, _ => pure ()
  if let some flashRest := sl.dropPrefixLow? "you may cast " then
    if lower (cleanClause flashRest) == "spells as though they had flash" then
      return some #[.ruleModifying none (.play (.castAsThoughFlash .you .anyObject false none false))]
    if let some spStr := dropSuffixCI? flashRest " spells as though they had flash" then
      let parseFlashOne (w : String) : Option ObjectPred :=
        let wc := cleanClause ((dropSuffixCI? w " spells").getD ((dropSuffixCI? w " spell").getD w))
        if let some sub := CardSubtype.ofOracle? wc then some (.hasSubtype (.literal sub))
        else if let some ty := CardType.ofOracle? (lower wc) then some (.hasType ty)
        else (parseNounPhrase (wc ++ " spells")).map fun np =>
          match np.filter.pred with
          | .isKind .spell => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
          | other => other
      let pred? : Option ObjectPred :=
        if let some (lhs, rhs) := splitFirstCI? spStr " spells and " then
          match parseFlashOne lhs, parseFlashOne rhs with
          | some p1, some p2 => some (.any #[p1, p2])
          | _, _ => none
        else if let some (lhs, rhs) := splitFirstCI? spStr " or " then
          match parseFlashOne lhs, parseFlashOne rhs with
          | some p1, some p2 => some (.any #[p1, p2])
          | _, _ => none
        else parseFlashOne spStr
      if let some pred := pred? then
        return some #[.ruleModifying none (.play (.castAsThoughFlash .you pred false none false))]
    if let some spStr := dropSuffixCI? flashRest " spells without paying their mana costs" then
      let wc := cleanClause spStr
      let pred? : Option ObjectPred :=
        if let some sub := CardSubtype.ofOracle? wc then some (.hasSubtype (.literal sub))
        else if let some ty := CardType.ofOracle? (lower wc) then some (.hasType ty)
        else (parseNounPhrase (wc ++ " spells")).map fun np =>
          match np.filter.pred with
          | .isKind .spell => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
          | other => other
      if let some pred := pred? then
        return some #[.costModifier none (.spells .you pred) .alternativeFree]
    if lower flashRest == "spells without paying their mana costs" then
      return some #[.costModifier none (.spells .you .anyObject) .alternativeFree]
    if lower flashRest == "spells from your hand without paying their mana costs" then
      return some #[.ruleModifying none (.play (.mayPlayFrom .you .hand .anyObject (freeCast := true)))]
  if let some afterGy := (sl.dropPrefixLow? "you may cast this card from your graveyard by ").orElse
      (fun _ => sl.dropPrefixLow? "you may cast this permanent from your graveyard by ") then
    if let some payPart := dropPrefixCI? afterGy "paying " then
      if let some costStr := dropSuffixCI? payPart " rather than paying its mana cost" then
        if let some altCost := parseCostSpec costStr then
          return some #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false (altCost? := some altCost) (thisCardOnly := true)))]
    if let some costPart0 := dropSuffixCI? afterGy " in addition to paying its other costs" then
      let normGerund (p : String) : String :=
        (dropPrefixCI? p "discarding ").map ("discard " ++ ·)
        |>.orElse (fun _ => (dropPrefixCI? p "sacrificing ").map ("sacrifice " ++ ·))
        |>.orElse (fun _ => (dropPrefixCI? p "exiling ").map ("exile " ++ ·))
        |>.orElse (fun _ => (dropPrefixCI? p "removing ").map ("remove " ++ ·))
        |>.orElse (fun _ => (dropPrefixCI? p "paying ").map ("pay " ++ ·))
        |>.getD p
      let costPart :=
        let parts := (costPart0.splitOn " and ").map fun s => normGerund s.trimAscii.copy
        String.intercalate ", " parts
      if let some extraCost := parseCostSpec costPart then
        return some #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false (extraCost? := some extraCost)))]
  if selfLow == "you may cast this card from your graveyard, but not from anywhere else" ||
      selfLow == "you may cast this permanent from your graveyard, but not from anywhere else" then
    return some #[.ruleModifying none (.play (.castOnlyFromZone .graveyard))]
  if sl.startsWithLow "you may cast this card from your graveyard." ||
      sl.startsWithLow "you may cast this permanent from your graveyard." then
    if selfLow.contains "enters with a finality counter on it" then
      return some #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false (enterCounter? := some .finality)))]
  if let some restIf := (sl.dropPrefixLow? "you may cast this card from your graveyard if ").orElse
      (fun _ => sl.dropPrefixLow? "you may cast this permanent from your graveyard if ") then
    if let some (condStr, afterDot) := splitFirstCI? restIf "." then
      if let some cond := parseStaticCondition? condStr cardName then
        let aLow := lower (cleanClause afterDot)
        let enterCtr? : Option CounterKind :=
          if aLow.contains "+1/+1 counter" then some .plusOnePlusOne
          else if aLow.contains "finality counter" then some .finality
          else none
        if aLow.isEmpty || enterCtr?.isSome then
          return some #[.ruleModifying (some cond) (.play (.mayPlayFrom .you .graveyard (.sameAs .this) false
            (enterCounter? := enterCtr?) (thisCardOnly := true)))]
  if selfLow == "once during each of your turns, you may play a historic land or cast a historic permanent spell from your graveyard. if you do, it gains \"if this permanent would leave the battlefield, exile it instead of putting it anywhere else.\"" ||
      selfLow == "once during each of your turns, you may play a historic permanent card from your graveyard. if you do, it gains \"if this permanent would leave the battlefield, exile it instead of putting it anywhere else.\"" then
    return some #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.all #[ObjectPred.historic, .isKind .permanentCard]) true
      (onceEachTurn := true) (duringYourTurnOnly := true) (exileIfWouldLeaveBattlefield := true)))]
  if selfLow == "once each turn, you may play a historic land or cast a historic spell from the top of your library. when you do, create a food token" ||
      selfLow == "once each turn, you may play a historic card from the top of your library. when you do, create a food token" then
    return some #[.ruleModifying none (.play (.mayPlayFrom .you .library ObjectPred.historic true
      (onceEachTurn := true) (reflexiveCreateFood := true)))]
  -- `Ian Malcolm, Chaotician`: `"During each player's turn, that player may cast a spell from among the cards they don't own exiled with <self>, and mana of any type can be spent to cast it."`
  if let some restEach := sl.dropPrefixLow? "during each player's turn, that player may cast a spell from among the cards they don't own exiled with " then
    let (srcPart, anyTypeMana) : String × Bool :=
      match dropSuffixCI? restEach ", and mana of any type can be spent to cast it" with
      | some pre => (pre, true)
      | none => (restEach, false)
    if isSelfObjectPhrase srcPart then
      return some #[.ruleModifying none (.play (.mayPlayFrom .any .exile .anyObject false
        (linkedExile := true) (onceEachTurn := true) (duringYourTurnOnly := true)
        (castAnyTypeMana := anyTypeMana) (notOwnedByCaster := true)))]
  if let some castExRest := sl.dropPrefixLow? "you may cast " then
    if let some (spPart, afterEx) := splitFirstCI? castExRest " from among cards you own exiled with " then
      let afterExClean := (afterEx.splitOn ".").headD afterEx |>.trimAscii.copy
      if isSelfObjectPhrase afterExClean then
        let enterCtr? : Option CounterKind :=
          if selfLow.contains "enters with a finality counter on it" then some .finality
          else none
        let spPred? : Option ObjectPred :=
          (parseNounPhrase spPart).map fun np =>
            match np.filter.pred with
            | .isKind .spell | .isKind .card => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter fun x => x != .isKind .spell && x != .isKind .card)
            | other => other
        if let some spPred := spPred? then
          return some #[.ruleModifying none (.play (.mayPlayFrom .you .exile spPred false
            (linkedExile := true) (enterCounter? := enterCtr?) (zoneOwner? := some .you)))]
  if sl.startsWithLow "once during each of your turns, you may play a land from your graveyard or cast a permanent spell with mana value 3 or less from your graveyard." then
    if selfLow.contains "exile it and you gain 2 life" then
      let pred : ObjectPred := .any #[.hasType .land, .all #[.isKind .permanentCard, .stat .manaValue .le (.const 3) false]]
      return some #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard pred true (onceEachTurn := true) (grantDieExileGainLife? := some 2) (duringYourTurnOnly := true)))]
  if let some onceRest := (sl.dropPrefixLow? "once during each of your turns, you may ").orElse
      (fun _ => sl.dropPrefixLow? "once each turn, you may ") then
    let isYourTurnOnly := sl.startsWithLow "once during each of your turns, you may "
    let oSl := LowerSlice.of onceRest
    -- Pay life equal to mana value instead of mana cost (`Demon of Fate's Design`, `Cramped Vents // Access Maze`)
    if let some castLifeRest := oSl.dropPrefixLow? "cast " then
      if let some preBy := (dropSuffixCI? castLifeRest " by paying life equal to its mana value rather than paying its mana cost").orElse
          (fun _ => dropSuffixCI? castLifeRest " by paying life equal to its mana value rather than pay its mana cost") then
        let (spPart, fromZ?) : String × Option ZoneKind :=
          match splitFirstCI? preBy " from " with
          | some (sp, zStr) =>
            let zk? := match lower zStr with
              | "your hand" => some .hand
              | "your graveyard" => some .graveyard
              | "the top of your library" | "top of your library" => some .library
              | "exile" => some .exile
              | _ => none
            (sp, zk?)
          | none => (preBy, none)
        let spLow := lower (cleanClause spPart)
        let pred? : Option ObjectPred :=
          if spLow == "a spell" || spLow == "spells" then some .anyObject
          else if spLow == "a permanent spell" || spLow == "permanent spells" then some (.isKind .permanentCard)
          else (parseNounPhrase spPart).map fun np =>
            match np.filter.pred with
            | .isKind .spell | .isKind .card => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter fun x => x != .isKind .spell && x != .isKind .card)
            | other => other
        if let some pred := pred? then
          let payLifeAlt := CostModification.alternativeCost (CostSpec.ofItem (.payLife (.objectStat .manaValue .this)))
          return some #[.costModifier none (.spells .you pred (fromZone? := fromZ?) (duringYourTurnOnly := isYourTurnOnly) (onceEachTurn := true)) payLifeAlt]
    let (landsAllowed, playRest?) : Bool × Option String :=
      if let some r := oSl.dropPrefixLow? "play " then (true, some r)
      else if let some r := oSl.dropPrefixLow? "cast " then (false, some r)
      else (false, none)
    if let some playRest := playRest? then
      let enterCtr? : Option CounterKind :=
        if oSl.low.contains "enters with a finality counter on it" then some .finality
        else none
      let entersTapped : Bool :=
        oSl.low.contains "enters tapped"
      let firstSent := (playRest.splitOn ".").headD playRest |>.trimAscii.copy
      let parsePlayZone (zStr : String) : Option ZoneKind :=
        match lower zStr with
        | "the top of your library" | "top of your library" => some .library
        | "your graveyard" => some .graveyard
        | "your hand" => some .hand
        | "exile" => some .exile
        | "outside the game" => some .outside
        | _ => none
      let stripSpellCard (p : ObjectPred) : ObjectPred :=
        match p with
        | .isKind .spell | .isKind .card => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (fun x => x != .isKind .spell && x != .isKind .card))
        | other => other
      if let some (objPart, zonesPart0) := splitFirstCI? firstSent " from " then
        let (zonesPart1, extraCost?) : String × Option CostSpec :=
          match splitFirstCI? zonesPart0 " by " with
          | some (zp, byPart) =>
            match (dropSuffixCI? byPart " in addition to paying its other costs").orElse
                (fun _ => dropSuffixCI? byPart " in addition to paying their other costs") with
            | some costPart0 =>
              let costPart :=
                (dropPrefixCI? costPart0 "removing ").map ("remove " ++ ·)
                |>.orElse (fun _ => (dropPrefixCI? costPart0 "discarding ").map ("discard " ++ ·))
                |>.orElse (fun _ => (dropPrefixCI? costPart0 "sacrificing ").map ("sacrifice " ++ ·))
                |>.orElse (fun _ => (dropPrefixCI? costPart0 "exiling ").map ("exile " ++ ·))
                |>.orElse (fun _ => (dropPrefixCI? costPart0 "paying ").map ("pay " ++ ·))
                |>.getD costPart0
              match parseCostSpec costPart with
              | some ec => (zp, some ec)
              | none => (zonesPart0, none)
            | none => (zonesPart0, none)
          | none => (zonesPart0, none)
        let (zonesPart, isFree) :=
          match (dropSuffixCI? zonesPart1 " without paying its mana cost").orElse
              (fun _ => dropSuffixCI? zonesPart1 " without paying their mana costs") with
          | some zp => (zp, true)
          | none => (zonesPart1, false)
        let zpLow := lower zonesPart
        if let some gyAfter := dropPrefixCI? zonesPart "among cards in your graveyard " then
          if let some npGy := parseNounPhrase ("cards " ++ gyAfter) then
            let gyPred := stripSpellCard npGy.filter.pred
            if let some objNp := parseNounPhrase objPart then
              let objPred := stripSpellCard objNp.filter.pred
              let combined := ObjectPred.andAll (rankObjectPreds #[objPred, gyPred])
              return some #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard combined landsAllowed
                (freeCast := isFree) (onceEachTurn := true) (enterCounter? := enterCtr?)
                (extraCost? := extraCost?) (duringYourTurnOnly := isYourTurnOnly) (entersTapped := entersTapped)))]
        if zpLow.startsWith "among cards exiled with " || zpLow.startsWith "among cards you own exiled with " then
          let thisTurnOnly := zpLow.endsWith " this turn"
          let objPred? : Option ObjectPred :=
            if let some mvRest := dropPrefixCI? objPart "a spell with mana value less than or equal to " then
              (parseValueExpr mvRest).map fun v => .stat .manaValue .le v false
            else if let some mvRest := dropPrefixCI? objPart "a spell with mana value " then
              if let some vStr := dropSuffixCI? mvRest " or less" then
                (parseValueExpr vStr).map fun v => .stat .manaValue .le v false
              else none
            else (parseNounPhrase objPart).map fun np => stripSpellCard np.filter.pred
          if let some spPred := objPred? then
            return some #[.ruleModifying none (.play (.mayPlayFrom .you .exile spPred landsAllowed
              (linkedExile := true) (freeCast := isFree) (onceEachTurn := true)
              (enterCounter? := enterCtr?) (extraCost? := extraCost?) (exiledThisTurnOnly := thisTurnOnly)
              (duringYourTurnOnly := isYourTurnOnly)))]
        let (zonesPartNoMv, trailingMvPred?) : String × Option ObjectPred :=
          match splitFirstCI? zonesPart " with mana value " with
          | some (zp, mvStr) =>
            match parseCmpBound? mvStr with
            | some (op, v) => (zp, some (.stat .manaValue op v false))
            | none => (zonesPart, none)
          | none => (zonesPart, none)
        let (z1Str, z2Str?) :=
          match (splitFirstCI? zonesPartNoMv " or from ").orElse (fun _ => splitFirstCI? zonesPartNoMv " or ") with
          | some (a, b) => (a, some b)
          | none => (zonesPartNoMv, none)
        let objPred? : Option ObjectPred :=
          let ol := lower (cleanClause objPart)
          if ol == "a permanent spell" || ol == "permanent spells" then
            some (.isKind .permanentCard)
          else if let some mvRest := (dropPrefixCI? (cleanClause objPart) "a permanent spell with mana value ").orElse
              (fun _ => dropPrefixCI? (cleanClause objPart) "permanent spells with mana value ") then
            (parseCmpBound? mvRest).map fun (op, v) =>
              ObjectPred.andAll #[.isKind .permanentCard, .stat .manaValue op v false]
          else
            ((parseNounPhrase objPart).map fun np => stripSpellCard np.filter.pred).orElse fun _ =>
              match dropSuffixCI? (cleanClause objPart) " spell" with
              | some stem0 =>
                let stem1 := ((dropPrefixCI? stem0 "an ").orElse fun _ => dropPrefixCI? stem0 "a ") |>.getD stem0
                let (stem, inlineMvPred?) : String × Option ObjectPred :=
                  match splitFirstCI? stem1 " with mana value " with
                  | some (stNoMv, mvStr) =>
                    match parseCmpBound? mvStr with
                    | some (op, v) => (stNoMv, some (.stat .manaValue op v false))
                    | none => (stem1, none)
                  | none => (stem1, none)
                match splitFirstCI? stem " or " with
                | some (p1, p2) =>
                  match parseNounPhrase (p1 ++ " spell"), parseNounPhrase (p2 ++ " spell") with
                  | some np1, some np2 =>
                    let baseOr := ObjectPred.orAny #[stripSpellCard np1.filter.pred, stripSpellCard np2.filter.pred]
                    match inlineMvPred? with
                    | some mp => some (ObjectPred.andAll (rankObjectPreds #[baseOr, mp]))
                    | none => some baseOr
                  | _, _ => none
                | none => none
              | none => none
        match parsePlayZone z1Str, objPred? with
        | some z1, some spPred0 =>
          let spPred := match trailingMvPred? with
            | some mp => ObjectPred.andAll (rankObjectPreds #[spPred0, mp])
            | none => spPred0
          let z2? := z2Str?.bind parsePlayZone
          return some #[.ruleModifying none (.play (.mayPlayFrom .you z1 spPred landsAllowed
            (freeCast := isFree) (onceEachTurn := true) (secondZone? := z2?) (enterCounter? := enterCtr?)
            (extraCost? := extraCost?) (duringYourTurnOnly := isYourTurnOnly) (entersTapped := entersTapped)))]
        | _, _ => pure ()
  return none

@[noinline] private def parseRulebreakerStatic? (cleaned : String) (sl : LowerSlice) :
    Option (Array StaticAbility) := Id.run do
  let selfLow := sl.low
  -- Rulebreaker abilities (MBC)
  if let some rbRest := sl.dropPrefixLow? "a deck with this commander " then
    let rbSl := LowerSlice.of rbRest
    if rbSl.low == "has no maximum deck size" then
      return some #[.ruleModifying none (.play (.rulebreaker .noMaxDeckSize))]
    if rbSl.low == "can have any land cards" then
      return some #[.ruleModifying none (.play (.rulebreaker (.anyColorIdentity (.hasType .land) false)))]
    if let some canHave := rbSl.dropPrefixLow? "can have " then
      let (core0, anyBasic) :=
        match dropSuffixCI? canHave " and any basic land cards" with
        | some pre => (pre, true)
        | none => (canHave, false)
      if let some predStr0 := dropSuffixCI? core0 " of any color identity" then
        let pLow := lower predStr0
        let pred? : Option ObjectPred :=
          if pLow == "artifact creature and equipment cards" then
            some (.any #[.all #[.hasType .artifact, .hasType .creature], .hasSubtype (.literal .equipment)])
          else if let some mvStr := dropPrefixCI? predStr0 "creature cards with mana value " then
            match dropSuffixCI? mvStr " or greater" >>= parseNatWord? with
            | some n => some (.all #[.hasType .creature, .stat .manaValue .ge (.const (Int.ofNat n))])
            | none => none
          else if let some stem := dropSuffixCI? predStr0 " cards" then
            if let some sub := CardSubtype.ofOracle? stem then some (.hasSubtype (.literal sub))
            else if let some ty := CardType.ofOracle? stem then some (.hasType ty)
            else (parseNounPhrase predStr0).map (·.filter.pred)
          else (parseNounPhrase predStr0).map (·.filter.pred)
        if let some pred := pred? then
          return some #[.ruleModifying none (.play (.rulebreaker (.anyColorIdentity pred anyBasic)))]
  if selfLow == "if this permanent is your commander, choose a color before the game begins. this permanent is the chosen color" ||
      selfLow == "if this creature is your commander, choose a color before the game begins. this creature is the chosen color" then
    return some #[.ruleModifying none (.play (.rulebreaker .chooseCommanderColor))]
  if sl.startsWithLow "if " && selfLow.contains "is your commander, the color identity of " &&
      selfLow.contains "in your deck can include one color of your choice not in your commander's color identity" then
    if let some (_, afterOf) := splitFirstCI? cleaned "the color identity of " then
      if let some (predStr0, tail) := splitFirstCI? afterOf " in your deck can include" then
        let anyBasic := (lower tail).contains "any basic land cards"
        let pred? : Option ObjectPred :=
          if lower predStr0 == "instant and sorcery cards" then
            some (.any #[.hasType .instant, .hasType .sorcery])
          else (parseNounPhrase predStr0).map fun np =>
            match np.filter.pred with
            | .isKind .card => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
            | other => other
        if let some pred := pred? then
          return some #[.ruleModifying none (.play (.rulebreaker (.extraColorFor pred anyBasic)))]
  return none

@[noinline] private def parseSpellKeywordSpendWardPlayRule? (sl : LowerSlice) :
    Option (Array StaticAbility) := Id.run do
  let selfLow := sl.low
  -- First-spell keyword grant (`"The first [pred] spell you cast [during each of your turns | each turn] [that mana from a Treasure was spent to cast] has <kw>"`, Yume / Elda / Rain of Riches)
  if let some firstRest := sl.dropPrefixLow? "the first " then
    if let some (spellTurnPart0, kwStr) := splitFirstCI? firstRest " has " then
      if let some kw := parseKeywordAbility kwStr then
        let (spellTurnPart1, msp?) : String × Option ManaSpentPred :=
          if let some pre := dropSuffixCI? spellTurnPart0 " that mana from a treasure was spent to cast" then
            (pre, some .fromTreasure)
          else if let some pre := dropSuffixCI? spellTurnPart0 " that mana produced by this permanent was spent to cast" then
            (pre, some .fromSource)
          else (spellTurnPart0, none)
        let (spellTurnPart, trailingMvPred?) : String × Option ObjectPred :=
          match splitFirstCI? spellTurnPart1 " with mana value " with
          | some (pre, mvStr) =>
            match parseCmpBound? mvStr with
            | some (op, v) => (pre, some (.stat .manaValue op v false))
            | none => (spellTurnPart1, none)
          | none => (spellTurnPart1, none)
        let stSl := LowerSlice.of spellTurnPart
        let (spellPart?, yourTurn, notFromZ?) : Option String × Bool × Option ZoneKind :=
          if let some pre := stSl.dropSuffixLow? " you cast from anywhere other than your hand each turn" then (some pre, false, some .hand)
          else if let some pre := stSl.dropSuffixLow? " you cast from anywhere other than your hand during each of your turns" then (some pre, true, some .hand)
          else if let some pre := stSl.dropSuffixLow? " you cast during each of your turns" then (some pre, true, none)
          else if let some pre := stSl.dropSuffixLow? " you cast each turn" then (some pre, false, none)
          else (none, false, none)
        if let some spellPart := spellPart? then
          let spLow := lower spellPart
          let pred0? : Option ObjectPred :=
            if spLow == "spell" then some .anyObject
            else if let some stem := dropSuffixCI? spellPart " spell" then
              (parseNounPhrase ("a " ++ stem)).map fun np =>
                match np.filter.pred with
                | .isKind .spell => .anyObject
                | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
                | other => other
            else none
          let pred? : Option ObjectPred :=
            pred0?.map fun p0 =>
              match trailingMvPred? with
              | some mvP => if p0 == .anyObject then mvP else ObjectPred.andAll (rankObjectPreds #[p0, mvP])
              | none => p0
          if let some pred := pred? then
            return some #[.ruleModifying none (.play (.grantKeywordToSpells .you pred kw false (some 1) yourTurn msp? (notFromZone? := notFromZ?)))]

  -- As Foretold: `"Once each turn, you may pay {0} rather than pay the mana cost for a spell you cast with mana value X or less, where X is <val>."`
  if let some mvRest := sl.dropPrefixLow? "once each turn, you may pay {0} rather than pay the mana cost for a spell you cast with mana value " then
    if let some valStr := dropPrefixCI? mvRest "x or less, where x is " then
      if let some v := parseValueExpr valStr then
        return some #[.costModifier none (.spells .you (.stat .manaValue .le v false) (onceEachTurn := true)) .alternativeFree]
    if let some valStr := dropSuffixCI? mvRest " or less" then
      if let some v := parseValueExpr valStr then
        return some #[.costModifier none (.spells .you (.stat .manaValue .le v false) (onceEachTurn := true)) .alternativeFree]

  -- Dragon's Smile / Warped Space: `"Once [during each of your turns / each turn], you may pay {0} rather than pay the mana cost for a spell you cast from exile."`
  if selfLow == "once during each of your turns, you may pay {0} rather than pay the mana cost for a spell you cast from exile" then
    return some #[.costModifier none (.spells .you .anyObject none none #[.battlefield] (some .exile) true true) .alternativeFree]
  if selfLow == "once each turn, you may pay {0} rather than pay the mana cost for a spell you cast from exile" then
    return some #[.costModifier none (.spells .you .anyObject none none #[.battlefield] (some .exile) false true) .alternativeFree]

  -- Found Footage / Lumbering Laundry: `"You may look at face-down creatures your opponents control / you don't control any time."`
  if selfLow == "you may look at face-down creatures your opponents control any time" ||
      selfLow == "you may look at face-down creatures you don't control any time" then
    return some #[.ruleModifying none (.play (.lookAtOpponentsFaceDown .you))]

  -- Forge Anew: `"You may activate equip abilities any time you could cast an instant."`
  if selfLow == "you may activate equip abilities any time you could cast an instant" then
    return some #[.ruleModifying none (.play (.activateEquipAsInstant .you))]

  -- Darksteel Monolith: `"Once each turn, you may pay {0} rather than pay the mana cost for a colorless spell you cast from your hand."`
  if selfLow == "once each turn, you may pay {0} rather than pay the mana cost for a colorless spell you cast from your hand" then
    return some #[.costModifier none (.spells .you (.colorCount .eq 0) none none #[.battlefield] (some .hand) false true) .alternativeFree]

  -- Chromatic Orrery, Quicksilver Elemental, Sharkey & Vizier of the Menagerie: spend mana as any color/type.
  if selfLow == "mana of any type can be spent to activate this permanent's abilities" ||
      selfLow == "mana of any type can be spent to activate this creature's abilities" ||
      selfLow == "you may spend mana as though it were mana of any type to pay the activation costs of this permanent's abilities" ||
      selfLow == "you may spend mana as though it were mana of any type to pay the activation costs of this creature's abilities" then
    return some #[.ruleModifying none (.player (.spendManaAsAnyColor .you none true none true))]
  if selfLow == "you may spend mana as though it were mana of any color to pay the activation costs of this permanent's abilities" ||
      selfLow == "you may spend mana as though it were mana of any color to pay the activation costs of this creature's abilities" then
    return some #[.ruleModifying none (.player (.spendManaAsAnyColor .you none true))]
  if selfLow == "you may spend mana as though it were mana of any color" then
    return some #[.ruleModifying none (.player (.spendManaAsAnyColor .you none false))]
  if let some spTail := (sl.dropPrefixLow? "you can spend mana of any type to cast ").orElse
      (fun _ => sl.dropPrefixLow? "you may spend mana of any type to cast ") then
    if let some stem := dropSuffixCI? spTail " spells" then
      if let some np := parseNounPhrase (stem ++ " spells") then
        let sp : ObjectPred := match np.filter.pred with
          | .isKind .spell => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
          | other => other
        return some #[.ruleModifying none (.player (.spendManaAsAnyColor .you none false (some sp) true))]
  if let some abTail := sl.dropPrefixLow? "you may spend mana as though it were mana of any color to activate abilities of " then
    if let some np := parseNounPhrase abTail then
      return some #[.ruleModifying none (.player (.spendManaAsAnyColor .you none false none false (some np.filter.pred)))]
  if let some spTail := sl.dropPrefixLow? "you may spend mana as though it were mana of any color to cast " then
    if let some stem := dropSuffixCI? spTail " spells" then
      if let some np := parseNounPhrase (stem ++ " spells") then
        let sp : ObjectPred := match np.filter.pred with
          | .isKind .spell => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
          | other => other
        return some #[.ruleModifying none (.player (.spendManaAsAnyColor .you none false (some sp) false))]
  if let some rest := sl.dropPrefixLow? "you may spend " then
    if let some (colPart, tail) := splitFirstCI? rest " mana as though it were mana of any color" then
      if let some col := parseColorWord? colPart then
        let tLow := lower (cleanClause tail)
        if tLow.isEmpty then
          return some #[.ruleModifying none (.player (.spendManaAsAnyColor .you (some col) false))]
        if tLow.startsWith "to pay the activation costs of this " && tLow.endsWith "'s abilities" then
          return some #[.ruleModifying none (.player (.spendManaAsAnyColor .you (some col) true))]

  -- Ward of Bones: `"Each opponent who controls more <X> than you can't play lands / can't cast <X> spells[. The same is true for ...]"`
  if let some rest := sl.dropPrefixLow? "each opponent who controls more " then
    if let some (predStr, tail) := splitFirstCI? rest " than you can't " then
      if let some np := parseNounPhrase predStr then
        let tLow := lower (cleanClause tail)
        if tLow == "play lands" then
          return some #[.ruleModifying none (.player (.cantPlayLands { relation := .opponent, pred := .controlsMoreThan .you np.filter.pred }))]
        if let some (castPart, extraPart?) :=
            (match splitFirstCI? tail ". the same is true for " with
             | some (a, b) => some (a, some b)
             | none => some (tail, none)) then
          if let some spRaw := dropPrefixCI? (cleanClause castPart) "cast " then
            if let some stem := dropSuffixCI? spRaw " spells" then
              if let some ct := CardType.ofOracle? (lower stem) then
                let mkRule (ty : CardType) : StaticAbility :=
                  .ruleModifying none (.player (.cantCastSpells
                    { relation := .opponent, pred := .controlsMoreThan .you (.hasType ty) }
                    (.hasType ty)))
                let mut rules : Array StaticAbility := #[mkRule ct]
                if let some extra := extraPart? then
                  let extraParts := splitTopLevelList extra
                  for ep in extraParts do
                    if let some ect := CardType.ofOracle? (lower (cleanClause ep)) then
                      rules := rules.push (mkRule ect)
                return some rules

  -- CR 103.6 opening-hand action (CR 103.6a battlefield placement) with optional
  -- non-starting-player gate, enters-with counter, and hand-exile instruction (e.g. Gemstone Caverns).
  if let some afterHand := (sl.dropPrefixLow? "if this card is in your opening hand").orElse
      (fun _ => sl.dropPrefixLow? "if this permanent is in your opening hand") then
    let ahSl := LowerSlice.of afterHand
    let (notStarting, afterGate?) : Bool × Option String :=
      if let some r := ahSl.dropPrefixLow? "and you're not the starting player, you may begin the game with " then
        (true, some r)
      else if let some r := ahSl.dropPrefixLow? ", you may begin the game with " then
        (false, some r)
      else (false, none)
    if let some afterGate := afterGate? then
      let agSl := LowerSlice.of afterGate
      let (core0, exileHand) :=
        match agSl.dropSuffixLow? ". if you do, exile a card from your hand" with
        | some pre => (pre, true)
        | none => (afterGate, false)
      let c0Sl := LowerSlice.of core0
      let afterSelf? :=
        (c0Sl.dropPrefixLow? "it on the battlefield").orElse fun _ =>
        (c0Sl.dropPrefixLow? "this permanent on the battlefield").orElse fun _ =>
        c0Sl.dropPrefixLow? "this land on the battlefield"
      if let some tail := afterSelf? then
        let tTrim := tail.trimAscii.copy
        if tTrim.isEmpty then
          return some #[.ruleModifying none (.play (.mayBeginOnBattlefield notStarting none exileHand))]
        else if let some ctrPhrase := dropPrefixCI? tTrim "with " then
          if let some ctrCore := dropSuffixCI? ctrPhrase " on it" then
            let ws := (splitWords ctrCore).toList.map lower
            match CounterKind.matchPhrase ws with
            | some (1, k, consumed) =>
              if consumed == ws.length then
                return some #[.ruleModifying none (.play (.mayBeginOnBattlefield notStarting (some k) exileHand))]
            | _ => pure ()

  if sl.startsWithLow "during your main phase, each card in your graveyard has beam me up" then
    let mainCond : Condition := .all #[.isYourTurn, .any #[.duringPhase .precombatMain, .duringPhase .postcombatMain]]
    let exclSelf := selfLow.contains "can't be beamed up"
    return some #[.ruleModifying (some mainCond)
      (.play (.mayPlayFrom .you .graveyard .anyObject false (asBeamMeUp := true) (cantReturnSource := exclSelf)))]
  if let some (whoStr, playTail) := sl.splitFirstLow? " can't play " false then
    if let some (whatPart, zonePart) := splitFirstCI? playTail " from " then
      let z? : Option ZoneKind :=
        match lower (cleanClause zonePart) with
        | "graveyards" | "their graveyards" | "their graveyard" | "your graveyard" | "a graveyard" => some .graveyard
        | "exile" => some .exile
        | "hands" | "their hands" | "their hand" | "your hand" => some .hand
        | "libraries" | "their libraries" | "their library" | "your library" => some .library
        | _ => none
      let pred? : Option ObjectPred :=
        match lower (cleanClause whatPart) with
        | "cards" => some .anyObject
        | "land cards" | "lands" => some (.hasType .land)
        | _ =>
          match dropSuffixCI? whatPart " cards" with
          | some stem =>
            (parseNounPhrase (stem ++ " card")).map fun np =>
              match np.filter.pred with
              | .isKind .card => .anyObject
              | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
              | other => other
          | none => none
      if let (some pf, some z, some cardPred) := (parsePlayerFilter? whoStr, z?, pred?) then
        return some #[.ruleModifying none (.player (.cantPlayFromZone pf z cardPred))]
  if sl.endsWithLow " can be your commander" then
    return some #[StaticAbility.canBeCommander]
  if selfLow == "this spell can't be copied" then
    return some #[.ruleModifying none (.play (.spellCantBeCopied none))]
  if selfLow == "spells and abilities can't be countered" then
    return some #[.ruleModifying none (.play (.spellCantBeCountered (some .anyObject) true))]
  if selfLow == "spells you control can't be countered" then
    return some #[.ruleModifying none (.play (.spellCantBeCountered (some (.controlledBy .you))))]
  if let some withTail := sl.dropPrefixLow? "spells you control with " then
    if let some mvPart := dropSuffixCI? withTail " can't be countered" then
      if let some mvRest := dropPrefixCI? mvPart "mana value " then
        if let some (op, v) := parseCmpBound? mvRest then
          return some #[.ruleModifying none (.play (.spellCantBeCountered (some (.all #[.stat .manaValue op v, .controlledBy .you]))))]
  if let some preSpells := sl.dropSuffixLow? " spells you control can't be countered" then
    let pLow := lower (cleanClause preSpells)
    let pred? : Option ObjectPred :=
      if let some ty := CardType.ofOracle? pLow then some (.hasType ty)
      else if let some sub := CardSubtype.ofOracle? (cleanClause preSpells) then some (.hasSubtype (.literal sub))
      else (parseNounPhrase (preSpells ++ " spells")).map fun np =>
        match np.filter.pred with
        | .isKind .spell => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
        | other => other
    if let some sp := pred? then
      let fullPred := if sp == .anyObject then .controlledBy .you else .all #[sp, .controlledBy .you]
      return some #[.ruleModifying none (.play (.spellCantBeCountered (some fullPred)))]
  return none

@[noinline] private def parsePlayRuleStatic? (cleaned : String) (sl : LowerSlice) (cardName : String) :
    Option (Array StaticAbility) :=
  (parseCastEscapeGraveyardPlayRule? cleaned sl cardName).orElse fun _ =>
  (parseRulebreakerStatic? cleaned sl).orElse fun _ =>
  parseSpellKeywordSpendWardPlayRule? sl

/-- Parse Aura Enchant restrictions, spell cost modifiers, and play rules.
Returns `none` when no Enchant or spell-cost arm committed (caller may fall
through to board/replacement rules), `some none` on a committed rejection (caller
must abort with `none`), and `some (some sas)` on a match. -/
def parseStaticPlayCostRules (cleaned : String) (cleanSl : LowerSlice) (sl : LowerSlice)
    (cardName : String := "") : Option (Option (Array StaticAbility)) :=
  if cleanSl.startsWithLow "enchant " then
    some (parseEnchantStatic? cleanSl)
  else
    match parseSpellCostModStatic? cleaned sl cardName with
    | some res => some res
    | none => (parsePlayRuleStatic? cleaned sl cardName).map some

end Mtg.Engine.Parser
