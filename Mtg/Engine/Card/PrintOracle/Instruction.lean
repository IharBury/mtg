import Mtg.Engine.Card.PrintOracle.RuleHelpers

/-!
# `PrintOracle` Replacement & `Instruction` Printers

Focused per-family printers for `StaticReplacementSpec` and `Instruction`,
parameterized over `PrintOracleHooks` so this module compiles in parallel
with `PrintOracle.Abilities`.
-/

namespace Mtg.Engine
namespace PrintOracle

@[noinline] private def printReplSubject (ctx : PrintCtx) (targets : TargetSpec)
    (anaphor0 : Array Nat) (s : StaticSubject) : String :=
  match s with
  | .self => ctx.selfRef
  | .matching { pred := .sameAs (.target i), .. } => printObjRef ctx targets (.target i) anaphor0
  | .matching f => toOracleStr f { ctx with capitalize := false }

@[noinline] private def printReplEntersCounters (ctx : PrintCtx) (targets : TargetSpec)
    (anaphor0 : Array Nat) (isStatic : Bool) (s : StaticSubject) (k : CounterKind)
    (v : ValueExpr) (add : Bool) : String :=
  if isStatic then
    match s, k, v, add with
    | .self, .plusOnePlusOne, .chosenX, false => "This enters with X +1/+1 counters on it."
    | .self, .hope, .aggregate .count .one (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])), false =>
      "This enchantment enters with a hope counter on it for each creature you control."
    | .self, k, .const n, false => s!"This permanent enters with {k.countersPhrase n.toNat} on it."
    | .self, k, .playerMetric .life who, false =>
      let poss := if who == .you then "your" else s!"{toOracleStr who { ctx with capitalize := false }}'s"
      s!"This permanent enters with X {k.oracleName} counters on it, where X is {poss} life total."
    | .self, k, .manaSpent .this true false none false none, false =>
      s!"This permanent enters with {k.countersPhrase 1} on it for each color of mana spent to cast it."
    | .self, k, .binary .mul (.const n) (.binary .divFloor (.manaSpent .this false false none false (some (.literal c))) (.const 2)), false =>
      let sym := match c with | .white => "{W}{W}" | .blue => "{U}{U}" | .black => "{B}{B}" | .red => "{R}{R}" | .green => "{G}{G}"
      s!"This permanent enters with {k.countersPhrase n.toNat} on it for each {sym} spent to cast it."
    | .self, k, amt@(.binary ..), false =>
      s!"This permanent enters with a number of {k.oracleName} counters on it equal to {toOracleStr amt { ctx with capitalize := false }}."
    | .self, k, amt@(.aggregate .count .one (.inZones { zones := #[.hand], owner := .any } .isCard)), false =>
      s!"This permanent enters with a number of {k.oracleName} counters on it equal to {toOracleStr amt { ctx with capitalize := false }}."
    | .self, k, amt, add =>
      let ctrS := if add then s!"an additional {k.oracleName} counter" else k.countersPhrase 1
      s!"This permanent enters with {ctrS} on it for each {toOracleStr amt { ctx with capitalize := false }}."
    | .matching sc, .plusOnePlusOne, .objectStat .toughness .this, true =>
      let (subj, _) := renderScopeSubject ctx sc
      s!"{capitalizeAscii subj} enter with a number of additional +1/+1 counters on them equal to this creature's toughness."
    | .matching sc, .plusOnePlusOne, .objectStat .power .this, true =>
      let (subj, _) := renderScopeSubject ctx sc
      s!"{capitalizeAscii subj} enter with a number of additional +1/+1 counters on them equal to this creature's power."
    | .matching sc, k, .const 1, true =>
      let (subj, _) := renderScopeSubject ctx sc
      s!"{capitalizeAscii subj} enter with an additional {k.oracleName} counter on them."
    | .matching sc, k, .const n, true =>
      let (subj, _) := renderScopeSubject ctx sc
      s!"{capitalizeAscii subj} enter with {englishNumber n.toNat} additional {k.oracleName} counters on them."
    | .matching sc, k, .manaSpent .candidate false true none false none, true =>
      let (subj, _) := renderScopeSubject ctx sc
      s!"{capitalizeAscii subj} enter with an additional {k.oracleName} counter on them for each mana from an artifact source spent to cast them."
    | .matching sc, k, amt, add =>
      let (subj, _) := renderScopeSubject ctx sc
      let addS := if add then "additional " else ""
      s!"{capitalizeAscii subj} enter with {toOracleStr amt { ctx with capitalize := false }} {addS}{k.oracleName} counters on them."
  else
    let subjStr := printReplSubject ctx targets anaphor0
    let subj := match s with
      | .matching { zones := { zones := #[.battlefield], owner := .any }, pred := .sameAs .triggerSubject } => "that permanent"
      | _ => subjStr s
    let addS := if add then "additional " else ""
    match printCountInt v with
    | some n =>
      if add && n == 1 then s!"{subj} enters with an additional {k.oracleName} counter on it"
      else if add then s!"{subj} enters with {englishNumber n} additional {k.oracleName} counters on it"
      else s!"{subj} enters with {k.countersPhrase n} on it"
    | none =>
      if v == .chosenX then s!"{subj} enters with X {addS}{k.oracleName} counters on it"
      else s!"{subj} enters with X {addS}{k.oracleName} counters on it, where X is {printVal ctx v}"

@[noinline] private def printReplAsEntersMayCopy (h : PrintOracleHooks) (ctx : PrintCtx)
    (isStatic : Bool) (f : ObjectFilter) (dur : DurationExpr)
    (mods : Array CopyModification) (copyCounters : Bool)
    (enterCountersIf : Array (ObjectPred × CounterKind × ValueExpr))
    (exileCopied : Bool := false) (entersTapped : Bool := false)
    (modsOnlyIfEmbalmed : Bool := false) : String :=
  if isStatic then
    if dur == .untilEndOfTurn then
      let hasHaste := mods.any fun
        | .addKeywords ks => KeywordAbility.hasHaste ks
        | _ => false
      if hasHaste then
        "As this artifact enters, you may have it become a copy of any creature on the battlefield until end of turn, except it has haste."
      else
        "As this permanent enters, you may have it become a copy of any creature on the battlefield until end of turn."
    else
      let modParts := mods.toList.filterMap h.printCopyModPhrase?
      let excS :=
        if modParts.isEmpty then ""
        else if modsOnlyIfEmbalmed then
          s!", except if this creature was embalmed, {String.intercalate ", " modParts}"
        else s!", except {String.intercalate ", " modParts}"
      let ccS :=
        if copyCounters then
          " If you do, it enters with additional counters on it equal to the same number and kinds of counters the copied permanent has on it."
        else ""
      let ecIfS :=
        if enterCountersIf.isEmpty then ""
        else
          let parts := enterCountersIf.toList.map fun (p, k, v) =>
            if p == .anyObject then
              let cntAdd := match printCountInt v with
                | some 1 => s!"an additional {k.oracleName} counter"
                | some n => s!"{englishNumber n} additional {k.oracleName} counters"
                | none => s!"{printVal ctx v} additional {k.oracleName} counters"
              s!" It enters with {cntAdd} on it."
            else
              let cnt := match printCountInt v with | some n => k.countersPhrase n | none => s!"{printVal ctx v} {k.oracleName} counters"
              let pS := toOracleStr p { ctx with plural := false, capitalize := false }
              s!" If it's {indefinite pS} {pS}, it enters with {cnt} on it."
          String.join parts
      let exS := if exileCopied then " When you do, exile that card." else ""
      let verbS := if entersTapped then "enter tapped as a copy of" else "become a copy of"
      s!"As this permanent enters, you may have it {verbS} {toOracleStr f { ctx with plural := false, capitalize := false }}{excS}.{ccS}{ecIfS}{exS}"
  else
    let verbS := if entersTapped then "enter tapped as a copy of" else "enter as a copy of"
    s!"as {ctx.selfRef} enters, you may have it {verbS} {toOracleStr f { ctx with capitalize := false }}"

@[noinline] private def printReplEnters (h : PrintOracleHooks) (ctx : PrintCtx) (targets : TargetSpec)
    (spec : StaticReplacementSpec) (anaphor0 : Array Nat) (isStatic : Bool) : String :=
  let fin := finishRuleClause isStatic
  let subjStr := printReplSubject ctx targets anaphor0
  match spec with
  | .entersTapped s c? =>
    let condS := match c? with
      | none => ""
      | some c =>
        let cStr :=
          if c == Condition.isYourTurn then "it's your turn"
          else if isStatic then renderConditionClause ctx c
          else toOracleStr c { ctx with capitalize := false }
        s!" unless {cStr}"
    if isStatic then
      match s with
      | .self => fin s!"this permanent enters tapped{condS}"
      | .matching sc =>
        match sc.zones == .battlefield, sc.pred with
        | true, .all #[.any #[p1, p2], .controlledBy .opponent] =>
          let s1 := toOracleStr p1 { ctx with plural := true, capitalize := false }
          let s2 := toOracleStr p2 { ctx with plural := true, capitalize := false }
          fin s!"{s1} and {s2} your opponents control enter tapped{condS}"
        | _, _ => fin s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} enter tapped{condS}"
    else s!"{subjStr s} enters tapped{condS}"
  | .entersBackFaceUp s =>
    if isStatic then
      match s with
      | .self => fin "this permanent enters transformed"
      | .matching sc =>
        fin s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} enter transformed"
    else s!"{subjStr s} enters transformed"
  | .mayEnterTappedGetCounters k n =>
    fin s!"you may have {ctx.selfRef} enter tapped. If you do, you get {k.countersPhrase n}"
  | .entersTappedUnlessPay cs cond? =>
    let orCondS := match cond? with
      | some c =>
        let cStr := if isStatic then renderConditionClause ctx c else toOracleStr c { ctx with capitalize := false }
        s!" or {cStr}"
      | none => ""
    if isStatic then
      match cs.items.toList with
      | [.payLife (.const n)] =>
        if cond?.isSome then
          s!"As this land enters, you may pay {n.toNat} life. This land enters tapped unless you paid {n.toNat} life this way{orCondS}."
        else
          s!"As this land enters, you may pay {n.toNat} life. If you don't, it enters tapped."
      | [.behold sub _ _] =>
        if cond?.isSome then
          s!"As this land enters, you may behold {indefinite sub.englishName} {sub}. This land enters tapped unless you beheld {indefinite sub.englishName} {sub} this way{orCondS}."
        else
          s!"As this land enters, you may behold {indefinite sub.englishName} {sub}. If you don't, this land enters tapped."
      | [.reveal (.exact 1) pred] =>
        let noun := toOracleStr pred { ctx with plural := false, capitalize := false }
        if cond?.isSome then
          s!"As this land enters, you may reveal {indefinite noun} {noun} card from your hand. This land enters tapped unless you revealed {indefinite noun} {noun} card this way{orCondS}."
        else
          s!"As this land enters, you may reveal {indefinite noun} {noun} card from your hand. If you don't, this land enters tapped."
      | _ =>
        if cond?.isSome then
          s!"As this permanent enters, you may pay {cs.toNotation}. This permanent enters tapped unless you paid that cost{orCondS}."
        else
          s!"As this permanent enters, you may pay {cs.toNotation}. If you don't, it enters tapped."
    else s!"{ctx.selfRef} enters tapped unless you pay {cs.toNotation}{orCondS}"
  | .entersUntapped sc =>
    let scS := if isStatic then (renderScopeSubject ctx sc).1 else toOracleStr sc { ctx with plural := true, capitalize := false }
    fin s!"{scS} enter untapped"
  | .entersTappedAndAttacking sc =>
    if isStatic then
      let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
      fin s!"if {indefinite noun} {noun} would enter, instead it enters tapped and attacking"
    else s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} enter tapped and attacking"
  | .entersWithCounters s k v add =>
    printReplEntersCounters ctx targets anaphor0 isStatic s k v add
  | .entersWithChosenCounter opts =>
    let parts := opts.toList.map fun (k, v) =>
      match printCountInt v with
      | some n => k.countersPhrase n
      | none => s!"{printVal ctx v} {k.oracleName} counters"
    fin s!"{ctx.selfRef} enters with your choice of {orJoin parts} on it"
  | .asTurnedFaceUpWithCounters k v alsoEnters =>
    let whenS := if alsoEnters then s!"as {ctx.selfRef} enters or is turned face up" else s!"as {ctx.selfRef} is turned face up"
    match printCountInt v with
    | some n => fin s!"{whenS}, put {k.countersPhrase n} on it"
    | none => fin s!"{whenS}, put X {k.oracleName} counters on it, where X is {printVal ctx v}"
  | .entersWithDesignation tag =>
    if isStatic then
      match tag with
      | .prepared => "This creature enters prepared."
      | _ => s!"{capitalizeAscii ctx.selfRef} enters {printPermDesignationTag tag}."
    else s!"{ctx.selfRef} enters {printPermDesignationTag tag}"
  | .entersWithKeywords kws =>
    fin s!"{ctx.selfRef} enters with {KeywordAbility.joinedAnd kws}"
  | .asEntersChoosePtAndKeyword opts =>
    let parts := opts.toList.map fun (p, t, kw) =>
      s!"a {p}/{t} creature with {KeywordAbility.toOracleStr { capitalize := false } kw}"
    fin s!"as {ctx.selfRef} enters, it becomes your choice of {orJoin parts}"
  | .asEntersChoose (.cardTypeExcept excl true) =>
    if isStatic then s!"As {ctx.selfRef} enters, look at an opponent's hand, then choose a card type other than {excl.oracleWord}."
    else s!"as {ctx.selfRef} enters, look at an opponent's hand, then choose a card type other than {excl.oracleWord}"
  | .asEntersChoose (.anyCardName true) =>
    if isStatic then s!"As {ctx.selfRef} enters, look at an opponent's hand, then choose any card name."
    else s!"as {ctx.selfRef} enters, look at an opponent's hand, then choose any card name"
  | .asEntersChoose .payAnyLife =>
    if isStatic then s!"As {ctx.selfRef} enters, pay any amount of life."
    else s!"as {ctx.selfRef} enters, pay any amount of life"
  | .asEntersChoose kind =>
    let phrase := printAsEntersChoicePhrase kind
    if isStatic then s!"As {ctx.selfRef} enters, choose {phrase}."
    else s!"as {ctx.selfRef} enters, choose {phrase}"
  | .asTransformsChoose kind =>
    let phrase := printAsEntersChoicePhrase kind
    if isStatic then s!"As {ctx.selfRef} transforms into this face, choose {phrase}."
    else s!"as {ctx.selfRef} transforms into this face, choose {phrase}"
  | .asTransformsCreateEmblem emb =>
    let ensureDot (s : String) : String :=
      if s.isEmpty || s.endsWith "." || s.endsWith "\"" then s else s!"{s}."
    let parts : List String :=
      (emb.staticAbilities.toList.map fun ab =>
        match ab with
        | .ruleModifying cond? r => renderRuleMod ctx cond? r targets anaphor0
        | .replacement cond? spec => h.renderStaticReplacement ctx cond? spec targets anaphor0
        | ab => ensureDot (h.printStaticAbility { ctx with capitalize := true } ab)) ++
      (emb.triggeredAbilities.toList.map fun ab => ensureDot (h.printTriggeredAbility ab)) ++
      (emb.activatedAbilities.toList.map fun ab => ensureDot (h.printActivatedAbility { ctx with capitalize := true } ab))
    let bodyS := if parts.isEmpty then "" else s!" with \"{(String.intercalate " " parts).replace "\"" "'"}\""
    if isStatic then s!"As {ctx.selfRef} transforms into this face, you get an emblem{bodyS}."
    else s!"as {ctx.selfRef} transforms into this face, you get an emblem{bodyS}"
  | .asEntersExileTwoCopyAndCounters sc =>
    let scS := toOracleStr sc { ctx with plural := true, capitalize := false }
    s!"As {ctx.selfRef} enters, you may exile two {scS}. If you do, it enters as a copy of one of those cards with a number of additional +1/+1 counters on it equal to the power of the other card."
  | .asEntersMayCopy f dur mods copyCounters enterCountersIf exileCopied entersTapped embOnly =>
    printReplAsEntersMayCopy h ctx isStatic f dur mods copyCounters enterCountersIf exileCopied entersTapped embOnly
  | .entersTappedAndAttackingSameDefender =>
    if isStatic then "This creature enters tapped and attacking the same defender."
    else "enters tapped and attacking the same defender"
  | .entersRemovingAllCounters scope addKind mult =>
    let scS := toOracleStr scope { ctx with plural := true, capitalize := false }
    let multS :=
      if mult == 1 then "that many"
      else if mult == 2 then "twice that many"
      else s!"{timesPhrase mult} that many"
    fin s!"as {ctx.selfRef} enters, remove all counters from any number of {scS}. {capitalizeAscii ctx.selfRef} enters with {multS} {addKind.oracleName} counters on it"
  | .entersExilingCardsForCounters zones pred maxCards counterKind perCard _ =>
    let nounPl := toOracleStr (ObjectFilter.mk .battlefield pred) { ctx with plural := true, capitalize := false }
    let nounSg := toOracleStr (ObjectFilter.mk .battlefield pred) { ctx with plural := false, capitalize := false }
    let fromS :=
      if zones == .yourGraveyard then "from your graveyard"
      else s!"from {toOracleStr (ObjectFilter.mk zones .anyObject) { ctx with plural := true, capitalize := false }}"
    let maxS :=
      match maxCards with
      | .chosenX => "up to X"
      | .const n => s!"up to {englishNumber n.toNat}"
      | v => s!"up to {toOracleStr v { ctx with capitalize := false }}"
    let cntS := counterKind.countersPhrase perCard
    fin s!"as {ctx.selfRef} enters, exile {maxS} {nounPl} {fromS}. It enters with {cntS} on it for each {nounSg} exiled this way"
  | .entersWithEachCounterKindOf sc =>
    let scS := toOracleStr sc { ctx with plural := false, capitalize := false }
    fin s!"for each kind of counter on {ctx.selfRef}, each {scS} enters with a counter of that kind on it"
  | .asEntersDiscardForKeywordCounters pred kws =>
    let nounPl := toOracleStr (ObjectFilter.mk .battlefield pred) { ctx with plural := true, capitalize := false }
    match kws.toList with
    | [] => ""
    | k0 :: rest =>
      let base := s!"as {ctx.selfRef} enters, discard any number of {nounPl}. It enters with {k0.countersPhrase 1} on it if a card discarded this way has {k0.oracleName}"
      let tail :=
        match rest with
        | [] => ""
        | [a] => s!". The same is true for {a.oracleName}"
        | [a, b] => s!". The same is true for {a.oracleName} and {b.oracleName}"
        | _ =>
          match rest.reverse with
          | last :: revInit =>
            let initS := String.intercalate ", " (revInit.reverse.map CounterKind.oracleName)
            s!". The same is true for {initS}, and {last.oracleName}"
          | [] => ""
      fin (base ++ tail)
  | .entersWithAddedSubtypes sc subs counters? addTypes basePT? =>
    let subS := String.intercalate " " (subs.toList.map CardSubtype.englishName)
    match addTypes.toList, basePT?, counters? with
    | [.creature], some (p, t), none =>
      let scS := toOracleStr sc { ctx with plural := false, capitalize := false }
      fin s!"as {indefinite scS} {scS} enters, it becomes a {p}/{t} {subS} creature in addition to its other types"
    | _, _, some (k, v, add) =>
      let ctrS0 := printReplEntersCounters ctx targets anaphor0 isStatic (.matching sc) k v add
      let ctrS := if ctrS0.endsWith "." then (ctrS0.dropEnd 1).toString else ctrS0
      let poss := if isStatic then "their" else "its"
      let out := s!"{ctrS} and as {indefinite subS} {subS} in addition to {poss} other types"
      if isStatic then s!"{out}." else out
    | _, _, none =>
      let scS := toOracleStr sc { ctx with plural := false, capitalize := false }
      fin s!"each {scS} enters as {indefinite subS} {subS} in addition to its other types"
  | .asAttachedChoose kind =>
    fin s!"as {ctx.selfRef} becomes attached to a creature, choose {printAsEntersChoicePhrase kind}"
  | .asEntersMayBounceForCounters flt kind cnt =>
    let fltS := toOracleStr flt { ctx with plural := false, capitalize := false }
    let cntS := match printCountInt cnt with
      | some n => kind.countersPhrase n
      | none => s!"{printVal ctx cnt} {kind.oracleName} counters"
    fin s!"as {ctx.selfRef} enters, you may return {indefinite fltS} {fltS} to its owner's hand. If you do, {ctx.selfRef} enters with {cntS} on it"
  | _ => ""

private def printReplTokPred (ctx : PrintCtx) (p : ObjectPred) : String :=
  match p with
  | .all #[.named (.literal nm), .hasSubtype (.literal sub)] =>
    if sub == .zombie && nm == "Walker" then "Walker"
    else if sub == .role then
      match nm with
      | "Cursed" => "Cursed Role"
      | "Monster" => "Monster Role"
      | "Royal" => "Royal Role"
      | "Sorcerer" => "Sorcerer Role"
      | "Virtuous" => "Virtuous Role"
      | "Wicked" => "Wicked Role"
      | "Young Hero" => "Young Hero Role"
      | "Questing" => "Questing Role"
      | _ => toOracleStr p { ctx with plural := false, capitalize := false }
    else toOracleStr p { ctx with plural := false, capitalize := false }
  | _ => toOracleStr p { ctx with plural := false, capitalize := false }

@[noinline] private def printReplDeathTokensDraw (h : PrintOracleHooks) (ctx : PrintCtx) (targets : TargetSpec)
    (spec : StaticReplacementSpec) (anaphor0 : Array Nat) (isStatic : Bool) : String :=
  let fin := finishRuleClause isStatic
  match spec with
  | .exileInsteadOfDying sc bonus? gainLife bonusReflexive ctrlLosesLife =>
    let glS := if gainLife > 0 then s!" and you gain {gainLife} life" else ""
    let loseS := if ctrlLosesLife > 0 then s!" and that creature's controller loses {ctrlLosesLife} life" else ""
    if !isStatic && sc == { zones := .battlefield, pred := .sameAs (.target 0) } then
      let bS := match bonus? with | some tok => s!" and {h.printTokenCreatePhrase tok 1 false}" | none => ""
      let subj := if anaphor0.contains 0 then "that creature" else printSlotRef targets 0 "target creature"
      s!"if {subj} would die this turn, exile it instead{loseS}{glS}{bS}"
    else if isStatic then
      if sc == { zones := .battlefield, pred := .sameAs .this } && bonus?.isNone && gainLife == 0 && ctrlLosesLife == 0 then
        fin s!"if {ctx.selfRef} would die, exile it instead"
      else
      let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
      let bS := match bonus? with
        | some tok =>
          if bonusReflexive then s!". When you do, {h.printTokenCreatePhrase tok 1 false}"
          else s!" and {h.printTokenCreatePhrase tok 1 false}"
        | none => ""
      if gainLife > 0 || ctrlLosesLife > 0 then
        fin s!"if {indefinite noun} {noun} would die, instead exile it{loseS}{glS}{bS}"
      else if bonus?.isSome && !bonusReflexive then
        fin s!"if {indefinite noun} {noun} would die, instead exile that card{bS}"
      else
        fin s!"if {indefinite noun} {noun} would die, exile it instead{bS}"
    else
      let bS := match bonus? with | some tok => s!" and {h.printTokenCreatePhrase tok 1 false}" | none => ""
      s!"if {toOracleStr sc { ctx with capitalize := false }} would die, exile it instead{loseS}{glS}{bS}"
  | .saveFromDestroyRemoveCounters sc k =>
    let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
    let art := if !isStatic || noun.startsWith "another " then "" else s!"{indefinite noun} "
    fin s!"if {art}{noun} would be destroyed, instead remove all {k.oracleName} counters from it and all damage already dealt to it is healed"
  | .umbraArmor =>
    fin "if enchanted permanent would be destroyed, instead remove all damage marked on it and destroy this Aura"
  | .multiplyTokens who factor divFactor tokenPred? =>
    let scopeS :=
      if who == .any then ""
      else if who == .opponent then " under an opponent's control"
      else " under your control"
    let tokKindS :=
      match tokenPred? with
      | none => "tokens"
      | some p => s!"{printReplTokPred ctx p} tokens"
    if divFactor > 1 then
      let divS := if divFactor == 2 then "half" else s!"1/{divFactor}"
      if who == .opponent then
        fin s!"if an opponent would create one or more {tokKindS}, they create {divS} that many of those tokens instead, rounded down"
      else
        fin s!"if one or more {tokKindS} would be created{scopeS}, {divS} that many of those tokens, rounded down, are created instead"
    else
      let multS := timesPhrase factor
      fin s!"if one or more {tokKindS} would be created{scopeS}, {multS} that many of those tokens are created instead"
  | .multiplyTappedMana who factor sourcePred? =>
    let whoS := if who == .you then "you tap" else if who == .any then "a player taps" else s!"{toOracleStr who { ctx with capitalize := false }} taps"
    let multS := if isStatic then timesPhrase factor else s!"{factor} times"
    let permS := match sourcePred? with
      | none => "a permanent"
      | some sp =>
        let spS := toOracleStr sp { ctx with plural := false, capitalize := false }
        s!"{indefinite spS} {spS}"
    fin s!"if {whoS} {permS} for mana, it produces {multS} as much of that mana instead"
  | .replacePayLifeWithExileTop who =>
    if who == .you then
      fin "if you would pay life while your library has at least that many cards in it, exile that many cards from the top of your library instead"
    else
      let whoS := toOracleStr who { ctx with capitalize := false }
      fin s!"if {whoS} would pay life while their library has at least that many cards in it, they exile that many cards from the top of their library instead"
  | .extraTokenWith _ pred tok cnt perEvent =>
    let predS := printReplTokPred ctx pred
    if isStatic && pred == .hasSubtype (.literal .food) && tok == .predefined .treasure #[] && cnt == 1 && !perEvent then
      "If you would create a Food token, create a Treasure token in addition."
    else if isStatic && pred == .anyObject && cnt == 1 && !perEvent then
      fin s!"if one or more tokens would be created under your control, those tokens plus that many {h.printTokenPluralNoun tok} are created instead"
    else if isStatic && pred == .anyObject && cnt == 1 then
      fin s!"if you would create one or more tokens, instead create those tokens plus an additional {h.printTokenNoun tok}"
    else if isStatic && perEvent && cnt == 1 then
      fin s!"if one or more {predS} tokens would be created under your control, those tokens plus an additional {h.printTokenNoun tok} are created instead"
    else if isStatic then
      fin s!"if you would create {indefinite predS} {predS} token, {h.printTokenCreatePhrase tok cnt false} in addition"
    else
      s!"when creating {predS} tokens, also {h.printTokenCreatePhrase tok cnt false}"
  | .replaceTokens _ fromP repl opt ftet =>
    let ftPfx := if ftet then "the first time " else "if "
    let ftSfx := if ftet then " each turn" else ""
    let fromS := printReplTokPred ctx fromP
    if isStatic then
      let pS := if fromP == .anyObject then "" else s!"{fromS} "
      if opt then
        if ftet then
          fin s!"{ftPfx}you would create one or more {pS}tokens{ftSfx}, you may instead create that many {h.printTokenPluralNoun repl}"
        else
          fin s!"if you would create one or more {pS}tokens, you may create that many {h.printTokenPluralNoun repl} instead"
      else
        fin s!"{ftPfx}one or more {pS}tokens would be created under your control{ftSfx}, that many {h.printTokenPluralNoun repl} are created instead"
    else s!"replace {fromS} tokens with {h.printTokenNoun repl}"
  | .replaceTokensWithSet _ fromP repls =>
    let tokNames := repls.toList.map fun t =>
      match t with
      | .predefined p #[] => p.name
      | _ => h.printTokenNoun t
    let joined :=
      match tokNames with
      | [] => "token"
      | [a] => a
      | [a, b] => s!"{a}, or {b}"
      | xs =>
        match xs.reverse with
        | last :: revInit => s!"{String.intercalate ", " revInit.reverse}, or {last}"
        | [] => "token"
    let _ := fromP
    if isStatic then
      fin s!"if you would create a {joined} token, instead create one of each"
    else
      s!"replace {joined} tokens with one of each"
  | .extraDraw _ n exc onceEachTurn batchAdd =>
    if batchAdd > 0 then
      fin s!"if you would draw one or more cards, you draw that many cards plus {englishNumber batchAdd} instead"
    else
    let onceS := if onceEachTurn then " for the first time each turn" else ""
    if isStatic then
      if onceEachTurn && exc then
        s!"The first time you would draw a card each turn except the first card you draw during each of your draw steps, you draw {englishNumber n} cards instead."
      else if n == 2 && exc && !onceEachTurn then
        "If you would draw a card except the first one you draw in each of your draw steps, draw two cards instead."
      else fin s!"if you would draw a card{onceS}, draw {englishNumber n} cards instead"
    else s!"draw {n} cards instead{onceS}{if exc then " except first draw step" else ""}"
  | .redirectDraw fromW toW exc =>
    let fromS := if fromW == .opponent then "an opponent" else toOracleStr fromW { ctx with capitalize := false }
    let toS := if toW == .you then "you draw" else s!"{toOracleStr toW { ctx with capitalize := false }} draws"
    let excS := if exc then " except the first one they draw in each of their draw steps" else ""
    fin s!"if {fromS} would draw a card{excS}, instead that player skips that draw and {toS} a card"
  | .replaceMultiDraw fromW minC =>
    let fromS := if fromW == .opponent then "an opponent" else if fromW == .any then "a player" else toOracleStr fromW { ctx with capitalize := false }
    fin s!"if {fromS} would draw {englishNumber minC} or more cards, instead you and that player each draw a card"
  | .extraDrawOnConnive _ sc n =>
    if isStatic then
      "If a creature you control would connive, instead you draw a card, then that creature connives."
    else s!"when {toOracleStr sc { ctx with capitalize := false }} connives, draw {n} extra card(s)"
  | .exileOnLeaveStack =>
    if isStatic then "If this spell would leave the stack, exile it instead of putting it anywhere else."
    else "if this spell would leave the stack, exile it instead"
  | .exileSpellOnResolve sp wc? becomesPlotted ctrCnt grantSusp linkToSrc =>
    let spS := printObjRef ctx targets sp anaphor0
    let ctrS := match wc? with
      | some k => s!" with {k.countersPhrase ctrCnt} on it"
      | none => ""
    let linkS := if linkToSrc then s!" linked to {ctx.selfRef}" else ""
    let plotS := if becomesPlotted then ". If you do, it becomes plotted" else ""
    let suspS := if grantSusp then ". Then if the exiled card doesn't have suspend, it gains suspend" else ""
    fin s!"exile {spS}{ctrS}{linkS} instead of putting it into its owner's graveyard as it resolves{plotS}{suspS}"
  | .shuffleIntoLibraryInsteadOfGraveyard subj rev =>
    let subjS := if subj == .self then ctx.selfRef else printReplSubject ctx targets anaphor0 subj
    let revS := if rev then s!"reveal {subjS} and " else ""
    fin s!"if {subjS} would be put into a graveyard from anywhere, {revS}shuffle it into its owner's library instead"
  | .exileInsteadOfGraveyard owner incTok withCounter? cardPred notControlledByYou =>
    let whatS :=
      if cardPred != .anyObject then
        let noun := toOracleStr cardPred { ctx with plural := false, capitalize := false }
        s!"{indefinite noun} {noun} card"
      else if incTok then "a card or token" else "a card"
    let ctrlS := if notControlledByYou then " you didn't control" else ""
    let gyS :=
      if owner == .you then "your graveyard"
      else if owner == .any then "a graveyard"
      else s!"{toOracleStr owner { ctx with capitalize := false }}'s graveyard"
    let ctrS := match withCounter? with
      | some k => s!" with {k.countersPhrase 1} on it"
      | none => ""
    fin s!"if {whatS}{ctrlS} would be put into {gyS} from anywhere, exile it{ctrS} instead"
  | .exileSelfInsteadOfGraveyard =>
    fin s!"if {ctx.selfRef} would be put into a graveyard from anywhere, exile it instead"
  | .exileSelfIfWouldLeaveBattlefield =>
    fin "if this permanent would leave the battlefield, exile it instead of putting it anywhere else"
  | .discardSelfToBattlefieldIfOpponent wc? =>
    let ctrS := match wc? with
      | some (k, n) => s!" with {k.countersPhrase n} on it"
      | none => ""
    fin s!"if a spell or ability an opponent controls causes you to discard this card, put it onto the battlefield{ctrS} instead of putting it into your graveyard"
  | .discardToLibraryTop w eo opt =>
    let whoS := if w == .you then "you" else toOracleStr w { ctx with capitalize := false }
    let causeS := if eo then "an effect causes" else "a spell, ability, or cost causes"
    let mayS := if opt then "you may put" else "put"
    fin s!"if {causeS} {whoS} to discard a card, discard it, but {mayS} it on top of your library instead of into your graveyard"
  | .replaceDrawWithRevealUntil _ opt =>
    let mayS := if opt then "may instead" else "instead"
    let base := s!"if you would draw a card, you {mayS} choose land or nonland and reveal cards from the top of your library until you reveal a card of the chosen kind"
    if isStatic then
      s!"{capitalizeAscii base}. Put that card into your hand and put all other cards revealed this way on the bottom of your library in a random order."
    else base
  | .winOnEmptyLibraryDraw who =>
    if who == .you then
      fin "if you would draw a card while your library has no cards in it, you win the game instead"
    else
      let whoS := toOracleStr who { ctx with capitalize := false }
      fin s!"if {whoS} would draw a card while their library has no cards in it, they win the game instead"
  | .skipEmptyLibraryDraw who =>
    if who == .you then
      fin "if you would draw a card while your library has no cards in it, skip that draw instead"
    else
      let whoS := toOracleStr who { ctx with capitalize := false }
      fin s!"if {whoS} would draw a card while their library has no cards in it, they skip that draw instead"
  | .exileFoundWhileSearching who ctrlMayPlay anyColor =>
    let whoS := if who == .opponent then "an opponent" else toOracleStr who { ctx with capitalize := false }
    let playS :=
      if ctrlMayPlay && anyColor then
        ". You may play those cards for as long as they remain exiled, and you may spend mana as though it were mana of any color to cast them"
      else if ctrlMayPlay then
        ". You may play those cards for as long as they remain exiled"
      else ""
    fin s!"while {whoS} is searching their library, they exile each card they find{playS}"
  | .exileIfNotCast sc =>
    let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
    fin s!"if {indefinite noun} {noun} would enter the battlefield and it wasn't cast, exile it instead"
  | .replaceDraw who exc repl =>
    let whoS := if who == .opponent then "an opponent" else if who == .any then "a player" else toOracleStr who { ctx with capitalize := false }
    let excS := if exc then " except the first one they draw in each of their draw steps" else ""
    let replS := h.printInstructionWith { ctx with capitalize := false } targets repl anaphor0
    fin s!"if {whoS} would draw a card{excS}, instead {replS}"
  | .replaceTappedMana pred mt minAmt =>
    let srcS := if pred == .hasType .land then "a land" else s!"a {toOracleStr pred { ctx with plural := false, capitalize := false }}"
    let amtS := if minAmt ≤ 1 then "mana" else s!"{englishNumber minAmt} or more mana"
    fin s!"if {srcS} is tapped for {amtS}, it produces \{{mt.letter}} instead of any other type and amount"
  | .entersUnderChosenOpponentControl =>
    fin s!"{ctx.selfRef} enters under the control of an opponent of your choice"
  | .preventDamageFrom pred combatOnly gainLifeCtrl =>
    let dmgW := if combatOnly then "combat damage" else "damage"
    let srcS :=
      match pred with
      | .sameAs (.target i) => printObjRef ctx targets (.target i) anaphor0
      | _ => toOracleStr pred { ctx with plural := true, capitalize := false }
    let glS := if gainLifeCtrl then ". You gain life equal to the damage prevented this way" else ""
    fin s!"prevent all {dmgW} that would be dealt by {srcS}{glS}"
  | .preventDividedDamage slotIdx =>
    let amtS :=
      match targets.slots[slotIdx]?.bind (·.division?) with
      | some (_, amt) => printVal ctx amt
      | none => "5"
    let tgtS :=
      match targets.slots[slotIdx]? with
      | some s =>
        if s.count == CountRange.anyNumber then "any number of targets"
        else s.renderOracle { ctx with capitalize := false }
      | none => "any number of targets"
    fin s!"prevent the next {amtS} damage that would be dealt to {tgtS}, divided as you choose"
  | .asEntersChooseModular kws trigs sizes =>
    let kwS := String.intercalate ", " (kws.toList.map (KeywordAbility.toOracleStr { capitalize := false }))
    let trS := String.intercalate "; " (trigs.toList.map fun e => h.printEffect { ctx with capitalize := false } e)
    let szS := String.intercalate ", " (sizes.toList.map fun (p, t) => s!"{p}/{t}")
    fin s!"as {ctx.selfRef} enters, choose one of [{kwS}], one of [{trS}], and one of [{szS}]"
  | .replaceLifeLossWithLinkedShield who =>
    let whoS := if who == .you then "you" else toOracleStr who { ctx with capitalize := false }
    fin s!"if {whoS} would lose life, instead put a card exiled with {ctx.selfRef} into your hand. If you can't, sacrifice {ctx.selfRef}"
  | .replaceLoseGame who repl =>
    let whoS := if who == .you then "you" else toOracleStr who { ctx with capitalize := false }
    let replS := h.printInstructionWith { ctx with capitalize := false } targets repl anaphor0
    fin s!"if {whoS} would lose the game, instead {replS}"
  | .asEntersExileAsBackFace zs pred grantNb drawHand =>
    let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
    let zS := String.intercalate " or " (zs.toList.map fun | .hand => "your hand" | .graveyard => "your graveyard" | z => z.englishName)
    let nbS := if grantNb then " with nightbound" else ""
    let drS := if drawHand then ". If you exiled a card from your hand this way, draw a card" else ""
    fin s!"as {ctx.selfRef} enters, you may exile {indefinite pS} {pS} card from {zS} as its back face{nbS}{drS}"
  | .replaceCoinFlipWithD20 who =>
    let whoS := if who == .you then "you" else toOracleStr who { ctx with capitalize := false }
    fin s!"if {whoS} would flip a coin, you may roll a d20 instead"
  | .replaceD20WithCoinFlip who =>
    let whoS := if who == .you then "you" else toOracleStr who { ctx with capitalize := false }
    fin s!"if {whoS} would roll a d20, you may flip a coin instead"
  | .setSchemeMultiple n =>
    fin s!"the next time you would set a scheme in motion, set {englishNumber n} schemes in motion instead"
  | .replaceTokensWithChosenCreatureCopy _ exclSelf ftet dyt =>
    let ftPfx := if ftet then "the first time " else "if "
    let turnS := if dyt then " during each of your turns" else if ftet then " each turn" else ""
    let exclS := if exclSelf then s!" other than {ctx.selfRef}" else ""
    fin s!"{ftPfx}you would create one or more tokens{turnS}, you may instead choose a creature{exclS} and create that many tokens that are copies of that creature"
  | .extraSurveil who extra opt =>
    let whoS := if who == .you then "you" else toOracleStr who { ctx with capitalize := false }
    let mayS := if opt then "may " else ""
    let cardS := if extra == 1 then "card" else "cards"
    let survV := if who == .you then "surveil" else "surveils"
    fin s!"{whoS} {mayS}look at an additional {englishNumber extra} {cardS} each time {whoS} {survV}"
  | .replaceExploreDouble subj =>
    let subjS :=
      match subj with
      | .self => ctx.selfRef
      | .matching flt =>
        let s := toOracleStr flt { ctx with plural := false, capitalize := false }
        s!"{indefinite s} {s}"
    fin s!"if {subjS} would explore, instead it explores, then it explores again"
  | .replaceExploreScry subj scryCount =>
    let subjS :=
      match subj with
      | .self => ctx.selfRef
      | .matching flt =>
        let s := toOracleStr flt { ctx with plural := false, capitalize := false }
        s!"{indefinite s} {s}"
    fin s!"if {subjS} would explore, instead you scry {scryCount}, then that creature explores"
  | .asAttachedChooseCraftCard pred =>
    let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
    fin s!"as {ctx.selfRef} becomes attached to a creature, choose {indefinite pS} {pS} card used to craft {ctx.selfRef}"
  | .untapStepRemoveCounterInstead subj k =>
    let subjS :=
      match subj with
      | .self => if isStatic then "this creature" else ctx.selfRef
      | .matching flt => toOracleStr flt { ctx with plural := false, capitalize := false }
    fin s!"if {subjS} would untap during your untap step, remove {k.countersPhrase 1} from it instead. If you do, untap it"
  | .extraVillainousChoice who extra =>
    let whoS := if who == .opponent then "an opponent" else toOracleStr who { ctx with capitalize := false }
    let timesS := if extra == 1 then "an additional time" else s!"{englishNumber extra} additional times"
    fin s!"if {whoS} would face a villainous choice, they face that choice {timesS}"
  | .shuffleInsteadOfEnteringFromExile sc =>
    let noun := toOracleStr sc { ctx with plural := true, capitalize := false }
    fin s!"if one or more {noun} would enter from exile or after being cast from exile, their owners shuffle them into their libraries instead"
  | .planeswalkLookTopTwo who =>
    let whoS := if who == .you then "you" else toOracleStr who { ctx with capitalize := false }
    fin s!"if {whoS} would planeswalk, instead look at the top two cards of your planar deck, put one on the bottom of your planar deck and the other on top, then planeswalk"
  | .planeswalkBecomesChaos =>
    fin "if a player would planeswalk as a result of rolling the planar die, chaos ensues instead"
  | .rollPlanarDieExtraIgnore who =>
    let whoS := if who == .you then "you" else toOracleStr who { ctx with capitalize := false }
    fin s!"if {whoS} would roll one or more planar dice, instead roll that many planar dice plus one and ignore one"
  | _ => ""

@[noinline] private def printReplPreventDamage (ctx : PrintCtx) (targets : TargetSpec)
    (anaphor0 : Array Nat) (isStatic : Bool) (s : StaticSubject)
    (amt? : Option ValueExpr) (srcPred? : Option ObjectPred) (combatOnly : Bool)
    (allBut? : Option Nat) (putCtr? : Option CounterKind) (dealBack : Bool)
    (toPermEff : Bool := false) (remCtr? : Option CounterKind := none)
    (noncombatOnly : Bool := false)
    (giveEachPlayerCtr? : Option CounterKind := none)
    (unconditionalRemoveCounter : Bool := false) : String :=
  let fin := finishRuleClause isStatic
  let subjStr := printReplSubject ctx targets anaphor0
  let dmgW := if combatOnly then "combat damage" else if noncombatOnly then "noncombat damage" else "damage"
  if let some rk := remCtr? then
    let subj := match s with
      | .self => if isStatic then "this creature" else subjStr s
      | .matching sc => if isStatic then toOracleStr sc { ctx with plural := false, capitalize := false } else subjStr s
    if unconditionalRemoveCounter && giveEachPlayerCtr?.isNone then
      fin s!"if {dmgW} would be dealt to {subj}, prevent that damage. Remove {rk.countersPhrase 1} from {subj}"
    else
    match giveEachPlayerCtr? with
    | some gk =>
      fin s!"if {dmgW} would be dealt to {subj} while it has {indefinite rk.oracleName} {rk.oracleName} counter on it, prevent that damage, remove that many {rk.oracleName} counters from it, then give each player {indefinite gk.oracleName} {gk.oracleName} counter for each {rk.oracleName} counter removed this way"
    | none =>
      fin s!"if {dmgW} would be dealt to {subj} while it has {indefinite rk.oracleName} {rk.oracleName} counter on it, prevent that damage and remove {indefinite rk.oracleName} {rk.oracleName} counter from it"
  else
  let byS := match srcPred? with
    | some p => s!" by {toOracleStr p { ctx with plural := true, capitalize := false }}"
    | none => ""
  let ctrS := match putCtr? with
    | some k => s!". If damage is prevented this way, put that many {k.oracleName} counters on it"
    | none => ""
  let backS := if dealBack then ". If damage from a creature source is prevented this way, this spell deals that much damage to that creature. If damage from a noncreature source is prevented this way, this spell deals that much damage to the source's controller" else ""
  match allBut?, amt?, putCtr? with
  | none, none, some k =>
    if isStatic && !combatOnly && srcPred?.isNone then
      let subj := match s with
        | .self => "this creature"
        | .matching sc =>
          if sc == StaticAbility.scopeEquippedCreature then "equipped creature"
          else if sc == StaticAbility.scopeFortifiedLand then "fortified land"
          else if sc == StaticAbility.scopeEnchantedCreature then "enchanted creature"
          else toOracleStr sc { ctx with plural := false, capitalize := false }
      fin s!"if {subj} would be dealt damage, prevent that damage and put that many {k.oracleName} counters on it"
    else if isStatic then
      match s with
      | .self => fin s!"prevent all {dmgW} that would be dealt to this{byS}{ctrS}{backS}"
      | .matching sc => fin s!"prevent all {dmgW} that would be dealt to {toOracleStr sc { ctx with plural := true, capitalize := false }}{byS}{ctrS}{backS}"
    else if toPermEff && !combatOnly && srcPred?.isNone then
      s!"if damage would be dealt to {subjStr s} this turn, prevent that damage and put that many {k.oracleName} counters on it"
    else if combatOnly then
      s!"prevent all combat damage that would be dealt to {subjStr s}{byS}{ctrS}{backS}"
    else s!"prevent all damage that would be dealt by {subjStr s}{byS}{ctrS}{backS}"
  | some k, _, _ =>
    let subj := match s with
      | .self => if isStatic then "this" else subjStr s
      | .matching sc => if isStatic then toOracleStr sc { ctx with plural := true, capitalize := false } else subjStr s
    fin s!"prevent all but {k} of the {dmgW} that would be dealt to {subj}{byS}{ctrS}{backS}"
  | none, none, none =>
    if isStatic then
      match s with
      | .self => fin s!"prevent all {dmgW} that would be dealt to this{byS}{ctrS}{backS}"
      | .matching sc => fin s!"prevent all {dmgW} that would be dealt to {toOracleStr sc { ctx with plural := true, capitalize := false }}{byS}{ctrS}{backS}"
    else if combatOnly then
      s!"prevent all combat damage that would be dealt to {subjStr s}{byS}{ctrS}{backS}"
    else if dealBack then
      s!"prevent all damage that would be dealt to {subjStr s}{byS}{ctrS}{backS}"
    else if toPermEff then
      match s with
      | .self => s!"prevent all damage that would be dealt to {ctx.selfRef}{byS}{ctrS}{backS}"
      | .matching sc =>
        match sc.pred with
        | .sameAs _ => s!"prevent all damage that would be dealt to {subjStr s}{byS}{ctrS}{backS}"
        | _ => s!"prevent all damage that would be dealt to {toOracleStr sc { ctx with plural := true, capitalize := false }}{byS}{ctrS}{backS}"
    else s!"prevent all damage that would be dealt by {subjStr s}{byS}{ctrS}{backS}"
  | none, some amt, _ =>
    if isStatic then
      match s with
      | .self =>
        if srcPred?.isNone && !combatOnly && putCtr?.isNone && !dealBack then
          fin s!"if a source would deal damage to this creature, prevent {toOracleStr amt { ctx with capitalize := false }} of that damage"
        else
          fin s!"prevent {toOracleStr amt { ctx with capitalize := false }} of the {dmgW} that would be dealt to this{byS}{ctrS}{backS}"
      | .matching sc => fin s!"prevent {toOracleStr amt { ctx with capitalize := false }} of the {dmgW} that would be dealt to {toOracleStr sc { ctx with plural := true, capitalize := false }}{byS}{ctrS}{backS}"
    else s!"prevent the next {printVal ctx amt} {dmgW} that would be dealt to {subjStr s}{byS}{ctrS}{backS}"

@[noinline] private def printReplPreventDamageToPlayer (ctx : PrintCtx) (isStatic : Bool)
    (w : PlayerFilter) (amt? : Option ValueExpr) (combatOnly : Bool)
    (srcPred? : Option ObjectPred) (allBut? : Option Nat) (dealBack : Bool)
    (putSrcCtr? : Option CounterKind)
    (nextTimeOnly : Bool := false) (dealBackToController : Bool := false)
    (millEachOpponent : Bool := false) (noncombatOnly : Bool := false) : String :=
  let fin := finishRuleClause isStatic
  if nextTimeOnly && dealBackToController && w == .you && !combatOnly && !noncombatOnly && amt?.isNone && allBut?.isNone && putSrcCtr?.isNone then
    fin "the next time a source of your choice would deal damage to you this turn, prevent that damage. If damage is prevented this way, this spell deals that much damage to that source's controller"
  else
  let dmgW := if combatOnly then "combat damage" else if noncombatOnly then "noncombat damage" else "damage"
  let wS := if w == .you then "you" else toOracleStr w { ctx with capitalize := false }
  let srcCtrS := match putSrcCtr? with
    | some k => s!" and put {k.countersPhrase 1} on {ctx.selfRef}"
    | none => ""
  let millS := if millEachOpponent then " and each opponent mills that many cards" else ""
  let backS := if dealBack then ". If damage from a creature source is prevented this way, this spell deals that much damage to that creature. If damage from a noncreature source is prevented this way, this spell deals that much damage to the source's controller" else ""
  let srcPfx := match srcPred? with
    | some (.controlledBy { relation := .opponent, pred := .any }) =>
      s!"if a source an opponent controls would deal {dmgW} to {wS}, "
    | some (.controlledBy { relation := .you, pred := .any }) =>
      s!"if a source you control would deal {dmgW} to {wS}, "
    | some p => s!"if {indefinite (toOracleStr p { ctx with plural := false, capitalize := false })} {toOracleStr p { ctx with plural := false, capitalize := false }} would deal {dmgW} to {wS}, "
    | none =>
      if putSrcCtr?.isSome || millEachOpponent then s!"if a source would deal {dmgW} to {wS}, " else ""
  match allBut?, amt? with
  | some k, _ =>
    if srcPfx.isEmpty then fin s!"prevent all but {k} of the {dmgW} that would be dealt to {wS}{srcCtrS}{millS}{backS}"
    else fin s!"{srcPfx}prevent all but {k} of that damage{srcCtrS}{millS}{backS}"
  | none, none =>
    if srcPfx.isEmpty then fin s!"prevent all {dmgW} that would be dealt to {wS}{srcCtrS}{millS}{backS}"
    else fin s!"{srcPfx}prevent that damage{srcCtrS}{millS}{backS}"
  | none, some amt =>
    if srcPfx.isEmpty then fin s!"prevent the next {printVal ctx amt} {dmgW} that would be dealt to {wS}{srcCtrS}{millS}{backS}"
    else fin s!"{srcPfx}prevent {printVal ctx amt} of that damage{srcCtrS}{millS}{backS}"

@[noinline] private def printReplModifyDamage (ctx : PrintCtx) (isStatic : Bool)
    (sc : ObjectFilter) (noncombat : Bool) (rec : RecipientFilter)
    (mult : Nat) (add : ValueExpr) (minAmt? : Option ValueExpr := none)
    (combatOnly : Bool := false) : String :=
  if let some minV := minAmt? then
    let dmg := if combatOnly then "combat damage" else if noncombat then "noncombat damage" else "damage"
    let srcS :=
      match sc.pred with
      | .all #[.hasColor (.literal c), .controlledBy { relation := .you, pred := .any }] =>
        s!"{indefinite c.englishName} {c.englishName} source you control"
      | .all #[.any #[.hasColor (.literal c), .hasType t], .controlledBy { relation := .you, pred := .any }] =>
        if sc.zones == ZoneSetSpec.allZones then s!"{indefinite c.englishName} {c.englishName} or {t.oracleWord} source you control"
        else s!"{indefinite c.englishName} {c.englishName} or {t.oracleWord} permanent you control"
      | .controlledBy { relation := .you, pred := .any } => "a source you control"
      | _ =>
        let s := toOracleStr sc { ctx with plural := false, capitalize := false }
        s!"{indefinite s} {s}"
    let recS :=
      match rec with
      | .any => ""
      | .player pf => s!" to {toOracleStr pf { ctx with capitalize := false }}"
      | .object f =>
        let s := toOracleStr f { ctx with plural := false, capitalize := false }
        s!" to {indefinite s} {s}"
      | .playerOrObject pf f =>
        let ps := toOracleStr pf { ctx with capitalize := false }
        let fs := toOracleStr f { ctx with plural := false, capitalize := false }
        s!" to {ps} or {indefinite fs} {fs}"
      | .ownerOfSource => " to its owner"
    let minS := toOracleStr minV { ctx with capitalize := false }
    finishRuleClause isStatic s!"if {srcS} would deal an amount of {dmg} less than {minS}{recS}, that source deals damage equal to {minS} instead"
  else if isStatic then
    match sc, noncombat, combatOnly, rec, mult, add with
    | sc, false, false, .any, 2, .const 0 =>
      if sc == StaticAbility.scopeEquippedCreature then "Double all damage equipped creature would deal."
      else if sc.zones == .allZones && sc.pred == .all #[.hasType .creature, .controlledBy .you] then
        "Double all damage that creature sources you control would deal."
      else if sc.zones == .allZones &&
          (sc.pred == .all #[.hasSubtype .chosenOnSource, .controlledBy .you] ||
           sc.pred == .all #[.controlledBy .you, .hasSubtype .chosenOnSource]) then
        "Double all damage that sources you control of the chosen type would deal."
      else if sc.zones == .allZones && sc.pred == .controlledBy .you then
        "If a source you control would deal damage to a permanent or player, it deals double that damage to that permanent or player instead."
      else if sc.zones == .allZones &&
          (sc.pred == .all #[.controlledBy .you, .statParity .manaValue .odd] ||
           sc.pred == .all #[.statParity .manaValue .odd, .controlledBy .you]) then
        "If a source you control with an odd mana value would deal damage to a permanent or player, it deals double that damage to that permanent or player instead."
      else if sc.zones == .allZones &&
          (sc.pred == .all #[.controlledBy .you, .statParity .manaValue .even] ||
           sc.pred == .all #[.statParity .manaValue .even, .controlledBy .you]) then
        "If a source you control with an even mana value would deal damage to a permanent or player, it deals double that damage to that permanent or player instead."
      else if sc.zones == .allZones && sc.pred == .anyObject then
        "If a source would deal damage to a permanent or player, it deals double that damage instead."
      else s!"Double all damage {toOracleStr sc { ctx with plural := false, capitalize := false }} would deal."
    | _, true, false, .playerOrObject { relation := .opponent, pred := .any } _, 1, .const 1 =>
      "If a source you control would deal noncombat damage to an opponent or a permanent an opponent controls, it deals that much damage plus 1 instead."
    | _, true, false, .playerOrObject { relation := .opponent, pred := .any } _, 1, .objectStat .power .this =>
      "If a source you control would deal noncombat damage to an opponent or a permanent an opponent controls, instead it deals that much damage plus X, where X is this creature's power."
    | sc, nc, co, rec, mult, add =>
      let dmg := if co then "combat damage" else if nc then "noncombat damage" else "damage"
      let srcS :=
        if sc == StaticAbility.scopeEnchantedCreature then "enchanted creature"
        else if sc == StaticAbility.scopeEquippedCreature then "equipped creature"
        else match sc.pred with
        | .all #[.hasColor (.literal c), .controlledBy { relation := .you, pred := .any }] =>
          s!"{indefinite c.englishName} {c.englishName} source you control"
        | .all #[.any #[.hasColor (.literal c), .hasType t], .controlledBy { relation := .you, pred := .any }] =>
          if sc.zones == ZoneSetSpec.allZones then s!"{indefinite c.englishName} {c.englishName} or {t.oracleWord} source you control"
          else s!"{indefinite c.englishName} {c.englishName} or {t.oracleWord} permanent you control"
        | .all #[.otherThan .this, .controlledBy { relation := .you, pred := .any }] =>
          if sc.zones == ZoneSetSpec.allZones then "another source you control"
          else "another permanent you control"
        | .all #[.not (.hasType .creature), .controlledBy { relation := .you, pred := .any }] =>
          if sc.zones == ZoneSetSpec.allZones then "a noncreature source you control"
          else "a noncreature permanent you control"
        | .controlledBy { relation := .you, pred := .any } => "a source you control"
        | .anyObject | .isKind .damageSource =>
          if sc.zones == ZoneSetSpec.allZones then "a source"
          else
            let s := toOracleStr sc { ctx with plural := false, capitalize := false }
            s!"{indefinite s} {s}"
        | _ =>
          let s := toOracleStr sc { ctx with plural := false, capitalize := false }
          s!"{indefinite s} {s}"
      let recS :=
        match rec with
        | .any => ""
        | .player pf => s!" to {toOracleStr pf { ctx with capitalize := false }}"
        | .object f =>
          if f == StaticAbility.scopeSelf then s!" to {ctx.selfRef}"
          else
            let s := toOracleStr f { ctx with plural := false, capitalize := false }
            s!" to {indefinite s} {s}"
        | .playerOrObject pf f =>
          let ps := toOracleStr pf { ctx with capitalize := false }
          let fs := toOracleStr f { ctx with plural := false, capitalize := false }
          s!" to {ps} or {indefinite fs} {fs}"
        | .ownerOfSource => " to its owner"
      if mult > 1 then s!"If {srcS} would deal {dmg}{recS}, it deals {timesPhrase mult} that much damage instead."
      else s!"If {srcS} would deal {dmg}{recS}, it deals that much damage plus {toOracleStr add { ctx with capitalize := false }} instead."
  else
    let dmg := if combatOnly then "combat damage" else if noncombat then "noncombat damage" else "damage"
    let srcS :=
      match sc.pred with
      | .all #[.hasColor (.literal c), .controlledBy { relation := .you, pred := .any }] =>
        s!"{indefinite c.englishName} {c.englishName} source you control"
      | .all #[.any #[.hasColor (.literal c), .hasType t], .controlledBy { relation := .you, pred := .any }] =>
        if sc.zones == ZoneSetSpec.allZones then s!"{indefinite c.englishName} {c.englishName} or {t.oracleWord} source you control"
        else s!"{indefinite c.englishName} {c.englishName} or {t.oracleWord} permanent you control"
      | .all #[.otherThan .this, .controlledBy { relation := .you, pred := .any }] =>
        if sc.zones == ZoneSetSpec.allZones then "another source you control"
        else "another permanent you control"
      | .controlledBy { relation := .you, pred := .any } => "a source you control"
      | .anyObject | .isKind .damageSource =>
        if sc.zones == ZoneSetSpec.allZones then "a source"
        else
          let s := toOracleStr sc { ctx with plural := false, capitalize := false }
          s!"{indefinite s} {s}"
      | _ =>
        let s := toOracleStr sc { ctx with plural := false, capitalize := false }
        s!"{indefinite s} {s}"
    let recS :=
      match rec with
      | .any => ""
      | .player pf => s!" to {toOracleStr pf { ctx with capitalize := false }}"
      | .object f =>
        if f == StaticAbility.scopeSelf then s!" to {ctx.selfRef}"
        else
          let s := toOracleStr f { ctx with plural := false, capitalize := false }
          s!" to {indefinite s} {s}"
      | .playerOrObject pf f =>
        let ps := toOracleStr pf { ctx with capitalize := false }
        let fs := toOracleStr f { ctx with plural := false, capitalize := false }
        s!" to {ps} or {indefinite fs} {fs}"
      | .ownerOfSource => " to its owner"
    if mult > 1 then s!"if {srcS} would deal {dmg}{recS}, it deals {timesPhrase mult} that much damage instead"
    else s!"if {srcS} would deal {dmg}{recS}, it deals that much damage plus {toOracleStr add { ctx with capitalize := false }} instead"

@[noinline] private def printReplDamage (h : PrintOracleHooks) (ctx : PrintCtx) (targets : TargetSpec)
    (spec : StaticReplacementSpec) (anaphor0 : Array Nat) (isStatic : Bool) : String :=
  let fin := finishRuleClause isStatic
  match spec with
  | .preventDamage s amt? srcPred? combatOnly allBut? putCtr? dealBack toPermEff remCtr? noncombatOnly giveEachPlayerCtr? uncondRem =>
    printReplPreventDamage ctx targets anaphor0 isStatic s amt? srcPred? combatOnly allBut? putCtr? dealBack toPermEff remCtr? noncombatOnly giveEachPlayerCtr? uncondRem
  | .preventDamageToPlayer w amt? combatOnly srcPred? allBut? dealBack putSrcCtr? nextTimeOnly dealBackToController millEachOpponent noncombatOnly =>
    printReplPreventDamageToPlayer ctx isStatic w amt? combatOnly srcPred? allBut? dealBack putSrcCtr? nextTimeOnly dealBackToController millEachOpponent noncombatOnly
  | .preventDamageToPlayerReflexive w amt? combatOnly srcPred? nextTimeOnly eff =>
    let dmgW := if combatOnly then "combat damage" else "damage"
    let wS := if w == .you then "you" else toOracleStr w { ctx with capitalize := false }
    let byS := match srcPred? with
      | some sp => s!" by {toOracleStr sp { ctx with plural := true, capitalize := false }}"
      | none => ""
    let effS := h.printEffect { ctx with capitalize := false } eff
    let head :=
      if nextTimeOnly && amt?.isNone && w == .you && !combatOnly && srcPred?.isNone then
        "the next time a source of your choice would deal damage to you this turn, prevent that damage"
      else if amt?.isNone && !nextTimeOnly then
        s!"prevent all {dmgW} that would be dealt to {wS} this turn{byS}"
      else
        let prevS := printReplPreventDamageToPlayer ctx isStatic w amt? combatOnly srcPred? none false none nextTimeOnly false
        if prevS.endsWith "." then (prevS.dropEnd 1).copy else prevS
    fin s!"{head}. When damage is prevented this way, {effS}"
  | .preventDamageToPermanentReflexive subj combatOnly srcPred? eff =>
    let dmgW := if combatOnly then "combat damage" else "damage"
    let subjS := match subj with
      | .self => ctx.selfRef
      | .matching f => toOracleStr f { ctx with capitalize := false }
    let byS := match srcPred? with
      | some sp => s!" by {toOracleStr sp { ctx with plural := true, capitalize := false }}"
      | none => ""
    let effS := h.printEffect { ctx with capitalize := false } eff
    fin s!"if {dmgW} would be dealt to {subjS}{byS}, prevent that damage. When damage is prevented this way, {effS}"
  | .preventDamageCreateTokens w combatOnly tok srcObj? nextTimeOnly =>
    let dmgW := if combatOnly then "combat damage" else "damage"
    if let some srcO := srcObj? then
      let srcS := printObjRef ctx targets srcO anaphor0
      let wS := if w == .any then "one or more players" else if w == .you then "you" else toOracleStr w { ctx with capitalize := false }
      let lead := if nextTimeOnly then s!"the next time {srcS} would deal {dmgW} to {wS} this combat" else s!"if {srcS} would deal {dmgW} to {wS}"
      let tokS := h.printTokenCreatePhrase tok 1 false
      let tokPlural :=
        if tokS.startsWith "create a " then "create that many " ++ (tokS.drop 9).copy
        else if tokS.startsWith "create an " then "create that many " ++ (tokS.drop 10).copy
        else tokS
      fin s!"{lead}, prevent that damage. If damage is prevented this way, {tokPlural}"
    else
      let wS := if w == .you then "you" else toOracleStr w { ctx with capitalize := false }
      fin s!"prevent all {dmgW} that would be dealt to {wS}. For each 1 damage prevented this way, {h.printTokenCreatePhrase tok 1 false}"
  | .redirectDamage fromRec toObj amt? =>
    let (fromS, seen1, isTgtFrom) := match fromRec with
      | .object { zones := .battlefield, pred := .sameAs (.target i) } =>
        (printObjRef ctx targets (.target i) anaphor0, mergeSlots anaphor0 #[i], true)
      | .player pf =>
        (if pf == PlayerFilter.you then "you" else toOracleStr pf { ctx with capitalize := false }, anaphor0, false)
      | .object f => (toOracleStr f { ctx with capitalize := false }, anaphor0, false)
      | .playerOrObject pf f =>
        (s!"{toOracleStr pf { ctx with capitalize := false }} or {toOracleStr f { ctx with capitalize := false }}", anaphor0, false)
      | .ownerOfSource => ("its owner", anaphor0, false)
      | .any => ("a permanent or player", anaphor0, false)
    let toS := printObjRef ctx targets toObj seen1
    match amt? with
    | some v =>
      let turnS := if isTgtFrom && !isStatic then " this turn" else ""
      fin s!"the next {printVal ctx v} damage that would be dealt to {fromS}{turnS} is dealt to {toS} instead"
    | none =>
      fin s!"if damage would be dealt to {fromS}, it's dealt to {toS} instead"
  | .modifyDamage sc noncombat rec mult add minAmt? combatOnly =>
    printReplModifyDamage ctx isStatic sc noncombat rec mult add minAmt? combatOnly
  | .healOtherDamageWhenDealt subj =>
    let subjS := if subj == .self then ctx.selfRef else printReplSubject ctx targets anaphor0 subj
    fin s!"if damage would be dealt to {subjS}, instead that damage is dealt, but all other damage already dealt to it is healed"
  | .preventCombatDamageToPlayerDrawHalf _ =>
    fin s!"if {ctx.selfRef} would deal combat damage to a player, prevent that damage. {capitalizeAscii ctx.selfRef}'s controller and that player each draw half that many cards, rounded down"
  | .preventCombatDamageToCreatureShuffle subj =>
    let subjS := if subj == .self then ctx.selfRef else printReplSubject ctx targets anaphor0 subj
    fin s!"if {subjS} would deal combat damage to a creature, prevent that damage and that creature's owner shuffles it into their library"
  | .preventHalfDamage rec roundUp =>
    let recS := match rec with
      | .player pf => if pf == PlayerFilter.you then "you" else toOracleStr pf { ctx with capitalize := false }
      | .object f =>
        let s := toOracleStr f { ctx with plural := false, capitalize := false }
        s!"{indefinite s} {s}"
      | .playerOrObject pf f =>
        let ps := if pf == PlayerFilter.you then "you" else toOracleStr pf { ctx with capitalize := false }
        let fs := toOracleStr f { ctx with plural := false, capitalize := false }
        s!"{ps} or {indefinite fs} {fs}"
      | .ownerOfSource => "its owner"
      | .any => "a permanent or player"
    let dir := if roundUp then "up" else "down"
    fin s!"if a source would deal damage to {recS}, prevent half that damage, rounded {dir}"
  | .replaceDamageWithCounters subj kind =>
    let (sName, _) := renderSubjectPhrase ctx subj
    fin s!"if damage would be dealt to {lowerFirstAscii sName}, put that many {kind.oracleName} counters on it instead"
  | .keepOneLoyaltyOnFatalDamage sc =>
    let scS := toOracleStr sc { ctx with plural := false, capitalize := false }
    fin s!"if damage dealt to {indefinite scS} {scS} would result in all loyalty counters on it being removed, instead all but one of those counters are removed"
  | .redirectDamageFromSource src toP combatOnly nextTimeOnly =>
    let srcS := printObjRef ctx targets src anaphor0
    let toS := printPlayerRef ctx targets toP anaphor0
    let dmgW := if combatOnly then "combat damage" else "damage"
    if nextTimeOnly then
      fin s!"the next time {srcS} would deal {dmgW} this turn, it deals that damage to {toS} instead"
    else
      fin s!"if {srcS} would deal {dmgW}, it deals that damage to {toS} instead"
  | _ => ""

@[noinline] private def printReplCountersLifeMill (ctx : PrintCtx)
    (spec : StaticReplacementSpec) (isStatic : Bool) : String :=
  let fin := finishRuleClause isStatic
  match spec with
  | .modifyScry who addCnt =>
    let whoS := if who == .you then "you" else toOracleStr who { ctx with capitalize := false }
    let addW := if addCnt == 1 then "one" else englishNumber addCnt
    fin s!"if {whoS} would scry a number of cards, scry that many cards plus {addW} instead"
  | .modifyCountersPut sc k? bp? add mult effOnly divFactor includePlayers =>
    let isSelf := sc == StaticAbility.scopeSelf
    let noun := if isSelf then ctx.selfRef else toOracleStr sc { ctx with plural := false, capitalize := false }
    let art := if isSelf || noun.startsWith "another " then "" else s!"{indefinite noun} "
    let onTargetS := if includePlayers then "a permanent or player" else s!"{art}{noun}"
    let kS := match k? with | some k => s!"{k.oracleName} " | none => ""
    if divFactor > 1 then
      let whoS := match bp? with
        | some .opponent => "an opponent would put"
        | some .you => "you would put"
        | some pf => s!"{toOracleStr pf { ctx with capitalize := false }} would put"
        | none => "would be put"
      let divS := if divFactor == 2 then "half" else s!"1/{divFactor}"
      if bp?.isSome then
        fin s!"if {whoS} one or more {kS}counters on {onTargetS}, they put {divS} that many of each of those kinds of counters on it, rounded down, instead"
      else
        fin s!"if one or more {kS}counters would be put on {onTargetS}, {divS} that many of those counters, rounded down, are put on it instead"
    else if isStatic && effOnly && mult > 1 && add == 0 && bp?.isNone then
      fin s!"if an effect would put one or more {kS}counters on {onTargetS}, it puts {timesPhrase mult} that many of those counters on that permanent instead"
    else if isStatic && k?.isNone && bp? == some .you && add == 1 && mult == 1 && !includePlayers then
      "If you would put one or more counters on a permanent you control, put that many plus one of each of those kinds of counters on that permanent instead."
    else if mult > 1 && add == 0 then
      let eachS :=
        if !isStatic then ""
        else if k?.isSome then s!" {kS}counters" else " of each of those kinds of counters"
      let onItS := if isStatic then " on it" else ""
      if isStatic && bp?.isSome then
        fin s!"if you would put one or more {kS}counters on {onTargetS}, put {timesPhrase mult} that many{eachS}{onItS} instead"
      else
        fin s!"if one or more {kS}counters would be put on {onTargetS}, put {timesPhrase mult} that many{eachS}{onItS} instead"
    else if k?.isNone && add == 1 && mult == 1 then
      fin s!"if one or more counters would be put on {onTargetS}, that many plus one of each of those kinds of counters are put on it instead"
    else if bp? == some .you && add == 1 && mult == 1 && !includePlayers then
      fin s!"if you would put one or more {kS}counters on {onTargetS}, put that many plus one {kS}counters on it instead"
    else
      let addS := if add == 1 then "one" else englishNumber add
      fin s!"if one or more {kS}counters would be put on {onTargetS}, that many plus {addS} {kS}counters are put on it instead"
  | .capPlayerCountersOncePerTurn who k cap =>
    let whoS := if who == .you then "you" else toOracleStr who { ctx with capitalize := false }
    let getV := if who == .you then "get" else "gets"
    let capS := if cap == 1 then s!"one {k.oracleName} counter" else s!"{englishNumber cap} {k.oracleName} counters"
    fin s!"if {whoS} would get one or more {k.oracleName} counters, instead {whoS} {getV} {capS} and {whoS} can't get additional {k.oracleName} counters this turn"
  | .modifyPlayerCounters who k? add mult =>
    let whoS := if who == .you then "you" else toOracleStr who { ctx with capitalize := false }
    let getV := if who == .you then "get" else "gets"
    let ctrS := match k? with
      | some .energy => "{E}"
      | some k => s!"{k.oracleName} counters"
      | none => "counters"
    if mult > 1 && add == 0 then
      fin s!"if {whoS} would get one or more {ctrS}, {whoS} {getV} {timesPhrase mult} that many {ctrS} instead"
    else if add > 0 && mult == 1 then
      let addS := if add == 1 then "one" else englishNumber add
      fin s!"if {whoS} would get one or more {ctrS}, {whoS} {getV} that many plus {addS} {ctrS} instead"
    else
      fin s!"if {whoS} would get one or more {ctrS}, {whoS} {getV} {timesPhrase mult} that many plus {add} {ctrS} instead"
  | .skipExtraTurn who =>
    let whoS :=
      if who == .opponent then "an opponent"
      else if who == .you then "you"
      else if who == .any then "a player"
      else toOracleStr who { ctx with capitalize := false }
    let skipS := if who == .you then "you skip" else "that player skips"
    fin s!"if {whoS} would begin an extra turn, {skipS} that turn instead"
  | .modifyProliferate who factor =>
    let whoS :=
      if who == .you then "you"
      else if who == .opponent then "an opponent"
      else toOracleStr who { ctx with capitalize := false }
    let actS := if who == .you then "proliferate" else "they proliferate"
    let timesS := if factor == 2 then "twice" else s!"{timesPhrase factor}"
    fin s!"if {whoS} would proliferate, {actS} {timesS} instead"
  | .replaceLearnReturnSelf who optional =>
    let whoS :=
      if who == .you then "you"
      else if who == .opponent then "an opponent"
      else if who == .any then "a player"
      else toOracleStr who { ctx with capitalize := false }
    let retS :=
      if optional then
        if who == .you then "you may instead return this card to the battlefield"
        else "they may instead return this card to the battlefield"
      else
        "instead return this card to the battlefield"
    fin s!"if {whoS} would learn, {retS}"
  | .unspentManaBecomesColorless _ none =>
    if isStatic then "If you would lose unspent mana, that mana becomes colorless instead."
    else "you don't lose unspent mana; it becomes colorless"
  | .unspentManaBecomesColorless _ (some c) =>
    if isStatic then s!"If you would lose unspent mana, that mana becomes {c.englishName} instead."
    else s!"you don't lose unspent mana; it becomes {c.englishName}"
  | .modifyLifeGain who 0 0 =>
    if who == .any then
      fin "if a player would gain life, that player gains no life instead"
    else
      let whoS := if who == .you then "you" else toOracleStr who { ctx with capitalize := false }
      let pron := if who == .you then "you gain" else "that player gains"
      fin s!"if {whoS} would gain life, {pron} no life instead"
  | .modifyLifeGain _ 0 2 =>
    fin "if you would gain life, you gain twice that much life instead"
  | .modifyLifeGain _ add mult =>
    if mult > 1 then fin s!"if you would gain life, you gain {timesPhrase mult} that much life instead"
    else fin s!"if you would gain life, you gain that much life plus {add} instead"
  | .modifyLifeLoss who add mult =>
    let whoS := if who == .you then "you" else toOracleStr who { ctx with capitalize := false }
    let pron := if who == .you then "you" else "they"
    if mult > 1 && add == 0 then
      fin s!"if {whoS} would lose life, {pron} lose {timesPhrase mult} that much life instead"
    else
      fin s!"if {whoS} would lose life, {pron} lose that much life plus {add} instead"
  | .modifyMill who add mult =>
    let whoS :=
      if who == .opponent then "an opponent"
      else if who == .you then "you"
      else toOracleStr who { ctx with capitalize := false }
    let pron := if who == .you then "you" else "they"
    if mult > 1 && add == 0 then
      fin s!"if {whoS} would mill one or more cards, {pron} mill {timesPhrase mult} that many cards instead"
    else
      fin s!"if {whoS} would mill one or more cards, {pron} mill that many cards plus {add} instead"
  | _ => ""

/-- Unified `StaticReplacementSpec` renderer shared between one-shot
`Instruction.installEffect (.applyReplacement ...)` (`isStatic := false`, lowercase
clause without trailing period) and static `StaticAbility.replacement` / emblem /
granted static replacements (`isStatic := true`, capitalized sentence ending with `.`). -/
partial def printReplSpecCore (h : PrintOracleHooks) (ctx : PrintCtx) (targets : TargetSpec)
    (spec : StaticReplacementSpec) (anaphor0 : Array Nat := #[])
    (isStatic : Bool := false) : String :=
  match spec with
  | .entersTapped .. | .entersTappedUnlessPay .. | .mayEnterTappedGetCounters .. | .entersUntapped .. | .entersBackFaceUp ..
  | .entersTappedAndAttacking .. | .entersWithCounters .. | .entersWithChosenCounter .. | .entersWithAddedSubtypes .. | .asEntersMayBounceForCounters .. | .asTurnedFaceUpWithCounters .. | .entersWithDesignation ..
  | .entersWithKeywords .. | .asEntersChoosePtAndKeyword ..
  | .asEntersChoose .. | .asTransformsChoose .. | .asTransformsCreateEmblem ..
  | .asEntersMayCopy .. | .asEntersExileTwoCopyAndCounters .. | .entersTappedAndAttackingSameDefender
  | .entersRemovingAllCounters .. | .entersExilingCardsForCounters ..
  | .entersWithEachCounterKindOf .. | .asEntersDiscardForKeywordCounters .. | .asAttachedChoose .. =>
    printReplEnters h ctx targets spec anaphor0 isStatic
  | .exileInsteadOfDying .. | .saveFromDestroyRemoveCounters .. | .umbraArmor | .multiplyTokens ..
  | .multiplyTappedMana .. | .replacePayLifeWithExileTop ..
  | .extraTokenWith .. | .replaceTokens .. | .replaceTokensWithSet .. | .extraDraw .. | .redirectDraw .. | .replaceMultiDraw ..
  | .extraDrawOnConnive .. | .exileOnLeaveStack | .shuffleIntoLibraryInsteadOfGraveyard ..
  | .exileInsteadOfGraveyard .. | .exileSelfInsteadOfGraveyard | .exileSelfIfWouldLeaveBattlefield | .discardSelfToBattlefieldIfOpponent .. | .discardToLibraryTop ..
  | .replaceDrawWithRevealUntil .. | .winOnEmptyLibraryDraw .. | .skipEmptyLibraryDraw ..
  | .exileFoundWhileSearching .. | .exileSpellOnResolve ..
  | .exileIfNotCast .. | .replaceDraw .. | .replaceTappedMana ..
  | .entersUnderChosenOpponentControl | .preventDamageFrom .. | .preventDividedDamage ..
  | .asEntersChooseModular .. | .replaceLifeLossWithLinkedShield ..
  | .replaceLoseGame .. | .asEntersExileAsBackFace ..
  | .replaceCoinFlipWithD20 .. | .replaceD20WithCoinFlip .. | .setSchemeMultiple ..
  | .replaceTokensWithChosenCreatureCopy .. | .extraSurveil ..
  | .replaceExploreDouble .. | .replaceExploreScry .. | .asAttachedChooseCraftCard ..
  | .untapStepRemoveCounterInstead ..
  | .extraVillainousChoice .. | .shuffleInsteadOfEnteringFromExile ..
  | .planeswalkLookTopTwo .. | .planeswalkBecomesChaos .. | .rollPlanarDieExtraIgnore .. =>
    printReplDeathTokensDraw h ctx targets spec anaphor0 isStatic
  | .preventDamage .. | .preventDamageToPlayer .. | .preventDamageToPlayerReflexive ..
  | .preventDamageToPermanentReflexive ..
  | .preventDamageCreateTokens .. | .redirectDamage .. | .modifyDamage ..
  | .healOtherDamageWhenDealt .. | .preventCombatDamageToPlayerDrawHalf ..
  | .preventCombatDamageToCreatureShuffle ..
  | .preventHalfDamage .. | .replaceDamageWithCounters .. | .keepOneLoyaltyOnFatalDamage ..
  | .redirectDamageFromSource .. =>
    printReplDamage h ctx targets spec anaphor0 isStatic
  | .modifyCountersPut .. | .modifyPlayerCounters .. | .capPlayerCountersOncePerTurn .. | .skipExtraTurn .. | .modifyProliferate ..
  | .modifyScry .. | .replaceLearnReturnSelf ..
  | .unspentManaBecomesColorless .. | .modifyLifeGain ..
  | .modifyLifeLoss .. | .modifyMill .. =>
    printReplCountersLifeMill ctx spec isStatic
  | .all xs =>
    if !isStatic &&
        xs == #[.preventDamage (.matching { zones := .battlefield, pred := .anyObject }) none none true none none false false none false none false,
                .preventDamageToPlayer .any none true none none false none] then
      "prevent all combat damage that would be dealt"
    else if !isStatic then
      match xs with
      | #[.preventDamage .self none none true none none false true none false none false,
          .preventDamage (.matching { zones := .battlefield, pred := .anyObject }) none (some (.sameAs .this)) true none none false false none false none false,
          .preventDamageToPlayer .any none true (some (.sameAs .this)) none false none false false false false] =>
        s!"prevent all combat damage that would be dealt to and dealt by {ctx.selfRef} this turn"
      | #[.preventDamage (.matching { zones := .battlefield, pred := .sameAs r1 }) none none true none none false true none false none false,
          .preventDamage (.matching { zones := .battlefield, pred := .anyObject }) none (some (.sameAs r2)) true none none false false none false none false,
          .preventDamageToPlayer .any none true (some (.sameAs r3)) none false none false false false false] =>
        if r1 == r2 && r2 == r3 then
          let subjS := printObjRef ctx targets (match r1 with | .target i => .target i | .triggerSubject => .triggerSubject | .attachedHost => .attachedHost | .stepVar v => .stepObjects v | _ => .this) anaphor0
          s!"prevent all combat damage that would be dealt to and dealt by {subjS} this turn"
        else
          String.intercalate ". " (xs.toList.map fun x => printReplSpecCore h ctx targets x anaphor0 isStatic)
      | #[.preventDamage (.matching { zones := .battlefield, pred := .anyObject }) none (some sp1) c1 none none false false none false none false,
          .preventDamageToPlayer .any none c2 (some sp2) none false none false false false false] =>
        if sp1 == sp2 && c1 == c2 then
          let dmgW := if c1 then "combat damage" else "damage"
          s!"prevent all {dmgW} that would be dealt by {toOracleStr sp1 { ctx with plural := true, capitalize := false }}"
        else
          String.intercalate ". " (xs.toList.map fun x => printReplSpecCore h ctx targets x anaphor0 isStatic)
      | #[.preventDamageToPlayer .you none false (some sp1) none true none false false false false,
          .preventDamage (.matching { zones := .battlefield, pred := .all #[.hasType .planeswalker, .controlledBy .you] }) none (some sp2) false none none true false none false none false] =>
        if sp1 == sp2 && sp1 == .not (.controlledBy .you) then
          "prevent all damage that would be dealt to you and planeswalkers you control by sources you don't control. If damage from a creature source is prevented this way, this spell deals that much damage to that creature. If damage from a noncreature source is prevented this way, this spell deals that much damage to the source's controller"
        else
          String.intercalate ". " (xs.toList.map fun x => printReplSpecCore h ctx targets x anaphor0 isStatic)
      | #[.preventDamageToPlayer .you none true none none false none false false false false,
          .preventDamage (.matching { zones := .battlefield, pred := .all #[.hasType .planeswalker, .controlledBy .you] }) none none true none none false _ none false none false] =>
        "prevent all combat damage that would be dealt to you and planeswalkers you control"
      | #[.preventDamageToPlayer pf none c1 (some sp1) none false none false false false nc1,
          .preventDamage (.matching { zones := .battlefield, pred := objP }) none (some sp2) c2 none none false _ none nc2 none false] =>
        if sp1 == sp2 && c1 == c2 && nc1 == nc2 then
          let dmgW := if c1 then "combat damage" else if nc1 then "noncombat damage" else "damage"
          let pfS := if pf == .you then "you" else toOracleStr pf { ctx with capitalize := false }
          let objS := toOracleStr objP { ctx with plural := true, capitalize := false }
          let srcS := toOracleStr sp1 { ctx with plural := true, capitalize := false }
          s!"prevent all {dmgW} that would be dealt to {pfS} and {objS} by {srcS}"
        else
          String.intercalate ". " (xs.toList.map fun x => printReplSpecCore h ctx targets x anaphor0 isStatic)
      | _ =>
        String.intercalate ". " (xs.toList.map fun x => printReplSpecCore h ctx targets x anaphor0 isStatic)
    else
      String.intercalate " " (xs.toList.map fun x => printReplSpecCore h ctx targets x anaphor0 isStatic)

/-- Shared `;`-joining renderer for scoped instruction blocks inside conditionals,
optional branches, delayed triggers, and reflexive triggers. -/
partial def printScopedSemiCore (h : PrintOracleHooks) (ctx : PrintCtx) (tgts : TargetSpec) (instr : Instruction)
    (seen : Array Nat) (optWho? : Option PlayerExpr := none) : String :=
  match instr with
  | .seq xs =>
    if xs.size >= 2 then
      let parts : List String := Id.run do
        let mut out : List String := []
        let mut s := seen
        for st in xs do
          let str := printScopedSemiCore h ctx tgts st s optWho?
          if !str.isEmpty then out := out ++ [str]
          s := mergeSlots s (instrMentionedSlots st)
        return out
      String.intercalate "; " parts
    else if h1 : xs.size = 1 then printScopedSemiCore h ctx tgts xs[0] seen optWho?
    else ""
  | .bind v (.moveZone (.topOfLibrary .you amt) .exile .exile m1)
      (.bind vCh (.player (.chooseObjects .you (.stepObjects vEx') (.exact (.const 1)) false false none))
        (.stack (.mayCastOrPlay (.stepObjects vCh') gpp))) =>
    if m1 == {} && v == vEx' && vCh == vCh' then
      let amtS := printVal ctx amt
      let playS := printGrantPlayPerm ctx tgts "that card" gpp seen
      s!"exile a number of cards from the top of your library equal to {amtS}, then choose a card exiled this way. {capitalizeAscii playS}"
    else
      let a := printScopedSemiCore h ctx tgts (.moveZone (.topOfLibrary .you amt) .exile .exile m1) seen optWho?
      let s1 := mergeSlots seen (instrMentionedSlots (.moveZone (.topOfLibrary .you amt) .exile .exile m1))
      let b := printScopedSemiCore h ctx tgts
        (.bind vCh (.player (.chooseObjects .you (.stepObjects vEx') (.exact (.const 1))))
          (.stack (.mayCastOrPlay (.stepObjects vCh') gpp))) s1 optWho?
      if a.isEmpty then b else if b.isEmpty then a else s!"{a}; {b}"
  | .bind v (.damage (.deal src to amt fl))
      (.ifCond (.cmp .gt (.stepMetric .excessDamage v') (.const 0)) (.permanent (.transform .this)) .noop) =>
    if v == v' && fl.excessToController then
      let dS := printScopedSemiCore h ctx tgts (.damage (.deal src to amt { fl with excessToController := false })) seen optWho?
      s!"{dS}. If excess damage would be dealt to that creature this way, instead that damage is dealt to that creature's controller and you transform {ctx.selfRef}"
    else
      let a := printScopedSemiCore h ctx tgts (.damage (.deal src to amt fl)) seen optWho?
      let s1 := mergeSlots seen (instrMentionedSlots (.damage (.deal src to amt fl)))
      let b := printScopedSemiCore h ctx tgts (.ifCond (.cmp .gt (.stepMetric .excessDamage v') (.const 0)) (.permanent (.transform .this)) .noop) s1 optWho?
      if a.isEmpty then b else if b.isEmpty then a else s!"{a}; {b}"
  | .bind _ st c =>
    let a := printScopedSemiCore h ctx tgts st seen optWho?
    let s1 := mergeSlots seen (instrMentionedSlots st)
    let b := printScopedSemiCore h ctx tgts c s1 optWho?
    if a.isEmpty then b else if b.isEmpty then a else s!"{a}; {b}"
  | .queueReflexiveTrigger ab =>
    let effS0 := printScopedSemiCore h ctx ab.effect.targets ab.effect.body #[] optWho?
    let effS :=
      match ab.effect.targets.slots.findSome? (fun s => match s.xBound? with | some .eventAmount => none | other => other) with
      | some xv =>
        if (effS0.map Char.toLower).contains "where x is " then effS0
        else s!"{effS0}, where X is {ToOracle.toOracle { ctx with capitalize := false } xv}"
      | none => effS0
    s!"when you do, {effS}"
  | .player (.searchLibrary spec) =>
    match optWho? with
    | some who =>
      if spec.searcher == who && who != .you then
        let s := printSearchLibrary { ctx with capitalize := false } tgts spec seen
        let pfx := s!"{printPlayerRef ctx tgts who seen} searches "
        if s.startsWith pfx then "search " ++ (s.drop pfx.length).copy else s
      else h.printInstructionWith { ctx with capitalize := false } tgts instr seen
    | none => h.printInstructionWith { ctx with capitalize := false } tgts instr seen
  | _ => h.printInstructionWith { ctx with capitalize := false } tgts instr seen

private def printCreateOp (h : PrintOracleHooks) (ctx : PrintCtx) (targets : TargetSpec)
    (op : CreateOp) (anaphor0 : Array Nat) : String :=
  match op with
  | .tokens who count spec mods =>
    if who == .matching .anyPlayer (.not (.matchesExpr (.controllerOf (.target 0)))) &&
        count == .const 1 && spec == .copyOf (.target 0) #[] && mods == {} &&
        !anaphor0.contains 0 then
      applyCap ctx "choose target creature. Each player except that creature's controller creates a token that's a copy of that creature"
    else if spec == .predefined .clue #[] && mods == { isInvestigate := true } then
      let n? := printCountInt count
      let base :=
        match who, n? with
        | .you, some 1 => "investigate"
        | .you, some 2 => "investigate twice"
        | .you, some n => s!"investigate {englishNumber n} times"
        | .you, none => s!"investigate {printVal ctx count} times"
        | p, some 1 => s!"{printPlayerRef ctx targets p anaphor0} investigates"
        | p, some 2 => s!"{printPlayerRef ctx targets p anaphor0} investigates twice"
        | p, some n => s!"{printPlayerRef ctx targets p anaphor0} investigates {englishNumber n} times"
        | p, none => s!"{printPlayerRef ctx targets p anaphor0} investigates {printVal ctx count} times"
      applyCap ctx base
    else
    let n? := printCountInt count
    let foldCopyTapAtk : Bool :=
      match spec with
      | .copyOf _ _ => mods.tapped && mods.attacking && mods.attackingPlayer?.isNone
      | .predefined _ cmods => !cmods.isEmpty && mods.tapped && mods.attacking && mods.attackingPlayer?.isNone
      | _ => false
    let tapS := if foldCopyTapAtk then "tapped and attacking " else if mods.tapped then "tapped " else ""
    let modsForSuffix := if foldCopyTapAtk then { mods with attacking := false } else mods
    let phrase :=
      match spec, foldCopyTapAtk with
      | .copyOf ref copyMods, _ =>
        let modParts := copyMods.toList.filterMap h.printCopyModPhrase?
        let exceptS :=
          if modParts.isEmpty then ""
          else s!", except {String.intercalate ", " modParts}"
        if mods.copyEachSource then
          match ref with
          | .target i =>
            let slotS := printSlotRef targets i "target permanent"
            match n? with
            | some 1 => s!"choose {slotS}. For each creature chosen this way, create a {tapS}token that's a copy of it{exceptS}"
            | some n => s!"choose {slotS}. For each creature chosen this way, create {englishNumber n} {tapS}tokens that are copies of it{exceptS}"
            | none => s!"choose {slotS}. For each creature chosen this way, create {printVal ctx count} {tapS}tokens that are copies of it{exceptS}"
          | _ =>
            let refS := printObjRef ctx targets ref anaphor0
            match n? with
            | some 1 => s!"for each of {refS}, create a {tapS}token that's a copy of it{exceptS}"
            | some n => s!"for each of {refS}, create {englishNumber n} {tapS}tokens that are copies of it{exceptS}"
            | none => s!"for each of {refS}, create {printVal ctx count} {tapS}tokens that are copies of it{exceptS}"
        else
          let refS :=
            if mods.chooseOneCopySource then
              if ref == ObjectExpr.triggerSubject then "one of them"
              else s!"one of {printObjRef ctx targets ref anaphor0}"
            else printObjRef ctx targets ref anaphor0
          match n? with
          | some 1 => s!"create a {tapS}token that's a copy of {refS}{exceptS}"
          | some n => s!"create {englishNumber n} {tapS}tokens that are copies of {refS}{exceptS}"
          | none => s!"create {printVal ctx count} {tapS}tokens that are copies of {refS}{exceptS}"
      | .predefined p cmods, true =>
        match n? with
        | some 1 => s!"create a {tapS}{h.printTokenNoun (.predefined p cmods)}"
        | some n => s!"create {englishNumber n} {tapS}{h.printTokenPluralNoun (.predefined p cmods)}"
        | none =>
          if count == ValueExpr.chosenX then
            s!"create X {tapS}{h.printTokenPluralNoun (.predefined p cmods)}"
          else
            s!"create {printVal ctx count} {tapS}{h.printTokenPluralNoun (.predefined p cmods)}"
      | _, _ =>
        match n? with
        | some n => h.printTokenCreatePhrase spec n mods.tapped
        | none =>
          if count == ValueExpr.chosenX then
            s!"create X {tapS}{h.printTokenPluralNoun spec}"
          else if mods.attacking then
            s!"create {printVal ctx count} {tapS}{h.printTokenPluralNoun spec}"
          else
            let rawCnt := printVal ctx count
            let cntS :=
              if !anaphor0.contains 0 then
                match targets.slots[0]?.map TargetSlot.domain with
                | some (.player .opponent) => rawCnt.replace "that player" "target opponent"
                | some (.player _) => rawCnt.replace "that player" "target player"
                | _ => rawCnt
              else rawCnt
            s!"create a number of {tapS}{h.printTokenPluralNoun spec} equal to {cntS}"
    let (phrase, whereXPT) : String × String :=
      match spec with
      | .custom s =>
        match s.power?, s.toughness? with
        | some p@(.aggregate .sum (.stat .power) (.stepObjects _)), some t
        | some p@(.stepMetric .sumPower _), some t =>
          if p == t && n? == some 1 then
            let sX : CustomTokenSpec := { s with power? := some .chosenX, toughness? := some .chosenX }
            (h.printTokenCreatePhrase (.custom sX) 1 mods.tapped, s!", where X is {printVal ctx p}")
          else (phrase, "")
        | _, _ => (phrase, "")
      | _ => (phrase, "")
    let phrase := phrase ++ whereXPT
    let enterSfx := printEnterMods ctx targets modsForSuffix anaphor0
    let (phrase, enterSfx) :=
      match spec with
      | .copyOf _ _ => (phrase, enterSfx)
      | _ =>
        match n? with
        | some _ => (phrase, enterSfx)
        | none =>
          if count != ValueExpr.chosenX && mods.attacking then
            let tapAtkS := if mods.tapped then " that are tapped and attacking" else " that are attacking"
            let extraMods := { modsForSuffix with attacking := false }
            let extraSfx := printEnterMods ctx targets extraMods anaphor0
            (s!"create X {h.printTokenPluralNoun spec}{tapAtkS}{extraSfx}, where X is {printVal ctx count}", "")
          else (phrase, enterSfx)
    let base :=
      match who with
      | .you => s!"{phrase}{enterSfx}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} creates {phrase.drop 7}{enterSfx}"
    applyCap ctx base
  | .emblem who emb =>
    let ensureDot (s : String) : String :=
      if s.isEmpty || s.endsWith "." || s.endsWith "\"" then s else s!"{s}."
    let parts : List String :=
      (emb.staticAbilities.toList.map fun ab =>
        match ab with
        | .ruleModifying cond? r =>
          renderRuleMod ctx cond? r targets anaphor0
        | .replacement cond? spec =>
          h.renderStaticReplacement ctx cond? spec targets anaphor0
        | ab => ensureDot (h.printStaticAbility { ctx with capitalize := true } ab)) ++
      (emb.triggeredAbilities.toList.map fun ab =>
        ensureDot (h.printTriggeredAbility ab)) ++
      (emb.activatedAbilities.toList.map fun ab =>
        ensureDot (h.printActivatedAbility { ctx with capitalize := true } ab))
    let bodyS := if parts.isEmpty then "" else s!" with \"{(String.intercalate " " parts).replace "\"" "'"}\""
    let whoS := match who with | .you => "you get" | p => s!"{printPlayerRef ctx targets p anaphor0} gets"
    applyCap ctx s!"{whoS} an emblem{bodyS}"
  | .conjure who count spec dest mods shuffleAfter reveal =>
    let itemS :=
      match spec with
      | .powerNine => "the Power Nine"
      | .namedCard c =>
        match printCountInt count with
        | some 1 => s!"a card named {c.name}"
        | some n => s!"{englishNumber n} cards named {c.name}"
        | none => s!"{printVal ctx count} cards named {c.name}"
      | .randomOf _ => spec.oraclePhrase
    let destS :=
      match dest with
      | .hand .controller => "into your hand"
      | .hand (.player p) => s!"into {printPossessivePlayer ctx targets p anaphor0} hand"
      | .hand .owner => "into your hand"
      | .library .controller _ _ _ => "into your library"
      | .library (.player p) _ _ _ => s!"into {printPossessivePlayer ctx targets p anaphor0} library"
      | .library .owner _ _ _ => "into your library"
      | .battlefield _ => "onto the battlefield"
      | .graveyard => "into your graveyard"
      | .exile => "into exile"
      | .command => "into the command zone"
    let attachS :=
      match mods.attachTo?, mods.attachToPlayer? with
      | some host, _ => s!" attached to {printObjRef ctx targets host anaphor0}"
      | none, some p => s!" attached to {printPlayerRef ctx targets p anaphor0}"
      | none, none => ""
    let revS := if reveal then " and reveal it" else ""
    let shufS := if shuffleAfter then ", then shuffle" else ""
    let base :=
      match who with
      | .you => s!"conjure {itemS} {destS}{attachS}{revS}{shufS}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} conjures {itemS} {destS}{attachS}{revS}{shufS}"
    applyCap ctx base
  | .populate who =>
    let base := match who with
      | .you => "populate"
      | p => s!"{printPlayerRef ctx targets p anaphor0} populates"
    applyCap ctx base
  | .repeatPayLifeTokens spec =>
    let tokPhrase := (h.printTokenCreatePhrase spec 1 false).drop 7 |>.copy
    applyCap ctx s!"starting with you, each player may pay any amount of life. Repeat this process until no one pays life. Each player creates {tokPhrase} for each 1 life they paid this way"
  | .temptingOfferTokens count spec mods drawCards =>
    let enterSfx := printEnterMods ctx targets mods anaphor0
    let tapS := if mods.tapped then "tapped " else ""
    let tokS :=
      match printCountInt count with
      | some 1 => s!"a {tapS}{h.printTokenNoun spec}{enterSfx}"
      | some n => s!"{englishNumber n} {tapS}{h.printTokenPluralNoun spec}{enterSfx}"
      | none => s!"{printVal ctx count} {tapS}{h.printTokenPluralNoun spec}{enterSfx}"
    if drawCards > 0 then
      let drawS := if drawCards == 1 then "draw a card" else s!"draw {englishNumber drawCards} cards"
      applyCap ctx s!"{drawS} and create {tokS}. Then each opponent may {drawS} and create {tokS}. For each opponent who does, you {drawS} and you create {tokS}"
    else
      applyCap ctx s!"create {tokS}. Each opponent may create {tokS}. For each opponent who does, create {tokS}"
  | .multiTokens who counts specs mods =>
    let enterSfx := printEnterMods ctx targets mods anaphor0
    let tapS := if mods.tapped then "tapped " else ""
    let items : List String := (counts.toList.zip specs.toList).map fun (cnt, spec) =>
      match printCountInt cnt with
      | some 1 =>
        let noun := s!"{tapS}{h.printTokenNoun spec}"
        s!"{indefinite noun} {noun}"
      | some n => s!"{englishNumber n} {tapS}{h.printTokenPluralNoun spec}"
      | none => s!"{printVal ctx cnt} {tapS}{h.printTokenPluralNoun spec}"
    let joined :=
      match items with
      | [] => ""
      | [a] => a
      | [a, b] => s!"{a} and {b}"
      | _ => s!"{String.intercalate ", " items.dropLast}, and {items.getLastD ""}"
    let base := match who with
      | .you => s!"create {joined}{enterSfx}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} creates {joined}{enterSfx}"
    applyCap ctx base
  | .benthicAnomalyCopy =>
    applyCap ctx "for each opponent, choose a creature that player controls. Create a token that's a copy of one of those creatures, except its power is equal to the total power of those creatures, its toughness is equal to the total toughness of those creatures, and it's a colorless Eldrazi creature"
  | .eachPlayerChoosesToken tokA tokB =>
    let aS := h.printTokenNoun tokA
    let bS := h.printTokenNoun tokB
    applyCap ctx s!"each player creates their choice of {indefinite aS} {aS} or {indefinite bS} {bS}"

private def printPermanentOp (ctx : PrintCtx) (targets : TargetSpec)
    (op : PermanentOp) (anaphor0 : Array Nat) : String :=
  match op with
  | .setTapped objs tap ch? =>
    let verb := if tap then "tap" else "untap"
    let base := match ch? with
      | some { chooser := .controller, count := .upTo val, filter? := none, groupConstraint? := none, invertSelection := false, atRandom := false, revealFirst := false, unlessMatching? := none, extremeMetric? := none, onePerType := #[], .. } =>
        match val with
        | .const _ => s!"{verb} {printMoveChoice ctx targets { chooser := .controller, count := .upTo val }} among {printObjRef ctx targets objs anaphor0}"
        | _ =>
          let objS := match objs with
            | .inZones .battlefield pred => toOracleStr pred { ctx with plural := true, capitalize := false }
            | _ => printObjRef ctx targets objs anaphor0
          s!"{verb} up to X {objS}, where X is {printVal ctx val}"
      | some ch => s!"{verb} {printMoveChoice ctx targets ch} among {printObjRef ctx targets objs anaphor0}"
      | none =>
        match objs with
        | .inZones .battlefield (.all #[.hasType .land, .controlledBy .you]) =>
          s!"{verb} all lands you control"
        | _ => s!"{verb} {printObjRef ctx targets objs anaphor0}"
    applyCap ctx base
  | .tapOrUntap objs =>
    applyCap ctx s!"tap or untap {printObjRef ctx targets objs anaphor0}"
  | .modifyCounters mode objs ch? =>
    let isUpToEventPut : Option (CounterKind × ValueExpr) :=
      match mode, ch? with
      | .put k v false, some { chooser := .controller, count := .upTo .eventAmount, filter? := none, groupConstraint? := none, invertSelection := false, atRandom := false, revealFirst := false, unlessMatching? := none, extremeMetric? := none, onePerType := #[], .. } =>
        some (k, v)
      | _, _ => none
    if let some (k, v) := isUpToEventPut then
      let cntS := match printCountInt v with
        | some n => k.countersPhrase n
        | none => s!"{printVal ctx v} {k.oracleName} counters"
      applyCap ctx s!"choose up to that many among {printObjRef ctx targets objs anaphor0}. Put {cntS} on each of them"
    else
    let subj := match ch? with
      | some ch => s!"{printMoveChoice ctx targets ch} among {printObjRef ctx targets objs anaphor0}"
      | none => printEachObj ctx targets objs anaphor0
    let base :=
      match mode with
      | .put k v upTo =>
        let upToS := if upTo then "up to " else ""
        match v with
        | .binary .add
            (.aggregate .count .one (.inZones { zones := #[.exile], owner := .any } (.all #[.isKind .suspended, .isKind .card, .ownedBy { relation := .you, pred := .any }])))
            (.aggregate .count .one (.inZones { zones := #[.battlefield], owner := .any } (.all #[.otherThan .this, .controlledBy { relation := .you, pred := .any }, .counterCount (some .time) .ge (.const 1)]))) =>
          s!"put {upToS}{k.countersPhrase 1} on {subj} for each suspended card you own and each other permanent you control with a time counter on it"
        | .aggregate .count .one (.inZones _ (.all #[.hasType .creature, .controlledBy { relation := _, pred := .matchesExpr (.target i) }])) =>
          s!"put {upToS}{k.countersPhrase 1} on {subj} for each creature {printPlayerRef ctx targets (.target i) anaphor0} controls"
        | _ =>
          let cntS :=
            match printCountInt v with
            | some n => k.countersPhrase n
            | none => s!"{printVal ctx v} {k.oracleName} counters"
          s!"put {upToS}{cntS} on {subj}"
      | .distribute k v upTo =>
        let upToS := if upTo then "up to " else ""
        let cntS :=
          match printCountInt v with
          | some n => k.countersPhrase n
          | none => s!"{printVal ctx v} {k.oracleName} counters"
        let anyPref :=
          match ch? with
          | some ch =>
            if ch.count == ExprCountRange.anyNumber then "any number of "
            else if ch.count == ExprCountRange.between (.const 1) (.const 3) then "one, two, or three "
            else if ch.count == ExprCountRange.between (.const 1) (.const 2) then "one or two "
            else ""
          | none => ""
        s!"distribute {upToS}{cntS} among {anyPref}{printObjRef ctx targets objs anaphor0}"
      | .remove k? c allC leaveCount =>
        let kindS := match k? with | some k => s!"{k.oracleName} " | none => ""
        if leaveCount > 0 then
          let ctrW := if leaveCount == 1 then "counter" else "counters"
          s!"remove all but {englishNumber leaveCount} {kindS}{ctrW} from {subj}"
        else if allC then s!"remove all {kindS}counters from {subj}"
        else s!"remove {printExprCount ctx c} {kindS}counter(s) from {subj}"
      | .moveAll fromObj k? =>
        let kindS := match k? with | some k => s!"{k.oracleName} " | none => ""
        s!"move all {kindS}counters from {printObjRef ctx targets fromObj anaphor0} onto {subj}"
      | .moveOne fromObj k =>
        let sameCtrlS :=
          match fromObj, objs with
          | .target i, .target j =>
            if targets.crossSlotConstraints.any (fun c => c.relation == CrossSlotRelation.group .sameController && c.slots.contains i && c.slots.contains j) then
              " with the same controller"
            else ""
          | _, _ => ""
        s!"move a {k.oracleName} counter from {printObjRef ctx targets fromObj anaphor0} onto {subj}{sameCtrlS}"
      | .moveAnyOne fromObj =>
        s!"move a counter from {printObjRef ctx targets fromObj anaphor0} onto {subj}"
      | .moveCount fromObj k cnt =>
        let cntS := match printCountInt cnt with
          | some n => k.countersPhrase n
          | none => s!"{printVal ctx cnt} {k.oracleName} counters"
        s!"move {cntS} from {printObjRef ctx targets fromObj anaphor0} onto {subj}"
      | .moveAnyNumber fromObj k? minOne =>
        let kindS := match k? with | some k => s!"{k.oracleName} " | none => ""
        let quant := if minOne then "one or more" else "any number of"
        s!"move {quant} {kindS}counters from {printObjRef ctx targets fromObj anaphor0} onto {subj}"
      | .moveOneOfEachMissingKind fromObj =>
        s!"move a counter of each kind not on {subj} from {printObjRef ctx targets fromObj anaphor0} onto {subj}"
      | .removeAnyAmong k? maxC? exactCount =>
        let kindS := match k? with | some k => s!"{k.oracleName} " | none => ""
        match maxC? with
        | none => s!"remove any number of {kindS}counters from among {subj}"
        | some maxV =>
          if exactCount then
            let cntS := match printCountInt maxV, k? with
              | some n, some k => k.countersPhrase n
              | some n, none => if n == 1 then "a counter" else s!"{englishNumber n} counters"
              | none, _ => s!"{printVal ctx maxV} {kindS}counters"
            s!"remove {cntS} from among {subj}"
          else s!"remove up to {printVal ctx maxV} {kindS}counters from among {subj}"
      | .copyFromLki fromObj =>
        s!"put counters matching {printObjRef ctx targets fromObj anaphor0}'s counters on {subj}"
      | .copyMissingKeywords fromObj =>
        s!"put each keyword counter on {subj} for each keyword {printObjRef ctx targets fromObj anaphor0} has"
      | .double k? =>
        let kindS := match k? with | some k => s!"{k.oracleName} " | none => ""
        s!"double the number of {kindS}counters on {subj}"
      | .putAnotherOfChosen =>
        s!"choose a counter on {subj}. Put another counter of that kind on it"
      | .putEventCounters onePerKind =>
        if onePerKind then s!"put one of each of those kinds of counters on {subj}"
        else s!"put the same number and kind of counters on {subj}"
      | .putChoiceOf kinds =>
        let names := kinds.toList.map CounterKind.oracleName
        let choiceS := orJoin names
        let art := match names with | first :: _ => indefinite first | [] => "a"
        s!"put {art} {choiceS} counter on {subj}"
    applyCap ctx base
  | .attach a b chooseFromPool =>
    let (aS, bS) :=
      match a, b with
      | .stepObjects va, .stepObjects vb =>
        if va != vb then (s!"the objects from step {va.idx}", s!"the objects from step {vb.idx}")
        else (printObjRef ctx targets a anaphor0, printObjRef ctx targets b anaphor0)
      | _, _ => (printObjRef ctx targets a anaphor0, printObjRef ctx targets b anaphor0)
    let aPrinted :=
      if !chooseFromPool && (match a with | .inZones _ _ => true | _ => false) &&
          !(aS.toLower.startsWith "all ") then
        s!"all {aS}"
      else aS
    let base := if chooseFromPool then s!"attach {aS} (chosen) to {bS}" else s!"attach {aPrinted} to {bS}"
    applyCap ctx base
  | .unattach objs =>
    applyCap ctx s!"unattach {printObjRef ctx targets objs anaphor0}"
  | .meld partnerPred res tapped attacking =>
    let pS := toOracleStr partnerPred { ctx with plural := false, capitalize := false }
    let tapAtkS :=
      if tapped && attacking then ". It enters tapped and attacking"
      else if tapped then ". It enters tapped"
      else if attacking then ". It enters attacking"
      else ""
    applyCap ctx s!"exile {ctx.selfRef} and {indefinite pS} {pS}, then meld them into {res.oracleName}{tapAtkS}"
  | .attachToPlayer a w atRandom =>
    let aS := printObjRef ctx targets a anaphor0
    let wS := printPlayerRef ctx targets w anaphor0
    let randS := if atRandom then " chosen at random" else ""
    applyCap ctx s!"attach {aS} to {wS}{randS}"
  | .transform objs =>
    applyCap ctx s!"transform {printObjRef ctx targets objs anaphor0}"
  | .turnFaceUp objs none =>
    let s := if objs == .linkedExile .this then "the exiled card" else printObjRef ctx targets objs anaphor0
    applyCap ctx s!"turn {s} face up"
  | .turnFaceUp objs (some ch) =>
    if ch.count == .exact (.const 1) && ch.chooser == .controller && ch.filter?.isNone && ch.groupConstraint?.isNone && !ch.atRandom then
      let noun := match objs with
        | .inZones .battlefield (.all #[.controlledBy .you, .isFaceDown true])
        | .inZones .battlefield (.all #[.isFaceDown true, .controlledBy .you])
        | .inZones .battlefield (.controlledBy .you) => "a permanent you control"
        | _ => s!"{printMoveChoice ctx targets ch} from {printObjRef ctx targets objs anaphor0}"
      applyCap ctx s!"turn {noun} face up"
    else
      applyCap ctx s!"turn {printMoveChoice ctx targets ch} from {printObjRef ctx targets objs anaphor0} face up"
  | .turnFaceDown objs asCyberman =>
    if asCyberman then
      applyCap ctx s!"turn {printObjRef ctx targets objs anaphor0} face down. It's a 2/2 Cyberman artifact creature"
    else
      applyCap ctx s!"turn {printObjRef ctx targets objs anaphor0} face down"
  | .phaseOut objs untilP? untilSrcLeaves untilPlaneswalk =>
    let untilS :=
      if untilPlaneswalk then " until a player planeswalks"
      else if untilSrcLeaves then s!" until {ctx.selfRef} leaves the battlefield"
      else match untilP? with
        | some p => s!" until {printPossessivePlayer ctx targets p} next turn"
        | none => ""
    applyCap ctx s!"{printObjRef ctx targets objs anaphor0} phases out{untilS}"
  | .phaseIn objs =>
    applyCap ctx s!"{printObjRef ctx targets objs anaphor0} phases in"
  | .chooseCounterModify objs allowAdd allowRemove optional =>
    let subj := printObjRef ctx targets objs anaphor0
    if allowAdd && allowRemove then
      applyCap ctx s!"choose a counter on {subj}. Remove that counter from that permanent or card or put another of those counters on it"
    else if allowAdd && optional then
      applyCap ctx s!"choose a counter on {subj}. You may put an additional counter of that kind on it"
    else if allowAdd then
      applyCap ctx s!"choose a counter on {subj}. Put an additional counter of that kind on it"
    else
      applyCap ctx s!"choose a counter on {subj}. Remove that counter from it"
  | .setAttacking objs defender =>
    applyCap ctx s!"{printObjRef ctx targets objs anaphor0} is attacking {printPlayerRef ctx targets defender anaphor0}"
  | .setDesignation objs tag val =>
    let subj := printObjRef ctx targets objs anaphor0
    let base :=
      match tag, val with
      | .prepared, true => s!"{subj} becomes prepared"
      | .prepared, false => s!"{subj} becomes unprepared"
      | .harnessed, true => s!"harness {subj}"
      | .harnessed, false => s!"unharness {subj}"
      | .goaded, true => s!"goad {subj}"
      | .goaded, false => s!"{printEachObj ctx targets objs anaphor0} is no longer goaded"
      | .ringBearer, _ => s!"{subj} becomes your Ring-bearer"
      | .saddled, true => s!"{subj} becomes saddled"
      | .saddled, false => s!"{subj} is no longer saddled"
      | .solved, true => s!"{subj} becomes solved"
      | .solved, false => s!"{subj} is no longer solved"
      | .suspected, true => s!"suspect {subj}"
      | .suspected, false => s!"{subj} is no longer suspected"
      | .monstrous, true => s!"{subj} becomes monstrous"
      | .monstrous, false => s!"{subj} is no longer monstrous"
      | .classLevel n, _ => s!"{subj}'s level becomes {n}"
      | .echoUnpaid, true => s!"{subj}'s echo cost becomes unpaid"
      | .echoUnpaid, false => s!"{subj}'s echo cost is paid"
      | .renowned, true => s!"{subj} becomes renowned"
      | .renowned, false => s!"{subj} is no longer renowned"
    applyCap ctx base
  | .removeFromCombat objs =>
    applyCap ctx s!"remove {printObjRef ctx targets objs anaphor0} from combat"
  | .noteActivationManaType _ =>
    applyCap ctx "note the type of mana spent to pay this activation cost"
  | .assimilate objs ch? link =>
    let linkS := if link then s!" (linked to {ctx.selfRef})" else ""
    let base := match ch? with
      | some ch => s!"assimilate {printMoveChoice ctx targets ch} among {printObjRef ctx targets objs anaphor0}{linkS}"
      | none => s!"assimilate {printObjRef ctx targets objs anaphor0}{linkS}"
    applyCap ctx base
  | .reselectAttackTarget objs opt =>
    let mayS := if opt then "you may " else ""
    applyCap ctx s!"{mayS}reselect which player or permanent {printObjRef ctx targets objs anaphor0} is attacking"
  | .setAttackTarget attackers targetPlayer =>
    let pS := printPlayerRef ctx targets targetPlayer anaphor0
    let seen1 := mergeSlots anaphor0 (playerMentionedSlots targetPlayer)
    let aS := printObjRef { ctx with plural := true } targets attackers seen1
    applyCap ctx s!"choose {pS} and {aS}. Those creatures are now attacking that player"
  | .shareKeywords fromSc toObjs kws dur =>
    let kwNames := kws.toList.map KeywordTag.oracleName
    let toS := printObjRef { ctx with plural := true } targets toObjs anaphor0
    let durS := toOracleStr dur { ctx with capitalize := false }
    let fromS := toOracleStr fromSc { ctx with plural := false, capitalize := false }
    applyCap ctx s!"{toS} gain shared {String.intercalate ", " kwNames} {durS} if {indefinite fromS} {fromS} has it"
  | .monstrosity _ n =>
    applyCap ctx s!"monstrosity {printVal ctx n}"
  | .regenerate objs =>
    applyCap ctx s!"regenerate {printObjRef ctx targets objs anaphor0}"
  | .detain objs =>
    applyCap ctx s!"detain {printObjRef ctx targets objs anaphor0}"
  | .evolve obj | .train obj | .mentor obj =>
    applyCap ctx s!"put a +1/+1 counter on {printObjRef ctx targets obj anaphor0}"
  | .earthbend _ counters =>
    match counters with
    | .const _ | .chosenX | .eventAmount =>
      applyCap ctx s!"earthbend {printVal ctx counters}"
    | _ =>
      applyCap ctx s!"earthbend X, where X is {printVal ctx counters}"
  | .endure objs amt =>
    let objS := printObjRef ctx targets objs anaphor0
    match amt with
    | .const _ | .chosenX | .eventAmount =>
      applyCap ctx s!"{objS} endures {printVal ctx amt}"
    | _ =>
      applyCap ctx s!"{objS} endures X, where X is {printVal ctx amt}"
  | .putCounterPerColor pred kind winIf? =>
    let noun := toOracleStr pred { ctx with plural := false, capitalize := false }
    let pluralNoun := toOracleStr pred { ctx with plural := true, capitalize := false }
    let base := s!"for each color, put {kind.countersPhrase 1} on {indefinite noun} {noun} of that color"
    let winS := match winIf? with
      | some n => s!". If you put {kind.oracleName} counters on {englishNumber n} {pluralNoun} this way, you win the game"
      | none => ""
    applyCap ctx s!"{base}{winS}"
  | .cumulativeUpkeep cost =>
    applyCap ctx s!"put an age counter on {ctx.selfRef}, then sacrifice it unless you pay {cost.toInlinePhrase} for each age counter on it"
  | .exploit =>
    applyCap ctx "you may sacrifice a creature"
  | .pairSoulbond none =>
    applyCap ctx s!"you may pair {ctx.selfRef} with another unpaired creature you control"
  | .pairSoulbond (some partner) =>
    applyCap ctx s!"you may pair {ctx.selfRef} with {printObjRef ctx targets partner anaphor0}"
  | .indicate objs =>
    applyCap ctx s!"indicate {printObjRef ctx targets objs anaphor0}"
  | .writeTypeToBuddyList obj =>
    applyCap ctx s!"write one of {printObjRef ctx targets obj anaphor0}'s creature types on your buddy list"
  | .becomeBlockedBy attackers blocker =>
    applyCap ctx s!"{printObjRef ctx targets attackers anaphor0} becomes blocked by {printObjRef ctx targets blocker anaphor0}"
  | .hostAtRealm creature realm =>
    applyCap ctx s!"host {printObjRef ctx targets creature anaphor0} at {printObjRef ctx targets realm anaphor0}"
  | .swapEquipmentWithHand equip =>
    applyCap ctx s!"exchange {printObjRef ctx targets equip anaphor0} with an Equipment card in your hand"
  | .swapAuraWithHand aura =>
    applyCap ctx s!"exchange {printObjRef ctx targets aura anaphor0} with an Aura card in your hand"
  | .spellEntersWithCounters spell ctrs cnt? =>
    match cnt? with
    | some nExpr =>
      let kS := match ctrs[0]? with | some k => k.oracleName | none => "+1/+1"
      applyCap ctx s!"{printObjRef ctx targets spell anaphor0} enters with X additional {kS} counters on it, where X is {printVal ctx nExpr}"
    | none =>
      let ctrS := String.intercalate " and " (ctrs.toList.map fun k => k.countersPhrase 1)
      applyCap ctx s!"{printObjRef ctx targets spell anaphor0} enters with an additional {ctrS} on it"
  | .changeRoomDoor objs mode =>
    let subj := printObjRef ctx targets objs anaphor0
    let verb := match mode with
      | .unlock => "unlock a locked door of"
      | .lock => "lock an unlocked door of"
      | .lockOrUnlock => "lock or unlock a door of"
    applyCap ctx s!"{verb} {subj}"
  | .revealAndMayTurnFaceUp objs creatureOnly =>
    let subj := printObjRef ctx targets objs anaphor0
    if creatureOnly then
      applyCap ctx s!"reveal {subj}. If it's a creature card, you may turn it face up"
    else
      applyCap ctx s!"reveal {subj}. You may turn it face up"
  | .removeAllCountersFromTarget slot =>
    let tgtS := printSlotRef targets slot "target permanent or opponent"
    applyCap ctx s!"remove all counters from {tgtS}"
  | .moveAuraToAnotherSameController aura =>
    applyCap ctx s!"attach {printObjRef ctx targets aura anaphor0} to another permanent with the same controller"
  | .healDamage objs amount? passive =>
    let subj := printObjRef ctx targets objs anaphor0
    match amount? with
    | none =>
      if passive then
        applyCap ctx s!"all damage already dealt to {subj} is healed"
      else
        applyCap ctx s!"heal all damage already dealt to {subj}"
    | some amt =>
      let amtS := printVal ctx amt
      if passive then
        applyCap ctx s!"{amtS} damage already dealt to {subj} is healed"
      else
        applyCap ctx s!"heal {amtS} damage already dealt to {subj}"
  | .exert objs actor? =>
    let subj := printObjRef ctx targets objs anaphor0
    let base := match actor? with
      | none | some .you => s!"exert {subj}"
      | some .opponents => s!"each opponent exerts {subj}"
      | some .eachPlayer => s!"each player exerts {subj}"
      | some p => s!"{printPlayerRef ctx targets p anaphor0} exerts {subj}"
    applyCap ctx base
  | .removeCountersFromTarget slot kind? cnt =>
    let tgtS := printSlotRef targets slot "target permanent or opponent"
    let whatS := match kind?, cnt with
      | none, .exact (.const 1) => "a counter"
      | some k, .exact (.const 1) => k.countersPhrase 1
      | none, c => s!"{printExprCount ctx c} counters"
      | some k, c => s!"{printExprCount ctx c} {k.oracleName} counters"
    applyCap ctx s!"remove {whatS} from {tgtS}"

private def printDamageOp (ctx : PrintCtx) (targets : TargetSpec)
    (op : DamageOp) (anaphor0 : Array Nat) : String :=
  match op with
  | .deal src to amt flags =>
    match flags.divided, amt with
    | true, .ifCastPred p tv ev =>
      let srcS := printObjRef { ctx with capitalize := false } targets src anaphor0
      let divS :=
        match targets.slots[0]? with
        | some slot =>
          if slot.domain == TargetDomain.anyTarget .any && slot.count == CountRange.anyNumber then
            " divided as you choose among any number of targets"
          else s!" divided as you choose among {slot.renderOracle { ctx with capitalize := false }}"
        | none => " divided as you choose among any number of targets"
      let condS := toOracleStr (Condition.castPred p) { ctx with capitalize := false }
      applyCap ctx s!"{srcS} deals {printVal ctx ev} damage{divS}. If {condS}, it deals {printVal ctx tv} damage divided as you choose among those permanents and/or players instead"
    | _, _ =>
    let possOf (obj : ObjectExpr) : String :=
      if obj == src then "its" else s!"{printObjRef ctx targets obj anaphor0}'s"
    let amtS :=
      match amt with
      | .objectStat .power obj => s!"damage equal to {possOf obj} power"
      | .binary .mul (.const 2) (.objectStat .power obj) =>
        s!"damage equal to twice {possOf obj} power"
      | .binary .mul (.const k) (.objectStat .power obj) =>
        s!"damage equal to {k} times {possOf obj} power"
      | .aggregate .sum (.stat .manaValue) .costPaidDiscards =>
        "damage equal to the total mana value of the discarded cards"
      | .stepMetric .countersChanged _ => "that much damage"
      | _ => s!"{printVal ctx amt} damage"
    let divS :=
      if flags.dividedEvenly then
        match targets.slots[0]? with
        | some slot =>
          if slot.domain == .anyTarget .any && slot.count == .anyNumber then
            " divided evenly, rounded down, among any number of targets"
          else
            s!" divided evenly, rounded down, among {slot.renderOracle { ctx with capitalize := false }}"
        | none => " divided evenly, rounded down, among any number of targets"
      else if flags.divided then
        match targets.slots[0]? with
        | some slot =>
          if slot.domain == .anyTarget .any then
            if slot.count == .anyNumber then
              " divided as you choose among any number of targets"
            else
              let maxT := (targets.dividedDamage?.map Prod.snd).getD (max 1 targets.maxTargetCount)
              s!" divided as you choose among {printDividedAmong maxT}"
          else
            s!" divided as you choose among {slot.renderOracle { ctx with capitalize := false }}"
        | none =>
          let maxT := (targets.dividedDamage?.map Prod.snd).getD (max 1 targets.maxTargetCount)
          s!" divided as you choose among {printDividedAmong maxT}"
      else
        let seenAfterSrc := mergeSlots anaphor0 (objMentionedSlots src)
        let toS :=
          match to with
          | .targetSlot i =>
            if src == ObjectExpr.target i then "itself"
            else if seenAfterSrc.contains i then "it"
            else printSlotRef targets i (if i == 0 then "any target" else "that target")
          | .objects o =>
            if o == src then "itself"
            else printEachObj ctx targets o seenAfterSrc
          | .players p => printPlayerRef ctx targets p seenAfterSrc
          | .both o p => s!"{printEachObj ctx targets o seenAfterSrc} and {printPlayerRef ctx targets p seenAfterSrc}"
          | .playerOrControlledPlaneswalker p =>
            s!"{printPlayerRef ctx targets p seenAfterSrc} or a planeswalker that player controls"
          | .defendingTargetOf o =>
            s!"the player or planeswalker {printObjRef ctx targets o seenAfterSrc} is attacking"
          | .allTargets => if !targets.isEmpty then targets.noun else "those targets"
          | .chosenCreatureOrPlayer => "a creature or player of your choice"
        s!" to {toS}"
    let excessS := if flags.excessToController then ". Excess damage is dealt to that creature's controller instead" else ""
    let cantPrev := if flags.cantBePrevented then ". Damage can't be prevented" else ""
    let srcS :=
      match src with
      | .inZones .. => printEachObj ctx targets src anaphor0
      | _ => printObjRef ctx targets src anaphor0
    let base := s!"{srcS} deals {amtS}{divS}{excessS}{cantPrev}"
    applyCap ctx base
  | .dealConditional src branches =>
    let seenAfterSrc := mergeSlots anaphor0 (objMentionedSlots src)
    let renderBranch (c : Condition) (to : RecipientExpr) (amt : ValueExpr) : String :=
      let amtS := s!"{printVal ctx amt} damage"
      let toS :=
        match to with
        | .targetSlot i =>
          if src == ObjectExpr.target i then "itself"
          else if seenAfterSrc.contains i then "it"
          else printSlotRef targets i (if i == 0 then "any target" else "that target")
        | .objects o =>
          if o == src then "itself"
          else printEachObj ctx targets o seenAfterSrc
        | .players p => printPlayerRef ctx targets p seenAfterSrc
        | .both o p => s!"{printEachObj ctx targets o seenAfterSrc} and {printPlayerRef ctx targets p seenAfterSrc}"
        | .playerOrControlledPlaneswalker p =>
          s!"{printPlayerRef ctx targets p seenAfterSrc} or a planeswalker that player controls"
        | .defendingTargetOf o =>
          s!"the player or planeswalker {printObjRef ctx targets o seenAfterSrc} is attacking"
        | .allTargets => if !targets.isEmpty then targets.noun else "those targets"
        | .chosenCreatureOrPlayer => "a creature or player of your choice"
      if c == .all #[] then s!"{amtS} to {toS}"
      else
        let condS := toOracleStr c { ctx with capitalize := false }
        s!"{amtS} to {toS} if {condS}"
    let parts := branches.toList.map fun (c, to, amt) => renderBranch c to amt
    let base := s!"{printObjRef ctx targets src anaphor0} deals {String.intercalate " and " parts}"
    applyCap ctx base
  | .fight a b oneWay useToughness =>
    let aS := printObjRef ctx targets a anaphor0
    let bS := printObjRef ctx targets b anaphor0
    let base :=
      if useToughness then
        if oneWay then s!"{aS} deals damage equal to its toughness to {bS}"
        else s!"choose {aS} and {bS}. Each of those creatures deals damage equal to its toughness to the other"
      else if oneWay then s!"{aS} deals damage equal to its power to {bS}"
      else s!"{aS} fights {bS}"
    applyCap ctx base
  | .pairFights a b =>
    let aS := printObjRef { ctx with capitalize := false } targets a anaphor0
    let bS := printObjRef { ctx with capitalize := false } targets b anaphor0
    applyCap ctx s!"each of {aS} fights a different one of {bS}"
  | .eachDealsPowerTo srcs to =>
    let srcsS := printObjRef { ctx with capitalize := false } targets srcs anaphor0
    let seenAfterSrc := mergeSlots anaphor0 (objMentionedSlots srcs)
    let toS :=
      match to with
      | .targetSlot i =>
        if seenAfterSrc.contains i then "it"
        else printSlotRef targets i (if i == 0 then "any target" else "that target")
      | .objects o => printEachObj ctx targets o seenAfterSrc
      | .players p => printPlayerRef ctx targets p seenAfterSrc
      | .both o p => s!"{printEachObj ctx targets o seenAfterSrc} and {printPlayerRef ctx targets p seenAfterSrc}"
      | .playerOrControlledPlaneswalker p =>
        s!"{printPlayerRef ctx targets p seenAfterSrc} or a planeswalker that player controls"
      | .defendingTargetOf o =>
        s!"the player or planeswalker {printObjRef ctx targets o seenAfterSrc} is attacking"
      | .allTargets => if !targets.isEmpty then targets.noun else "those targets"
      | .chosenCreatureOrPlayer => "a creature or player of your choice"
    applyCap ctx s!"each of {srcsS} deals damage equal to its power to {toS}"
  | .dealDividedAtResolution src ch cands amt =>
    let srcS := printObjRef { ctx with capitalize := false } targets src anaphor0
    let chS := printPlayerRef { ctx with capitalize := false } targets ch anaphor0
    let candsS := printObjRef { ctx with capitalize := false } targets cands anaphor0
    let amtS :=
      match amt with
      | .objectStat .power _ => "damage equal to its power"
      | _ => s!"{printVal ctx amt} damage"
    applyCap ctx s!"{srcS} deals {amtS} divided as {chS} chooses among any number of {candsS}"

private def printLifeOp (ctx : PrintCtx) (targets : TargetSpec)
    (op : LifeOp) (anaphor0 : Array Nat) : String :=
  match op with
  | .gain who amt =>
    let lifePhrase :=
      match amt with
      | .stepMetric .lifeChanged _ => "that much life"
      | .const _ | .chosenX | .eventAmount => s!"{printVal ctx amt} life"
      | .objectStat sk (.target i) =>
        if !anaphor0.contains i && !targets.isEmpty then
          let skS := match sk with | .power => "power" | .toughness => "toughness" | .manaValue => "mana value" | .loyalty => "loyalty" | .defense => "defense" | .powerPlusToughness => "power plus toughness" | .toxicTotal => "total toxic value"
          s!"life equal to the {skS} of {printSlotRef targets i "target"}"
        else s!"life equal to {printVal ctx amt}"
      | _ => s!"life equal to {printVal ctx amt}"
    let base :=
      match who with
      | .you => s!"you gain {lifePhrase}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} gains {lifePhrase}"
    applyCap ctx base
  | .lose who amt =>
    let lifePhrase :=
      match amt with
      | .binary .divCeil (.playerMetric .life w2) (.const 2) =>
        let poss := if who == PlayerExpr.you then "your" else "their"
        if w2 == who then s!"half {poss} life, rounded up" else s!"life equal to {printVal ctx amt}"
      | .binary .divFloor (.playerMetric .life w2) (.const 2) =>
        let poss := if who == PlayerExpr.you then "your" else "their"
        if w2 == who then s!"half {poss} life, rounded down" else s!"life equal to {printVal ctx amt}"
      | .binary .divCeil (.playerMetric .life w2) (.const 3) =>
        let poss := if who == PlayerExpr.you then "your" else "their"
        if w2 == who then s!"a third of {poss} life, rounded up" else s!"life equal to {printVal ctx amt}"
      | .binary .divFloor (.playerMetric .life w2) (.const 3) =>
        let poss := if who == PlayerExpr.you then "your" else "their"
        if w2 == who then s!"a third of {poss} life, rounded down" else s!"life equal to {printVal ctx amt}"
      | .stepMetric .lifeChanged _ => "that much life"
      | .playerMetric .lifeLostThisTurn w2 =>
        if w2 == who then "life equal to the amount of life that player lost this turn"
        else s!"life equal to {printVal ctx amt}"
      | .const _ | .chosenX | .eventAmount | .counterCount _ _ => s!"{printVal ctx amt} life"
      | _ => s!"life equal to {printVal ctx amt}"
    let base :=
      match who with
      | .you => s!"you lose {lifePhrase}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} loses {lifePhrase}"
    applyCap ctx base
  | .set .you (.binary .mul (.playerMetric .life .you) (.const 2)) =>
    applyCap ctx "double your life total"
  | .set who amt =>
    let amtS := printVal ctx amt
    let base :=
      match who with
      | .you => s!"your life total becomes {amtS}"
      | p => s!"{printPlayerRef ctx targets p anaphor0}'s life total becomes {amtS}"
    applyCap ctx base
  | .exchangeWithToughness who obj =>
    let lifeS := s!"{printPossessivePlayer ctx targets who anaphor0} life total"
    let objS := printObjRef ctx targets obj anaphor0
    applyCap ctx s!"exchange {lifeS} with {objS}'s toughness"
  | .exchangePlayers a b =>
    if a == .you then
      applyCap ctx s!"exchange life totals with {printPlayerRef ctx targets b anaphor0}"
    else
      applyCap ctx s!"{printPlayerRef ctx targets a anaphor0} and {printPlayerRef ctx targets b anaphor0} exchange life totals"
  | .redistribute =>
    applyCap ctx "redistribute any number of players' life totals"

private def printPlayerOp (_h : PrintOracleHooks) (ctx : PrintCtx) (targets : TargetSpec)
    (op : PlayerOp) (anaphor0 : Array Nat) : String :=
  match op with
  | .drawCards who amt upTo revealDrawn =>
    let upToS := if upTo then "up to " else ""
    let base :=
      match amt with
      | .aggregate .count .one objs =>
        let eachS := toOracleStr objs { ctx with plural := false, capitalize := false }
        match who with
        | .you => s!"draw {upToS}a card for each {eachS}"
        | p => s!"{printPlayerRef ctx targets p anaphor0} draws {upToS}a card for each {eachS}"
      | .playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const n))) =>
        let gS := s!"for each graveyard with {englishNumber n.toNat} or more cards in it"
        match who with
        | .you => s!"draw {upToS}a card {gS}"
        | p => s!"{printPlayerRef ctx targets p anaphor0} draws {upToS}a card {gS}"
      | .playerMetric .handSize (.target i) =>
        let poss := printPossessivePlayer ctx targets (.target i) anaphor0
        match who with
        | .you => s!"draw {upToS}cards equal to the number of cards in {poss} hand"
        | p => s!"{printPlayerRef ctx targets p anaphor0} draws {upToS}cards equal to the number of cards in {poss} hand"
      | _ =>
        let cardsS0 := match printCountInt amt with
          | some n => cardPhrase n
          | none => s!"{printVal ctx amt} cards"
        let cardsS :=
          match who with
          | .target _ => cardsS0.replace "target player" "that player" |>.replace "target opponent" "that opponent"
          | _ => cardsS0
        match who with
        | .you => s!"draw {upToS}{cardsS}"
        | p => s!"{printPlayerRef ctx targets p anaphor0} draws {upToS}{cardsS}"
    let revS :=
      if !revealDrawn then ""
      else
        let verb := if who == .you then "reveal" else "reveals"
        let pron := if amt == .const 1 then "it" else "them"
        s!" and {verb} {pron}"
    applyCap ctx (base ++ revS)
  | .scry who amt =>
    let base := match who with
      | .you => s!"scry {printVal ctx amt}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} scries {printVal ctx amt}"
    applyCap ctx base
  | .surveil who amt =>
    let base := match who with
      | .you => s!"surveil {printVal ctx amt}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} surveils {printVal ctx amt}"
    applyCap ctx base
  | .fateseal who amt =>
    let amtS := match printCountInt amt with
      | some n => toString n
      | none =>
        match amt with
        | .chosenX => "X"
        | .eventAmount | .stepMetric .. => printVal ctx amt
        | _ => s!"X, where X is {printVal ctx amt}"
    let base := match who with
      | .you => s!"fateseal {amtS}"
      | .opponents => s!"each opponent fateseals {amtS}"
      | .eachPlayer => s!"each player fateseals {amtS}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} fateseals {amtS}"
    applyCap ctx base
  | .inspectLibrary spec =>
    printInspectLibrary ctx targets spec
  | .searchLibrary spec =>
    printSearchLibrary ctx targets spec anaphor0
  | .reveal who objs cnt? atRandom lookOnly =>
    let randS := if atRandom then " at random" else ""
    if lookOnly then
      let whoS := if who == .you then "look at" else s!"{printPlayerRef ctx targets who anaphor0} looks at"
      match objs, cnt? with
      | .inZones { zones := #[.hand], owner := .ofPlayer handP } .anyObject, none =>
        applyCap ctx s!"{whoS} {printPossessivePlayer ctx targets handP anaphor0} hand{randS}"
      | _, _ =>
        let cntS := match cnt? with | some c => s!"{printExprCount ctx c} of " | none => ""
        applyCap ctx s!"{whoS} {cntS}{printObjRef ctx targets objs anaphor0}{randS}"
    else
    let base :=
      match objs, cnt? with
      | .inZones { zones := #[.hand], owner := .ofPlayer who' } .anyObject, none =>
        if who == who' then
          match who with
          | .you => s!"reveal your hand{randS}"
          | p => s!"{printPlayerRef ctx targets p anaphor0} reveals their hand{randS}"
        else
          match who with
          | .you => s!"reveal {printObjRef ctx targets objs anaphor0}{randS}"
          | p => s!"{printPlayerRef ctx targets p anaphor0} reveals {printObjRef ctx targets objs anaphor0}{randS}"
      | .inZones { zones := #[.hand], owner := .ofPlayer who' } .anyObject, some (.exact cnt) =>
        if who == who' then
          match who with
          | .you => s!"reveal a number of cards from your hand equal to {printVal ctx cnt}{randS}"
          | p => s!"{printPlayerRef ctx targets p anaphor0} reveals a number of cards from their hand equal to {printVal ctx cnt}{randS}"
        else
          let cntS := s!"{printExprCount ctx (.exact cnt)} of "
          match who with
          | .you => s!"reveal {cntS}{printObjRef ctx targets objs anaphor0}{randS}"
          | p => s!"{printPlayerRef ctx targets p anaphor0} reveals {cntS}{printObjRef ctx targets objs anaphor0}{randS}"
      | _, _ =>
        let cntS := match cnt? with | some c => s!"{printExprCount ctx c} of " | none => ""
        match who with
        | .you => s!"reveal {cntS}{printObjRef ctx targets objs anaphor0}{randS}"
        | p => s!"{printPlayerRef ctx targets p anaphor0} reveals {cntS}{printObjRef ctx targets objs anaphor0}{randS}"
    applyCap ctx base
  | .shuffle who =>
    let base := match who with
      | .you => "shuffle"
      | p => s!"{printPlayerRef ctx targets p anaphor0} shuffles"
    applyCap ctx base
  | .addMana who mp =>
    let rawS0 := mp.toOracleSentence ctx
    let rawS :=
      match targets.slots[0]?.map (·.domain) with
      | some (.player .opponent) =>
        rawS0.replace "target player's" "target opponent's" |>.replace "target player" "target opponent"
      | _ => rawS0
    let noDot := if rawS.endsWith "." then (rawS.dropEnd 1).copy else rawS
    if who == .you then
      if !ctx.capitalize && noDot.startsWith "Add " then "add " ++ (noDot.drop 4).copy
      else if !ctx.capitalize && noDot.startsWith "Choose " then "choose " ++ (noDot.drop 7).copy
      else noDot
    else
      let whoS :=
        match who with
        | .controllerOf .attachedHost => "its controller"
        | _ => printPlayerRef ctx targets who anaphor0
      let restS := if noDot.startsWith "Add " then (noDot.drop 4).copy else noDot
      applyCap ctx s!"{whoS} adds {restS}"
  | .emptyManaPool who none =>
    let whoS := printPlayerRef ctx targets who anaphor0
    let verb := if who == .you then "lose" else "loses"
    applyCap ctx s!"{whoS} {verb} all unspent mana"
  | .emptyManaPool who (some toWho) =>
    let whoS := printPlayerRef ctx targets who anaphor0
    let verb := if who == .you then "lose" else "loses"
    let anaphor1 :=
      match who with
      | .target i => if anaphor0.contains i then anaphor0 else anaphor0.push i
      | _ => anaphor0
    let toS := printPlayerRef { ctx with capitalize := false } targets toWho anaphor1
    let addVerb := if toWho == .you then "add" else "adds"
    applyCap ctx s!"{whoS} {verb} all unspent mana and {toS} {addVerb} the mana lost this way"
  | .proliferate _ (.const 1) none =>
    applyCap ctx "proliferate"
  | .proliferate _ amt tgt? =>
    let tgtS := match tgt? with | some o => s!" on {printObjRef ctx targets o anaphor0}" | none => ""
    applyCap ctx s!"proliferate {printVal ctx amt} times{tgtS}"
  | .timeTravel who amt =>
    let timesSuffix : String :=
      match printCountInt amt with
      | some 1 => ""
      | some 2 => " twice"
      | some n => s!" {n} times"
      | none =>
        match amt with
        | .chosenX => " X times"
        | .eventAmount | .stepMetric .. => s!" {printVal ctx amt} times"
        | _ => s!" X times, where X is {printVal ctx amt}"
    let base :=
      match who with
      | .you => s!"time travel{timesSuffix}"
      | .opponents => s!"each opponent time travels{timesSuffix}"
      | .eachPlayer => s!"each player time travels{timesSuffix}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} time travels{timesSuffix}"
    applyCap ctx base
  | .learn who amt =>
    let timesSuffix : String :=
      match printCountInt amt with
      | some 1 => ""
      | some 2 => " twice"
      | some n => s!" {n} times"
      | none =>
        match amt with
        | .chosenX => " X times"
        | .eventAmount | .stepMetric .. => s!" {printVal ctx amt} times"
        | _ => s!" X times, where X is {printVal ctx amt}"
    let base :=
      match who with
      | .you => s!"learn{timesSuffix}"
      | .opponents => s!"each opponent learns{timesSuffix}"
      | .eachPlayer => s!"each player learns{timesSuffix}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} learns{timesSuffix}"
    applyCap ctx base
  | .temptWithRing _ =>
    applyCap ctx "the Ring tempts you"
  | .explore objs (.const 1) =>
    applyCap ctx s!"{printObjRef ctx targets objs anaphor0} explores"
  | .explore objs (.const 2) =>
    applyCap ctx s!"{printObjRef ctx targets objs anaphor0} explores twice"
  | .explore objs times =>
    applyCap ctx s!"{printObjRef ctx targets objs anaphor0} explores {printVal ctx times} times"
  | .amass who sub amt =>
    let amtS0 := printVal ctx amt
    let amtS :=
      if anaphor0.contains 0 then
        amtS0.replace "target player" "that player" |>.replace "target opponent" "that opponent"
      else amtS0
    let base := match who with
      | .you => s!"amass {pluralizeName sub.englishName} {amtS}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} amasses {pluralizeName sub.englishName} {amtS}"
    applyCap ctx base
  | .connive objs amt =>
    if amt == .const 1 then
      applyCap ctx s!"{printObjRef ctx targets objs anaphor0} connives"
    else
      applyCap ctx s!"{printObjRef ctx targets objs anaphor0} connives {printVal ctx amt}"
  | .empowerPlaneswalker sub amt =>
    applyCap ctx s!"empower {sub.englishName} {printVal ctx amt}"
  | .discover who amt =>
    let base := match who with
      | .you => s!"discover {printVal ctx amt}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} discovers {printVal ctx amt}"
    applyCap ctx base
  | .setStatus who kind cond? =>
    let condPfx := match cond? with
      | some c => s!"if {toOracleStr c { ctx with capitalize := false }}, "
      | none => ""
    let whoS := printPlayerRef ctx targets who anaphor0
    let base :=
      match kind with
      | .monarch => s!"{condPfx}{whoS} {if who == .you then "become" else "becomes"} the monarch"
      | .winGame => s!"{condPfx}{whoS} {if who == .you then "win" else "wins"} the game"
      | .loseGame => s!"{condPfx}{whoS} {if who == .you then "lose" else "loses"} the game"
      | .designation .citysBlessing => s!"{condPfx}{whoS} {if who == .you then "get" else "gets"} the city's blessing for the rest of the game"
      | .designation .enduringStory => s!"{condPfx}{whoS} {if who == .you then "get" else "gets"} enduring story for the rest of the game"
      | .designation .initiative => s!"{condPfx}{whoS} {if who == .you then "take" else "takes"} the initiative"
    applyCap ctx base
  | .choose _ (.creatureType excl) =>
    if excl.isEmpty then applyCap ctx "choose a creature type"
    else
      let exS := orJoin (excl.toList.map CardSubtype.englishName)
      applyCap ctx s!"choose a creature type other than {exS}"
  | .choose _ .color => applyCap ctx "choose a color"
  | .choose _ .colorOrColorless => applyCap ctx "choose a color or colorless"
  | .choose _ .oddOrEven => applyCap ctx "choose odd or even"
  | .choose _ (.keyword ks recipient? atRandom) =>
    let kwNames := ks.toList.map fun k => KeywordAbility.toOracleStr { capitalize := false } k
    let subj :=
      match recipient? with
      | some obj => printObjRef ctx targets obj anaphor0
      | none =>
        if !anaphor0.contains 0 && !targets.isEmpty then printSlotRef targets 0 "it"
        else "it"
    if atRandom then
      applyCap ctx s!"choose {String.intercalate " or " kwNames} at random. {capitalizeAscii subj} gains that ability until end of turn"
    else
      applyCap ctx s!"{subj} gains your choice of {String.intercalate " or " kwNames} until end of turn"
  | .choose _ .playerWithMostLife =>
    applyCap ctx "choose a player with the most life or tied for most life"
  | .choose _ .cardName =>
    applyCap ctx "choose a card name"
  | .choose _ .landCardName =>
    applyCap ctx "choose a land card name"
  | .choose _ .opponent =>
    applyCap ctx "choose an opponent"
  | .choose who .player =>
    match who with
    | .you => applyCap ctx "choose a player"
    | p => applyCap ctx s!"{printPlayerRef ctx targets p anaphor0} chooses a player"
  | .choose _ (.opponentAtRandom .any) =>
    applyCap ctx "choose an opponent at random"
  | .choose _ (.opponentAtRandom .notAttackedByThisLastCombat) =>
    applyCap ctx s!"choose an opponent at random that {ctx.selfRef} didn't attack during your last combat"
  | .choose _ (.opponentAtRandom p) =>
    applyCap ctx s!"choose an opponent at random who {toOracleStr p { ctx with capitalize := false }}"
  | .choose _ (.numberRange lo hi) =>
    applyCap ctx s!"choose a number between {lo} and {hi}"
  | .choose _ .nonbasicLandType =>
    applyCap ctx "choose a nonbasic land type"
  | .choose _ .basicLandType =>
    applyCap ctx "choose a basic land type"
  | .choose _ (.cardType opts) =>
    if opts.isEmpty then applyCap ctx "choose a card type"
    else
      let optsS := String.intercalate " or " (opts.toList.map CardType.oracleWord)
      applyCap ctx s!"choose {optsS}"
  | .choose _ (.playerAtRandom .any) =>
    applyCap ctx "choose a player at random"
  | .choose _ (.playerAtRandom p) =>
    applyCap ctx s!"choose a player at random who {toOracleStr p { ctx with capitalize := false }}"
  | .choose _ (.creatureCardName _) =>
    applyCap ctx "choose a creature card name"
  | .choose _ .twoPlayers =>
    applyCap ctx "choose two players"
  | .choose _ .landOrNonland =>
    applyCap ctx "choose land or nonland"
  | .choose _ .planeswalkerType =>
    applyCap ctx "choose a planeswalker type"
  | .choose _ .leftOrRight =>
    applyCap ctx "choose left or right"
  | .giveCounters .you .energy (.aggregate .count .one (.inZones .battlefield (.all #[.not (.hasSupertype .basic), .hasType .land, .controlledBy (.ofExpr (.target i))]))) =>
    if targets.slots[i]?.any (·.domain == .player .opponent) then
      applyCap ctx "choose target opponent. You get an amount of {E} equal to the number of nonbasic lands that player controls"
    else
      applyCap ctx s!"you get {printVal ctx (.aggregate .count .one (.inZones .battlefield (.all #[.not (.hasSupertype .basic), .hasType .land, .controlledBy (.ofExpr (.target i))])))} energy counters"
  | .giveCounters who kind amt =>
    let whoS := printPlayerRef ctx targets who anaphor0
    let verb := if who == .you then "get" else "gets"
    let cntS := match printCountInt amt with
      | some n => kind.countersPhrase n
      | none => s!"{printVal ctx amt} {kind.oracleName} counters"
    applyCap ctx s!"{whoS} {verb} {cntS}"
  | .removeCounters who kind? =>
    let whoS := printPlayerRef ctx targets who anaphor0
    let verb := if who == .you then "lose" else "loses"
    let whatS := match kind? with
      | some k => s!"all {k.oracleName} counters"
      | none => "all counters"
    applyCap ctx s!"{whoS} {verb} {whatS}"
  | .doubleCounters who kind? =>
    let whatS := match kind? with
      | some k => s!"{k.oracleName} counters"
      | none => "each kind of counter"
    let whoS := printPlayerRef ctx targets who anaphor0
    let haveVerb := if who == .you then "have" else "has"
    applyCap ctx s!"double the number of {whatS} {whoS} {haveVerb}"
  | .secretNumberBid pf trackAllExtremes =>
    let whoS := if pf == .opponent then "each opponent" else if pf == .any then "each player" else s!"each {toOracleStr pf { ctx with capitalize := false }}"
    if trackAllExtremes then
      applyCap ctx s!"{whoS} secretly chooses a number 0 or greater, then all players reveal those numbers simultaneously and determine the highest and lowest numbers revealed this way"
    else
      applyCap ctx s!"{whoS} secretly chooses a number 0 or greater. Then those numbers are revealed. Choose an opponent with the highest number"
  | .flipCoin who count _ =>
    let coinS := match printCountInt count with
      | some 1 => "a coin"
      | some n => s!"{englishNumber n} coins"
      | none => s!"{printVal ctx count} coins"
    let base := match who with
      | .you => s!"flip {coinS}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} flips {coinS}"
    applyCap ctx base
  | .flipCoinForEach objs _ =>
    let objsS := printObjRef { ctx with plural := false } targets objs anaphor0
    applyCap ctx s!"flip a coin for each {objsS}"
  | .rollDie who sides count =>
    if count == .const 1 then
      let dieName :=
        if sides == 6 then "a six-sided die"
        else if sides == 20 then "a d20"
        else s!"a {sides}-sided die"
      let base := match who with
        | .you => s!"roll {dieName}"
        | p => s!"{printPlayerRef ctx targets p anaphor0} rolls {dieName}"
      applyCap ctx base
    else
      let diePl :=
        if sides == 6 then "six-sided dice"
        else if sides == 20 then "d20s"
        else s!"{sides}-sided dice"
      let base := match who with
        | .you => s!"roll {printVal ctx count} {diePl}"
        | p => s!"{printPlayerRef ctx targets p anaphor0} rolls {printVal ctx count} {diePl}"
      applyCap ctx base
  | .blight who amt =>
    let amtS := match printCountInt amt with | some n => toString n | none => printVal ctx amt
    let base := match who with
      | .you => s!"blight {amtS}"
      | .opponents => s!"each opponent blights {amtS}"
      | .eachPlayer => s!"each player blights {amtS}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} blights {amtS}"
    applyCap ctx base
  | .bolster who amt =>
    let amtS := match printCountInt amt with
      | some n => toString n
      | none =>
        match amt with
        | .chosenX => "X"
        | .eventAmount | .stepMetric .. => printVal ctx amt
        | _ => s!"X, where X is {printVal ctx amt}"
    let base := match who with
      | .you => s!"bolster {amtS}"
      | .opponents => s!"each opponent bolsters {amtS}"
      | .eachPlayer => s!"each player bolsters {amtS}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} bolsters {amtS}"
    applyCap ctx base
  | .chooseObjects ch objs cnt linkToSource atRandom gc? =>
    let chS := match ch with | .you => "choose" | p => s!"{printPlayerRef ctx targets p anaphor0} chooses"
    let linkS := if linkToSource then " (linked)" else ""
    let randS := if atRandom then " at random" else ""
    let gcS := match gc? with
      | some .distinctManaValues => " with different mana values"
      | some .distinctNames => " with different names"
      | some .distinctPowers => " with different powers"
      | some (.minCardTypes n) => s!" with {englishNumber n} or more card types among them"
      | some .sameToughness => " with equal toughness"
      | _ => ""
    match objs, cnt with
    | .inZones zs .anyObject, .exact (.const 1) =>
      if atRandom then
        match printZoneSetPlace ctx targets zs anaphor0 with
        | some place => applyCap ctx s!"{chS} a card at random in {place}{linkS}"
        | none => applyCap ctx s!"{chS} a card{randS} from {printObjRef ctx targets objs anaphor0}{linkS}"
      else
        applyCap ctx s!"{chS} a card from {printObjRef ctx targets objs anaphor0}{linkS}"
    | .inZones _ pred, .anyNumber =>
      let noun := toOracleStr pred { ctx with capitalize := false, plural := true }
      applyCap ctx s!"{chS} any number of {noun}{gcS}{linkS}"
    | .inZones zs pred, .exact (.const n) =>
      let noun :=
        if zs == .battlefield then
          if n == 1 then toOracleStr pred { ctx with capitalize := false, plural := false }
          else toOracleStr pred { ctx with capitalize := false, plural := true }
        else
          if n == 1 then toOracleStr (ObjectFilter.mk zs pred) { ctx with capitalize := false, plural := false }
          else toOracleStr (ObjectFilter.mk zs pred) { ctx with capitalize := false, plural := true }
      let cntS := if n == 1 then s!"{indefinite noun} {noun}" else s!"exactly {englishNumber n.toNat} {noun}"
      applyCap ctx s!"{chS} {cntS}{randS}{gcS}{linkS}"
    | .stepObjects _, .exact (.const 1) =>
      applyCap ctx s!"{chS} a card exiled this way{linkS}"
    | .filter (.stepObjects _) (.all #[.not (.hasType .creature), .not (.hasType .land)]), .exact (.const 1) =>
      applyCap ctx s!"{chS} a noncreature, nonland card from among them{linkS}"
    | .craftedWith src, .exact (.const 1) =>
      let srcS := if src == .this then ctx.selfRef else printObjRef ctx targets src anaphor0
      applyCap ctx s!"{chS} an exiled card used to craft {srcS}{randS}{linkS}"
    | _, _ =>
      let cntS := match cnt with
        | .exact (.const n) => s!"exactly {englishNumber n.toNat}"
        | _ => printExprCount ctx cnt
      applyCap ctx s!"{chS} {cntS} from among {printObjRef ctx targets objs anaphor0}{randS}{gcS}{linkS}"
  | .chooseOnePerPlayerThenSacrificeUnshared _ _ =>
    applyCap ctx "for each player, you choose a creature that player controls. Then each player sacrifices all other creatures they control that don't share a creature type with the chosen creature they control"
  | .chooseOnePerSubtype _ _ pool =>
    let noun := toOracleStr pool.pred { ctx with plural := false, capitalize := false }
    let noun := if noun.isEmpty then "permanent" else noun
    applyCap ctx s!"choose {indefinite noun} {noun} of each basic land type"
  | .clash who withOpp =>
    let oppS := match withOpp with
      | .chosenBy .you (.exact 1) { relation := .opponent, pred := .any } => "an opponent"
      | p => printPlayerRef ctx targets p anaphor0
    let base := match who with
      | .you => s!"clash with {oppS}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} clashes with {oppS}"
    applyCap ctx base
  | .airbend objs =>
    let isAllOtherCreatures : Bool :=
      objs == .inZones .battlefield (.all #[.hasType .creature, .otherThan (.target 0)]) ||
      objs == .inZones .battlefield (.all #[.otherThan (.target 0), .hasType .creature])
    if isAllOtherCreatures && !anaphor0.contains 0 && !targets.isEmpty then
      applyCap ctx s!"choose {printSlotRef targets 0 "target creature"}, then airbend all other creatures"
    else
      applyCap ctx s!"airbend {printObjRef ctx targets objs anaphor0}"
  | .chooseSubsetTotalPowerThenSacrificeRest maxPower =>
    applyCap ctx s!"each player chooses any number of creatures they control with total power {maxPower} or less, then sacrifices all other creatures they control"
  | .choosePartyThenSacrificeRest who =>
    if who == .eachPlayer then
      applyCap ctx "each player chooses a party from among creatures they control, then sacrifices the rest"
    else if who == .you then
      applyCap ctx "choose a party from among creatures you control, then sacrifice the rest"
    else
      let whoS := printPlayerRef ctx targets who anaphor0
      applyCap ctx s!"{whoS} chooses a party from among creatures they control, then sacrifices the rest"
  | .eachPlayerChoosesThenExile filter maxPerPlayer destroyInstead startWithNextOpp ownControlOnly exactCount untilSourceLeaves phaseOutUnchosen =>
    let noun := toOracleStr filter { ctx with plural := maxPerPlayer != 1, capitalize := false }
    if phaseOutUnchosen then
      let cntS := if maxPerPlayer == 1 then s!"up to one {noun}" else s!"up to {englishNumber maxPerPlayer} {noun}"
      applyCap ctx s!"starting with you, each player chooses {cntS} they control. All permanents other than {ctx.selfRef} that weren't chosen this way phase out"
    else if ownControlOnly && !destroyInstead then
      let cntS :=
        if exactCount then
          if maxPerPlayer == 1 then s!"{indefinite noun} {noun}" else s!"{englishNumber maxPerPlayer} {noun}"
        else
          if maxPerPlayer == 1 then s!"up to one {noun}" else s!"up to {englishNumber maxPerPlayer} {noun}"
      let untilS := if untilSourceLeaves then s!" until {ctx.selfRef} leaves the battlefield" else ""
      applyCap ctx s!"each player chooses {cntS} they control. Exile them{untilS}"
    else
      let startS := if startWithNextOpp then "starting with the next opponent in turn order" else "starting with you"
      if destroyInstead then
        let art := if maxPerPlayer == 1 then s!"{indefinite noun} {noun}" else s!"up to {englishNumber maxPerPlayer} {noun}"
        let verb := if startWithNextOpp then "chooses" else "may choose"
        applyCap ctx s!"{startS}, each player {verb} {art} you don't control. Destroy each permanent chosen this way"
      else
        let cntS := if maxPerPlayer == 1 then s!"up to one {noun}" else s!"up to {englishNumber maxPerPlayer} {noun}"
        applyCap ctx s!"{startS}, each player chooses {cntS} from among permanents your opponents control, then exiles those permanents"
  | .chooseLinkedObject source filter =>
    let noun := toOracleStr filter { ctx with plural := false, capitalize := false }
    applyCap ctx s!"choose {indefinite noun} {noun} exiled with {printObjRef ctx targets source anaphor0}"
  | .discardHandThenDrawDelta who delta =>
    let deltaS :=
      if delta < 0 then s!" minus {englishNumber (-delta).toNat}"
      else if delta > 0 then s!" plus {englishNumber delta.toNat}"
      else ""
    let base :=
      if who == .any then
        s!"each player discards all the cards in their hand, then draws that many cards{deltaS}"
      else if who == .opponent then
        s!"each opponent discards all the cards in their hand, then draws that many cards{deltaS}"
      else if who == .you then
        s!"discard your hand, then draw that many cards{deltaS}"
      else
        s!"each {toOracleStr who { ctx with capitalize := false }} discards all the cards in their hand, then draws that many cards{deltaS}"
    applyCap ctx base
  | .mutualTopCardRevealLifeLoss players =>
    applyCap ctx s!"{printPlayerRef ctx targets players anaphor0} each reveal the top card of their library. They each lose life equal to the mana value of the card revealed by the other player. Then they each put the card they revealed into their hand"
  | .chooseUpToThenSacrificeRest filter maxKeep destroyInstead destroyFilter? =>
    let noun := toOracleStr filter { ctx with plural := maxKeep != 1, capitalize := false }
    let numS := if maxKeep == 1 then "a" else englishNumber maxKeep
    if destroyInstead then
      let destF := destroyFilter?.getD filter
      let nounPl :=
        if destF == .anyObject then "permanents"
        else toOracleStr destF { ctx with plural := true, capitalize := false }
      applyCap ctx s!"each player chooses {numS} {noun} they control. Destroy all other {nounPl}"
    else
      applyCap ctx s!"each player chooses {numS} {noun} they control, then sacrifices the rest"
  | .eachDiscardOrSacrifice players cardPred permPred =>
    let whoS := String.intercalate " and " (players.toList.map (fun p => printPlayerRef ctx targets p anaphor0))
    let cardS :=
      if cardPred == .anyObject then "a card"
      else
        let s := toOracleStr cardPred { ctx with plural := false, capitalize := false }
        s!"{indefinite s} {s} card"
    let permS :=
      if permPred == .anyObject then "a permanent"
      else
        let s := toOracleStr permPred { ctx with plural := false, capitalize := false }
        s!"{indefinite s} {s}"
    applyCap ctx s!"{whoS} each discard {cardS} or sacrifice {permS}"
  | .eachOpponentChoosesDistinctToBattlefield zs pred =>
    let pS := toOracleStr (ObjectFilter.mk zs pred) { ctx with plural := false, capitalize := false }
    applyCap ctx s!"each opponent chooses {indefinite pS} {pS} that hasn't been chosen this way. Put each card chosen this way onto the battlefield under your control"
  | .eachMayDiscardHandAndDraw drawCount opponentsOnly =>
    let whoS := if opponentsOnly then "each opponent" else "each player"
    let cardW := if drawCount == 1 then "a card" else s!"{englishNumber drawCount} cards"
    applyCap ctx s!"{whoS} may discard their hand and draw {cardW}"
  | .modifySpeed who delta minSpeed =>
    let poss := printPossessivePlayer ctx targets who anaphor0
    if delta < 0 then
      let amt := (-delta).toNat
      let minS := if minSpeed > 0 then s!". This effect can't reduce {poss} speed below {minSpeed}" else ""
      applyCap ctx s!"reduce {poss} speed by {amt}{minS}"
    else
      applyCap ctx s!"increase {poss} speed by {delta.toNat}"
  | .separatePermanentsAndSacrificePile owner _ =>
    let whoS := printPlayerRef ctx targets owner anaphor0
    applyCap ctx s!"separate all permanents {whoS} controls into two piles. That player sacrifices all permanents in the pile of their choice"
  | .anyOpponentMayTakeDamage src amt =>
    let srcS := printObjRef ctx targets src anaphor0
    let amtS := printVal ctx amt
    applyCap ctx s!"any opponent may have {srcS} deal {amtS} damage to them"
  | .revealTopOpponentMayMillForDamage src who =>
    let srcS := printObjRef { ctx with capitalize := false } targets src anaphor0
    let (poss, whoPut) :=
      if who == .you then ("your", "you")
      else
        let wS := printPlayerRef ctx targets who anaphor0
        (s!"{wS}'s", wS)
    applyCap ctx s!"reveal the top card of {poss} library. Any opponent may have {whoPut} put that card into {poss} graveyard. If a player does, {srcS} deals damage to that player equal to that card's mana value. Otherwise, put that card into {poss} hand"
  | .anyOpponentMaySacrifice pred =>
    let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
    applyCap ctx s!"any opponent may sacrifice {indefinite pS} {pS} of their choice"
  | .killingWave sc lifeCost =>
    let scS := toOracleStr sc { ctx with plural := false, capitalize := false }
    let lifeS := printVal ctx lifeCost
    applyCap ctx s!"for each {scS}, its controller sacrifices it unless they pay {lifeS} life"
  | .limDulsVault _ lookCnt lifeCost =>
    applyCap ctx s!"look at the top {englishNumber lookCnt} cards of your library. As many times as you choose, you may pay {lifeCost} life, put those cards on the bottom of your library in any order, then look at the top {englishNumber lookCnt} cards of your library. Then shuffle and put the last cards you looked at this way on top in any order"
  | .planeswalk =>
    applyCap ctx "planeswalk"
  | .mergeTopTwoIntoMdfcToHand who =>
    let poss := printPossessivePlayer ctx targets who anaphor0
    applyCap ctx s!"look at the top two cards of {poss} library, merge them into a modal double-faced card, and put it into {poss} hand"
  | .chooseRandomDigits cnt =>
    applyCap ctx s!"choose a {cnt}-digit number at random"
  | .crossOutDigitAndCheckWin obj =>
    applyCap ctx s!"cross out an uncrossed digit on {ctx.selfRef} equal to {printObjRef ctx targets obj anaphor0}'s mana value, draw a card, and if all digits are crossed out, you win the game"
  | .passTheBall =>
    applyCap ctx "your team may pass the ball"
  | .manifestDread who times =>
    let timesS := match printCountInt times with
      | some 1 => ""
      | some n => s!" {englishNumber n} times"
      | none => s!" {printVal ctx times} times"
    let base := match who with
      | .you => s!"manifest dread{timesS}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} manifests dread{timesS}"
    applyCap ctx base
  | .opponentPicksOneOfTwoTargets dmg =>
    let tgtS := if !anaphor0.contains 0 && !targets.isEmpty then targets.noun else "two target creatures controlled by the same opponent"
    applyCap ctx s!"choose {tgtS}. That player chooses one of those creatures. {capitalizeAscii ctx.selfRef} deals {printVal ctx dmg} damage to that creature, and the other can't block this turn"
  | .eachMayDiscardOrSacrifice players cardPred permPred =>
    let whoS :=
      if players == .opponent then "each opponent"
      else if players == .any then "each player"
      else s!"each {toOracleStr players { ctx with capitalize := false }}"
    let cardS :=
      if cardPred == .anyObject then "a card"
      else
        let s := toOracleStr cardPred { ctx with plural := false, capitalize := false }
        s!"{indefinite s} {s} card"
    let permS :=
      if permPred == .anyObject then "a permanent"
      else
        let s := toOracleStr permPred { ctx with plural := false, capitalize := false }
        s!"{indefinite s} {s}"
    applyCap ctx s!"{whoS} may sacrifice {permS} of their choice or discard {cardS}"
  | .schemeAction true =>
    applyCap ctx "abandon this scheme"
  | .schemeAction false =>
    applyCap ctx "set that scheme in motion again"
  | .putOnePerCardTypeFromHand src =>
    applyCap ctx s!"for each card type among {printObjRef ctx targets src anaphor0}, you may put a permanent card of that type from your hand onto the battlefield"
  | .parley manaColor lifePerNonland eachDraws investigateInstead =>
    let drawS := if eachDraws then ". Then each player draws a card" else ""
    if investigateInstead then
      applyCap ctx s!"each player reveals the top card of their library. For each nonland card revealed this way, you investigate{drawS}"
    else
      let manaS := match manaColor with
        | .white => "{W}" | .blue => "{U}" | .black => "{B}" | .red => "{R}" | .green => "{G}"
      let lifeS := if lifePerNonland > 0 then s!" and you gain {lifePerNonland} life" else ""
      applyCap ctx s!"each player reveals the top card of their library. For each nonland card revealed this way, add {manaS}{lifeS}{drawS}"
  | .temptingOfferSearch flt dest mods =>
    let fltS := toOracleStr flt { ctx with plural := false, capitalize := false }
    let cardS := s!"{indefinite fltS} {fltS} card"
    let destS := printDestZone ctx targets dest
    let tapS := if mods.tapped then " tapped" else ""
    applyCap ctx s!"search your library for {cardS} and put it {destS}{tapS}. Each opponent may search their library for {cardS} and put it {destS}{tapS}. For each opponent who searches a library this way, search your library for {cardS} and put it {destS}{tapS}. Then each player who searched a library this way shuffles"
  | .eachPlayerMayDrawThenGainLife dc life =>
    let drawS := if dc == 1 then "a card" else s!"{englishNumber dc} cards"
    applyCap ctx s!"each player may draw {drawS}, then each player who drew a card this way gains {life} life"
  | .exileAndCloakPile objs topCnt enterTapped =>
    let objS := printObjRef ctx targets objs anaphor0
    let tapS := if enterTapped then ". They enter tapped" else ""
    if topCnt == .const 0 then
      applyCap ctx s!"exile {objS} in a face-down pile, shuffle that pile, then cloak them{tapS}"
    else
      let cntS := match printCountInt topCnt with
        | some 1 => "the top card"
        | some n => s!"the top {englishNumber n} cards"
        | none => s!"the top {printVal ctx topCnt} cards"
      applyCap ctx s!"exile {objS} and {cntS} of your library in a face-down pile, shuffle that pile, then cloak those cards{tapS}"
  | .selectiveObliteration =>
    applyCap ctx "each player chooses a color. Then exile each permanent unless it's colorless or it's only the color its controller chose"
  | .eachMayExileHandAndDraw drawCount =>
    let amtS :=
      if drawCount == .eventAmount then "the amount of {E} paid this way"
      else printVal ctx drawCount
    applyCap ctx s!"each player may exile their hand and draw a number of cards equal to {amtS}"
  | .revealHandOrTopAndPut who pred =>
    let whoPfx := if who == .you then "" else s!"{printPlayerRef ctx targets who anaphor0} "
    let revVerb := if who == .you then "reveal" else "reveals"
    let poss := if who == .you then "your" else "their"
    let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
    applyCap ctx s!"{whoPfx}{revVerb} a card from {poss} hand or the top card of {poss} library. If you reveal {indefinite pS} {pS} card this way, put it onto the battlefield"
  | .eachMayShuffleHandGraveyardDraw drawCount =>
    let cardW := if drawCount == 1 then "a card" else s!"{englishNumber drawCount} cards"
    applyCap ctx s!"each player may shuffle their hand and graveyard into their library. Each player who does draws {cardW}"
  | .eachDiscardThenDrawIfNot who qualifyingPred =>
    let whoS := printPlayerRef ctx targets who anaphor0
    let predS := toOracleStr qualifyingPred { ctx with plural := false, capitalize := false }
    let cardS :=
      if predS.contains "card" then s!"{indefinite predS} {predS}"
      else if predS.startsWith "with " then s!"a card {predS}"
      else s!"{indefinite predS} {predS} card"
    applyCap ctx s!"{whoS} each discard a card. For each of those opponents who didn't discard {cardS}, draw a card"
  | .willOfTheCouncilExile pred secret upToOne destroyInstead zones dest? =>
    let predS := toOracleStr (ObjectFilter.mk zones pred) { ctx with plural := false, capitalize := false }
    let voteObj := if upToOne then s!"up to one {predS}" else s!"{indefinite predS} {predS}"
    match dest? with
    | some dest =>
      let destS := printDestZone ctx targets dest anaphor0
      if secret then
        applyCap ctx s!"each player secretly votes for {voteObj}, then those votes are revealed. Return each card with the most votes or tied for most votes {destS}"
      else
        applyCap ctx s!"starting with you, each player votes for {voteObj}. Return each card with the most votes or tied for most votes {destS}"
    | none =>
      let verb := if destroyInstead then "Destroy" else "Exile"
      if secret then
        applyCap ctx s!"each player secretly votes for {voteObj}, then those votes are revealed. {verb} each {predS} with the most votes or tied for most votes"
      else
        applyCap ctx s!"starting with you, each player votes for {voteObj}. {verb} each permanent with the most votes or tied for most votes"
  | .resolveRadiation =>
    applyCap ctx "resolve radiation"
  | .secretNumberMatch opp minVal maxVal =>
    let oppS := printPlayerRef ctx targets opp anaphor0
    let nums := if maxVal == minVal + 2 then s!"{minVal}, {minVal + 1}, or {maxVal}" else s!"{minVal} through {maxVal}"
    applyCap ctx s!"you and {oppS} each secretly choose {nums}. Then those choices are revealed"
  | .drawThenDiscardCompareMv other =>
    let otherS := printPlayerRef ctx targets other anaphor0
    applyCap ctx s!"you and {otherS} each draw a card, then discard a card"
  | .collectEvidence who amt? optional =>
    let amtS := match amt? with
      | some v => printVal ctx v
      | none => "X"
    let verb := if who == .you then (if optional then "you may collect evidence" else "collect evidence")
      else s!"{printPlayerRef ctx targets who anaphor0} {if optional then "may collect evidence" else "collects evidence"}"
    applyCap ctx s!"{verb} {amtS}"
  | .secretChooseSubtype opts =>
    let names := opts.toList.map CardSubtype.englishName
    applyCap ctx s!"secretly choose {orJoin names}"
  | .secretChooseOpponent =>
    applyCap ctx "secretly choose an opponent"
  | .eachPlayerMayPutCounters counterKind count goadPut cantAttackYouUntilNextTurn =>
    let cntS := match printCountInt count with
      | some n => counterKind.countersPhrase n
      | none => s!"{printVal ctx count} {counterKind.oracleName} counters"
    let tail :=
      if goadPut then ". Goad each creature that had counters put on it this way"
      else if cantAttackYouUntilNextTurn then ". If a player does, creatures that player controls can't attack you or planeswalkers you control until your next turn"
      else ""
    applyCap ctx s!"each player may put {cntS} on a creature they control{tail}"
  | .secretCouncilVoteOtherPlayer damagePerOppVote drawPerYouVote =>
    let drawS := if drawPerYouVote == 1 then "a card" else s!"{englishNumber drawPerYouVote} cards"
    applyCap ctx s!"each player secretly votes for another player, then those votes are revealed. For each vote an opponent received, {ctx.selfRef} deals {damagePerOppVote} damage to that player and each creature that player controls. For each vote you received, draw {drawS}"
  | .secretBinaryChoiceDamage optA optB allADmg allBDmg mixedADmg =>
    applyCap ctx s!"each opponent secretly chooses {optA} or {optB}, then the choices are revealed. If each opponent chose {optA}, {ctx.selfRef} deals {allADmg} damage to each of them. If each opponent chose {optB}, {ctx.selfRef} deals {allBDmg} damage to each of them. Otherwise, {ctx.selfRef} deals {mixedADmg} damage to each opponent who chose {optA}"
  | .eachExilesCardOrPermanent who cardPred permPred =>
    let whoS :=
      if who == .opponent then "each opponent"
      else if who == .any then "each player"
      else s!"each {toOracleStr who { ctx with capitalize := false }}"
    let cardS :=
      if cardPred == .anyObject then "a card"
      else
        let p := toOracleStr cardPred { ctx with plural := false, capitalize := false }
        s!"{indefinite p} {p} card"
    let permS :=
      if permPred == .anyObject then "a permanent"
      else
        let p := toOracleStr permPred { ctx with plural := false, capitalize := false }
        s!"{indefinite p} {p}"
    applyCap ctx s!"{whoS} exiles {cardS} from their hand or {permS} they control"
  | .noteUnusedCreatureType src =>
    let srcS := if src == .this then "this Saga" else printObjRef ctx targets src anaphor0
    applyCap ctx s!"note a creature type that hasn't been noted for {srcS}"
  | .opponentGuessesTopCardKind who =>
    let poss := if who == .you then "your" else printPossessivePlayer ctx targets who anaphor0
    applyCap ctx s!"choose land or nonland. An opponent guesses whether the top card of {poss} library is the chosen kind. Reveal that card"
  | .secretCouncilVotePlayer =>
    applyCap ctx "each player secretly votes for a player, then those votes are revealed. Each player draws a card for each vote they received. Each player who received no votes may put a permanent card from their hand onto the battlefield"
  | .secretCouncilVotePermanentCounters pred ck tapAfter =>
    let predS := toOracleStr pred { ctx with plural := false, capitalize := false }
    let tapS := if tapAfter then ", then tap it" else ""
    applyCap ctx s!"each player secretly votes for {indefinite predS} {predS}, then those votes are revealed. For each permanent with one or more votes, put that many {ck.oracleName} counters on it{tapS}"
  | .eachOpponentExilesGreatestPower cond? =>
    let dmgS :=
      match cond? with
      | some c =>
        let cS := toOracleStr c { ctx with capitalize := false }
        s!". If {cS}, this deals damage to each opponent equal to the power of the creature they exiled"
      | none => ""
    applyCap ctx s!"each opponent exiles a creature with the greatest power among creatures that player controls{dmgS}"
  | .eachPlayerReturnsFromGraveyard maxN =>
    let cntS := if maxN == 1 then "up to one card" else s!"up to {englishNumber maxN} cards"
    applyCap ctx s!"each player returns {cntS} from their graveyard to their hand"
  | .eachOpponentChoosesPermanent pred who =>
    let predS := toOracleStr pred { ctx with plural := false, capitalize := false }
    let whoS := if who == .matching .opponent .any then "each opponent" else "each of those players"
    applyCap ctx s!"{whoS} chooses {indefinite predS} {predS} they control"
  | .mayCastWithSuspendCostFromHand =>
    applyCap ctx "you may cast a spell with suspend from your hand. If you do, pay its suspend cost rather than its mana cost"
  | .seventhDoctorGuess =>
    applyCap ctx "choose a card in your hand. Defending player guesses whether that card's mana value is greater than the number of artifacts you control. If they guessed wrong, you may cast it without paying its mana cost. If you don't cast a spell this way, investigate"
  | .toymakersTrapGuess =>
    applyCap ctx "secretly choose a number between 1 and 5 that hasn't been chosen. If you do, an opponent guesses which number you chose, then you reveal the number you chose. If they guessed wrong, they lose life equal to the number they guessed and you draw a card. If they guessed right, sacrifice this enchantment"
  | .exileHandWithMvSuspend who cardPred optional =>
    let whoPfx := if who == .you then "" else s!"{printPlayerRef ctx targets who anaphor0} "
    let mayS := if optional then (if who == .you then "you may " else "may ") else ""
    let cardS :=
      if cardPred == .anyObject then "a card"
      else if cardPred == .not (.hasType .land) then "a nonland card"
      else
        let p := toOracleStr cardPred { ctx with plural := false, capitalize := false }
        s!"{indefinite p} {p} card"
    let poss := if who == .you then "your" else "their"
    let verb := if !optional && who != .you then "exiles" else "exile"
    applyCap ctx s!"{whoPfx}{mayS}{verb} {cardS} from {poss} hand with a number of time counters on it equal to its mana value. If it doesn't have suspend, it gains suspend"
  | .eachPlayerMayDrawNoAttackNextTurn =>
    applyCap ctx "each player may draw a card. Each opponent who does can't attack you or permanents you control during their next turn"
  | .secretVoteCount optA optB =>
    applyCap ctx s!"each player secretly votes for {optA} or {optB}, then those votes are revealed"
  | .chaosEnsues =>
    applyCap ctx "chaos ensues"
  | .chooseNamedAnchor who options swapExisting =>
    let optA := options.getD 0 "option A"
    let optB := options.getD 1 "option B"
    if swapExisting then
      applyCap ctx s!"each player who last chose {optA} chooses {optB}, and vice versa"
    else
      let optsS := String.intercalate " or " options.toList
      applyCap ctx s!"{printPlayerRef ctx targets who anaphor0} chooses {optsS}"
  | .eachPlayerCopiesLeftCreature grantMenace =>
    let excS := if grantMenace then ", except it has menace" else ""
    applyCap ctx s!"each player chooses a creature controlled by the player to their left. Each player creates a token that's a copy of the creature they chose{excS}"
  | .humanTimeLordMetaCrisis =>
    applyCap ctx "each player chooses one or two creatures they control. Each player creates a token that's a copy of the first creature they chose, except it isn't legendary. Then each player who chose a second creature puts a number of +1/+1 counters on the token they created equal to the power of the second creature they chose"
  | .eachPlayerChoosesCreatureType =>
    applyCap ctx "each player chooses a creature type"
  | .joinForcesPayMana =>
    applyCap ctx "starting with you, each player may pay any amount of mana. Each player draws X cards, where X is the total amount of mana paid this way"
  | .eachExileUntilNonlandAndCast who =>
    let whoS :=
      if who == .controllerOf .allTargets then "each player who controlled one of those permanents"
      else printPlayerRef ctx targets who anaphor0
    applyCap ctx s!"{whoS} exiles cards from the top of their library until they exile a nonland card, then puts the rest on the bottom of their library in a random order. Each player may cast the nonland card they exiled without paying its mana cost"
  | .rollPlanarDie =>
    applyCap ctx "roll the planar die"
  | .planeswalkRevealPlanes cnt keepExisting chaosOnly =>
    if chaosOnly then
      applyCap ctx "reveal cards from the top of your planar deck until you reveal a plane card. Chaos ensues on that plane. Then put all cards revealed this way on the bottom of your planar deck in any order"
    else if keepExisting then
      applyCap ctx "reveal cards from the top of your planar deck until you reveal a plane card. Planeswalk to it, except don't planeswalk away from any plane. Put the rest of the revealed cards on the bottom of your planar deck in any order"
    else
      applyCap ctx s!"reveal cards from the top of your planar deck until you reveal {englishNumber cnt} plane cards. Simultaneously planeswalk to both of them. Put all other cards revealed this way on the bottom of your planar deck in any order"
  | .revealHandChooseAndGraveyardExile who handPred gyPred =>
    let whoS := printPlayerRef ctx targets who anaphor0
    let hpS := toOracleStr handPred { ctx with plural := false, capitalize := false }
    let gpS := toOracleStr gyPred { ctx with plural := false, capitalize := false }
    applyCap ctx s!"{whoS} reveals their hand. You choose {indefinite hpS} {hpS} card from it, then choose {indefinite gpS} {gpS} card from their graveyard. Exile the chosen cards"
  | .twoFaceDownPilesTurnOneUp pileSize chooser chosenDest otherDest =>
    let cntS := englishNumber pileSize
    let chS :=
      if chooser == .opponents then "An opponent"
      else capitalizeAscii (printPlayerRef ctx targets chooser anaphor0)
    let d1S := printDestZone ctx targets chosenDest
    let d2S := printDestZone ctx targets otherDest
    applyCap ctx s!"exile the top {cntS} cards of your library in a face-down pile, then exile the top {cntS} cards of your library in another face-down pile. Look at the cards in each pile, then turn a pile of your choice face up. {chS} chooses one of those piles. Put that pile {d1S} and the other {d2S}"
  | .eachRevealCountPutRest countPred putPred restDest =>
    let cpS := toOracleStr countPred { ctx with plural := true, capitalize := false }
    let ppS :=
      if putPred == .isPermanentCard then "permanent cards"
      else s!"{toOracleStr putPred { ctx with plural := true, capitalize := false }} cards"
    let rdS :=
      match restDest with
      | .graveyard => "into their graveyard"
      | other => printDestZone ctx targets other
    applyCap ctx s!"each player reveals a number of cards from the top of their library equal to the number of {cpS} they control, puts all {ppS} they revealed this way onto the battlefield, and puts the rest {rdS}"

private def printTurnOp (ctx : PrintCtx) (targets : TargetSpec)
    (op : TurnOp) (anaphor0 : Array Nat) : String :=
  match op with
  | .extraTurn who rule? loseAtEndStep count =>
    if who == .you && !loseAtEndStep && count == .const 1 && rule? == some (.player (.skipStep .you .untap)) then
      applyCap ctx "take an extra turn after this one. Skip the untap step of that turn"
    else
    let whoS := match who with | .you => "take" | p => s!"{printPlayerRef ctx targets p anaphor0} takes"
    let rS := match rule? with
      | some r => s!" ({printRuleMod ctx targets none r})"
      | none => ""
    let loseS := if loseAtEndStep then ". At the beginning of that turn's end step, you lose the game" else ""
    let turnPhrase :=
      match count with
      | .const 1 => "an extra turn after this one"
      | .stepMetric .headsCount _ => "an extra turn after this one for each coin that comes up heads"
      | .const n => s!"{englishNumber n.toNat} extra turns after this one"
      | v => s!"{printVal ctx v} extra turns after this one"
    applyCap ctx s!"{whoS} {turnPhrase}{rS}{loseS}"
  | .extraPhase .combat afterCur afterPhase? followedByMain untapAtStart attackerPred? untapAllControlled mainOnly count =>
    let anchorS :=
      match afterPhase? with
      | some .postcombatMain => "after the second main phase this turn, "
      | some ph => s!"after the {ph.englishName} this turn, "
      | none =>
        if afterCur && mainOnly then "after this main phase, "
        else if afterCur then "after this phase, "
        else ""
    let mainS := if followedByMain then " followed by an additional main phase" else ""
    let countS :=
      if count == 1 then "there is an additional combat phase"
      else s!"there are {englishNumber count} additional combat phases"
    let untapS :=
      if untapAllControlled then ". At the beginning of that combat, untap all creatures you control"
      else if untapAtStart then ". At the beginning of that combat, untap all creatures that attacked this turn"
      else ""
    let predS := match attackerPred? with
      | some pred => s!". Only {toOracleStr pred { ctx with plural := true, capitalize := false }} can attack during that combat phase"
      | none => ""
    applyCap ctx s!"{anchorS}{countS}{mainS}{untapS}{predS}"
  | .extraPhase ph afterCur _ _ _ _ _ _ _ =>
    let phName := ph.englishName
    let phSuf := if phName.endsWith "phase" then "" else " phase"
    applyCap ctx s!"{if afterCur then "after this phase, " else ""}there is an additional {phName}{phSuf}"
  | .extraStep st afterCur count afterPhase =>
    if afterPhase then
      let cntS := match printCountInt count with
        | some 1 => "an additional"
        | some n => s!"{englishNumber n} additional"
        | none =>
          if count == ValueExpr.eventAmount then "that many additional"
          else s!"{printVal ctx count} additional"
      let stepWord :=
        if count == ValueExpr.const 1 then st.englishName
        else s!"{st.englishName}s"
      applyCap ctx s!"you get {cntS} {stepWord} after this phase"
    else
      applyCap ctx s!"{if afterCur then "after this step, " else ""}there is an additional {st.englishName}"
  | .endPhase ph =>
    applyCap ctx s!"end the {ph.englishName}"
  | .endTurn =>
    applyCap ctx "end the turn"
  | .skipTurns who count =>
    let whoS := printPlayerRef ctx targets who anaphor0
    let verb := if who == .you then "skip" else "skips"
    let poss := if who == .you then "your" else "their"
    let turnS := match printCountInt count with
      | some 1 => s!"{poss} next turn"
      | some n => s!"{poss} next {englishNumber n} turns"
      | none => s!"{poss} next {printVal ctx count} turns"
    applyCap ctx s!"{whoS} {verb} {turnS}"
  | .skipPhaseNextTurn who phase =>
    let whoS := printPlayerRef ctx targets who anaphor0
    let verb := if who == .you then "skip" else "skips"
    let poss := if who == .you then "your" else "their"
    applyCap ctx s!"{whoS} {verb} all {phase.englishName}s of {poss} next turn"
  | .reverseTurnOrder =>
    applyCap ctx "reverse the game's turn order"
  | .restartGame ke? eu? =>
    let renderKeep (ke : ObjectExpr) : String :=
      if ke == .filter (.linkedExile .this) (.all #[.not (.hasSubtype (.literal .aura)), .isKind .permanentCard]) then
        s!"non-Aura permanent cards exiled with {ctx.selfRef}"
      else printObjRef { ctx with capitalize := false } targets ke anaphor0
    match ke?, eu? with
    | some ke, some eu =>
      let keS := renderKeep ke
      let euS := if eu == .you then "your" else s!"{printPlayerRef { ctx with capitalize := false } targets eu anaphor0}'s"
      applyCap ctx s!"restart the game, leaving in exile all {keS}. Then put those cards onto the battlefield under {euS} control"
    | some ke, none =>
      let keS := renderKeep ke
      applyCap ctx s!"restart the game, leaving in exile all {keS}"
    | none, _ =>
      applyCap ctx "restart the game"

private def printStackOp (ctx : PrintCtx) (targets : TargetSpec)
    (op : StackOp) (anaphor0 : Array Nat) : String :=
  match op with
  | .counterStack objs exileInstead ifPermCastFree ifMatchingToBattlefield? includeAbilities ifAnySpellMayCastFree toHandInstead whileExiledMayCastFree exilePermanentOnly =>
    let exS :=
      if exilePermanentOnly && ifPermCastFree then
        ". If a permanent spell is countered this way, exile it instead of putting it into its owner's graveyard. You may cast that card without paying its mana cost for as long as it remains exiled"
      else if exilePermanentOnly then
        ". If a permanent spell is countered this way, exile it instead of putting it into its owner's graveyard"
      else if exileInstead && whileExiledMayCastFree then
        ". If that spell is countered this way, exile it instead of putting it into its owner's graveyard. You may cast that card without paying its mana cost for as long as it remains exiled"
      else if exileInstead && ifAnySpellMayCastFree then
        ". If that spell is countered this way, exile it instead of putting it into its owner's graveyard, then you may cast it without paying its mana cost"
      else if exileInstead then
        ". If that spell is countered this way, exile it instead of putting it into its owner's graveyard"
      else if toHandInstead then
        ". If that spell is countered this way, put it into its owner's hand instead of into that player's graveyard"
      else if ifAnySpellMayCastFree then
        ". If that spell is countered this way, you may cast it without paying its mana cost"
      else ""
    let castS := if ifPermCastFree && !exilePermanentOnly then ". If it's a permanent card, you may cast it without paying its mana cost" else ""
    let bfS := match ifMatchingToBattlefield? with
      | some pred =>
        let pStr := toOracleStr (ObjectFilter.mk .battlefield pred) { ctx with plural := false, capitalize := false }
        s!". If {indefinite pStr} {pStr} spell is countered this way, put it onto the battlefield under your control instead of into its owner's graveyard"
      | none => ""
    let subjS :=
      if includeAbilities && objs == .inZones .stack (.controlledBy .opponent) then
        "all spells your opponents control and all abilities your opponents control"
      else if includeAbilities && objs == .inZones .stack (.isKind .stackAbility) then
        "all abilities"
      else if includeAbilities && objs == .triggerSubject then
        "that spell or ability"
      else printObjRef ctx targets objs anaphor0
    applyCap ctx s!"counter {subjS}{exS}{castS}{bfS}"
  | .copyStackObject objs copies mayRetarget copier? chooseOne nonlegendary enterMods? forEachOther? allowAbility grantKws fixedTarget? radiateAll addTypes =>
    let subj :=
      if chooseOne then
        match objs with
        | .linkedExile src => s!"a card exiled with {printObjRef ctx targets src anaphor0}"
        | _ => printObjRef ctx targets objs anaphor0
      else
        match objs with
        | .triggerSubject => if allowAbility then "that spell or ability" else "that spell"
        | .linkedExile src => s!"the card exiled with {printObjRef ctx targets src anaphor0}"
        | _ => printObjRef ctx targets objs anaphor0
    if radiateAll then
      let whoS := match copier? with
        | some copier =>
          let copierS := printPlayerRef ctx targets copier anaphor0
          let verb := if copier == PlayerExpr.you then "copy" else "copies"
          s!"{copierS} {verb}"
        | none => "copy"
      applyCap ctx s!"{whoS} {subj} for each other spell, permanent, card not on the battlefield, and/or player the spell could target. Each copy targets a different one of them"
    else if let some f := forEachOther? then
      let fS := toOracleStr f { ctx with plural := false, capitalize := false }
      let whoS := match copier? with
        | some copier =>
          let copierS := printPlayerRef ctx targets copier anaphor0
          let verb := if copier == PlayerExpr.you then "copy" else "copies"
          s!"{copierS} {verb}"
        | none => "copy"
      let whatS := if allowAbility then "that ability" else "that the spell"
      let subjS := if allowAbility && objs == .triggerSubject then "that ability" else subj
      applyCap ctx s!"{whoS} {subjS} for each {fS} {whatS} could target. Each copy targets a different one of those permanents"
    else
    let cntS := match printCountInt copies with
      | some 1 => ""
      | some n => s!" {englishNumber n} times"
      | none => s!" X times, where X is {printVal ctx copies}"
    let nonlegS :=
      let parts :=
        (if nonlegendary then ["the copy isn't legendary"] else []) ++
        (if !addTypes.isEmpty then
          let tyS := String.intercalate " " (addTypes.toList.map CardType.oracleWord)
          [s!"the copy is {indefinite tyS} {tyS} in addition to its other types"]
        else [])
      if parts.isEmpty then "" else s!", except {String.intercalate " and " parts}"
    let emS := match enterMods? with
      | some em =>
        let kwParts := em.grantKeywordsIndefinite.toList.map (KeywordAbility.toOracleStr { capitalize := false })
        let delParts := match em.delayedAction? with
          | some .sacrificeAtEndStep => ["\"At the beginning of the end step, sacrifice this token.\""]
          | some .sacrificeAtYourEndStep => ["\"At the beginning of your end step, sacrifice this permanent.\""]
          | some .exileAtEndStep => ["\"At the beginning of the end step, exile this token.\""]
          | _ => []
        let allParts := kwParts ++ delParts
        if allParts.isEmpty then ""
        else s!". The copy gains {String.intercalate " and " allParts}"
      | none => ""
    let ftS := match fixedTarget? with
      | some ft => s!". The copy targets {printObjRef ctx targets ft anaphor0}"
      | none => ""
    match copier? with
    | some copier =>
      let copierS := printPlayerRef ctx targets copier anaphor0
      let verb := if copier == .you then "copy" else "copies"
      let retS := if mayRetarget then " and may choose new targets for the copy" else ""
      applyCap ctx s!"{copierS} {verb} {subj}{cntS}{nonlegS}{retS}{emS}{ftS}"
    | none =>
      let retS := if mayRetarget then ". You may choose new targets for the copy" else ""
      let gkS := if grantKws.isEmpty then "" else s!". Those spells gain {KeywordAbility.joinedAnd grantKws}"
      applyCap ctx s!"copy {subj}{cntS}{nonlegS}{gkS}{retS}{emS}{ftS}"
  | .chooseNewTargets objs opt fixedTarget? =>
    let mayS := if opt then "you may " else ""
    match fixedTarget? with
    | some ft =>
      applyCap ctx s!"{mayS}change the target of {printObjRef ctx targets objs anaphor0} to {printObjRef ctx targets ft anaphor0}"
    | none =>
      if objs == .inZones .stack (.all #[.otherThan .this, .any #[.isKind .spell, .isKind .stackAbility]]) then
        applyCap ctx s!"{mayS}choose new targets for any number of other spells and/or abilities"
      else
        applyCap ctx s!"{mayS}choose new targets for {printObjRef ctx targets objs anaphor0}"
  | .mayCastOrPlay objs perm =>
    applyCap ctx (printGrantPlayPerm ctx targets (printObjRef ctx targets objs anaphor0) perm anaphor0)
  | .setChosenX objs v =>
    if v == .binary .mul (.const 2) (.spellChosenX objs) then
      applyCap ctx "double the value of X"
    else
      applyCap ctx s!"have the value of X become {printVal ctx v}"
  | .demonstrateCopy objs =>
    applyCap ctx s!"demonstrate copy {printObjRef ctx targets objs anaphor0}"
  | .createNamedCopyAndMayCast opts atRandom freeCast mustCast =>
    let names := opts.toList.map NamedCopyCard.name
    let listS :=
      match names.reverse with
      | [] => ""
      | [a] => a
      | [b, a] => s!"{a} and {b}"
      | last :: restRev => s!"{String.intercalate ", " restRev.reverse}, and {last}"
    let freeS := if freeCast then " without paying its mana cost" else ""
    let castS := if mustCast then s!"Cast the copy{freeS}" else s!"You may cast the copy{freeS}"
    if opts.size == 1 && !atRandom then
      applyCap ctx s!"create a copy of {listS}. {castS}"
    else if atRandom then
      applyCap ctx s!"choose one at random from among {listS}. Create a copy of the chosen card. {castS}"
    else
      applyCap ctx s!"choose a card name that hasn't been chosen from among {listS}. Create a copy of the card with the chosen name. {castS}"
  | .copySagaChapter sagaObj chapter =>
    applyCap ctx s!"copy chapter {chapter} of {printObjRef ctx targets sagaObj anaphor0}"
  | .copyAllSpellsThenOtherAbilities =>
    applyCap ctx "copy all spells you control, then copy all other activated and triggered abilities you control. You may choose new targets for the copies"
  | .temptingOfferCopySpell tgt =>
    let tgtS := printObjRef ctx targets tgt anaphor0
    applyCap ctx s!"choose {tgtS}. Each opponent may copy that spell and may choose new targets for the copy they control. You copy that spell once plus an additional time for each opponent who copied the spell this way. You may choose new targets for the copies you control"
  | .copyForEachChosenTarget spell targetPred costPerTarget =>
    let spellS := if spell == .triggerSubject then "that spell" else printObjRef ctx targets spell anaphor0
    let predS := toOracleStr targetPred { ctx with plural := true, capitalize := false }
    let costS := costPerTarget.toInlinePhrase
    let payS := if costS.startsWith "{" then s!"pay {costS}" else costS
    applyCap ctx s!"you may choose any number of {predS} {spellS} could target and {payS} for each of those creatures. If you do, for each of those creatures, copy {spellS}. The copy targets that creature"

@[noinline] private partial def renderContinuousMod (h : PrintOracleHooks) (ctx : PrintCtx)
    (targets : TargetSpec) (dur : DurationExpr) (anaphor0 : Array Nat)
    (subj : String) (isPlural : Bool) : ContinuousModification → String
  | .modifyPT (.const p) (.const t) =>
    s!"{if isPlural then "get" else "gets"} {signedStat p}/{signedStat t}"
  | .modifyPT .eventAmount .eventAmount =>
    s!"{if isPlural then "get" else "gets"} +1/+1 for each card looked at while scrying this way"
  | .modifyPT (.counterCount (some k) obj) (.counterCount (some k') obj') =>
    if k == k' && obj == obj' then
      s!"{if isPlural then "get" else "gets"} +1/+1 for each {k.oracleName} counter on {printObjRef ctx targets obj anaphor0}"
    else
      s!"{if isPlural then "get" else "gets"} {printSignedValExpr ctx (.counterCount (some k) obj)}/{printSignedValExpr ctx (.counterCount (some k') obj')}"
  | .modifyPT p t =>
    s!"{if isPlural then "get" else "gets"} {printSignedValExpr ctx p}/{printSignedValExpr ctx t}"
  | .doublePower => "double power"
  | .doublePT => "double power and toughness"
  | .triplePT => "triple power and toughness"
  | .switchPT => "switch power and toughness"
  | .grantKeywords ks keepAura =>
    let auraS := if keepAura then ". This effect doesn't remove this Aura" else ""
    let hasQuotedKw := ks.any fun
      | .outlast cs | .reinforce _ cs | .transfigure cs | .transmute cs | .scavenge cs | .offspring cs | .reconfigure cs | .recover cs | .fortify cs | .auraSwap cs | .escape cs => !cs.isManaOnly || cs.isEmpty
      | _ => false
    let kwText :=
      if hasQuotedKw then renderKeywordsAndWards ks
      else KeywordAbility.joinedAnd ks
    s!"{if isPlural then "gain" else "gains"} {kwText}{auraS}"
  | .loseKeywords ks => s!"{if isPlural then "lose" else "loses"} {KeywordAbility.joinedAnd ks}"
  | .grantActivated abs =>
    let parts := abs.toList.map fun ab =>
      let s := h.printActivatedAbility { ctx with capitalize := true } ab
      let sDot := if s.endsWith "." || s.endsWith "\"" then s else s!"{s}."
      s!"\"{sDot.replace "\"" "'"}\""
    s!"{if isPlural then "gain" else "gains"} {String.intercalate " and " parts}"
  | .grantTriggered trs =>
    let parts := trs.toList.map fun ab =>
      let s := h.printTriggeredAbility ab
      let sDot := if s.endsWith "." || s.endsWith "\"" then s else s!"{s}."
      s!"\"{sDot.replace "\"" "'"}\""
    s!"{if isPlural then "gain" else "gains"} {String.intercalate " and " parts}"
  | .grantStatic sas =>
    let renderGrantedStatic : StaticAbility → String
      | .ruleModifying cond? r =>
        s!"\"{(renderRuleMod ctx cond? r targets anaphor0).replace "\"" "'"}\""
      | .replacement cond? spec =>
        s!"\"{(h.renderStaticReplacement ctx cond? spec targets anaphor0).replace "\"" "'"}\""
      | sa =>
        let s := h.printStaticAbility { ctx with capitalize := true } sa
        let sDot := if s.endsWith "." || s.endsWith "\"" then s else s!"{s}."
        s!"\"{sDot.replace "\"" "'"}\""
    let parts := sas.toList.map renderGrantedStatic
    s!"{if isPlural then "gain" else "gains"} {String.intercalate " and " parts}"
  | .copyActivatedFrom src includeTriggered loyaltyOnly excludeMana spendAnyColor =>
    let kindS :=
      if loyaltyOnly then "all loyalty abilities"
      else if includeTriggered then "all activated and triggered abilities"
      else "all activated abilities"
    let exclS := if excludeMana then " except mana abilities" else ""
    let tail :=
      if spendAnyColor then
        ". You may spend mana as though it were mana of any color to activate those abilities"
      else ""
    match src.pred with
    | .sameAs (.target i) =>
      s!"{if isPlural then "gain" else "gains"} {kindS} of {printObjRef ctx targets (.target i) anaphor0}{exclS}{tail}"
    | .isKind .lastChosenBySource =>
      s!"{if isPlural then "have" else "has"} {kindS} of the last chosen card{exclS}{tail}"
    | .isKind .exiledWithSource =>
      s!"{if isPlural then "have" else "has"} {kindS} of the exiled card{exclS}{tail}"
    | _ =>
      s!"{if isPlural then "have" else "has"} {kindS} of {toOracleStr src { ctx with capitalize := false }}{exclS}{tail}"
  | .copyActivatedFromExpr src onceEachTurn =>
    let srcS := toOracleStr src { ctx with capitalize := false }
    let tail := if onceEachTurn then ". You may activate each of those abilities only once each turn" else ""
    s!"{if isPlural then "have" else "has"} each activated ability of {srcS}{tail}"
  | .gainOtherAbilitiesOf src =>
    s!"{if isPlural then "gain" else "gains"} {printObjRef ctx targets src anaphor0}'s other abilities"
  | .setName name =>
    s!"{if isPlural then "are" else "is"} named {name}"
  | .setChosenCardName =>
    s!"{if isPlural then "have" else "has"} the last chosen name"
  | .loseAllAbilities => s!"{if isPlural then "lose" else "loses"} all abilities"
  | .setBasePT (some p) (some t) => s!"{if isPlural then "have" else "has"} base power and toughness {printVal ctx p}/{printVal ctx t}"
  | .setBasePT (some p) none => s!"{if isPlural then "have" else "has"} base power {printVal ctx p}"
  | .setBasePT none (some t) => s!"{if isPlural then "have" else "has"} base toughness {printVal ctx t}"
  | .setBasePT none none => "keeps base power and toughness"
  | .modifyTypes tm =>
    if tm.removeAllCreatureTypes && tm.types.isEmpty && tm.subtypes.isEmpty && tm.supertypes.isEmpty then
      s!"{if isPlural then "lose" else "loses"} all creature types"
    else if tm.supertypes.isEmpty && tm.subtypes.isEmpty && tm.types.isEmpty && !tm.removeTypes.isEmpty then
      let remStr := String.intercalate " or " (tm.removeTypes.toList.map CardType.oracleWord)
      let verb := if isPlural then "aren't" else "isn't"
      s!"{verb} {indefinite remStr} {remStr}"
    else
      s!"{if isPlural then "become" else "becomes"} {printTypeSetMod tm}"
  | .addAllCreatureTypes => s!"{if isPlural then "have" else "has"} all creature types"
  | .addChosenCreatureType => s!"{if isPlural then "become" else "becomes"} the chosen type in addition to its other types"
  | .setChosenCreatureType => s!"{if isPlural then "are" else "is"} the chosen type"
  | .setCreatureTypeFromStep _ => s!"{if isPlural then "become" else "becomes"} the chosen creature type"
  | .setBasicLandTypeFromStep _ => s!"{if isPlural then "become" else "becomes"} the chosen basic land type"
  | .grantEmbalmEqualManaCost => s!"{if isPlural then "gain" else "gains"} embalm"
  | .grantScavengeEqualManaCost => s!"{if isPlural then "gain" else "gains"} scavenge"
  | .grantEncoreEqualManaValue => s!"{if isPlural then "gain" else "gains"} encore \{X}, where X is its mana value"
  | .grantEncoreEqualManaCost => s!"{if isPlural then "gain" else "gains"} encore"
  | .grantEscapeEqualManaCost extraCost => s!"{if isPlural then "gain" else "gains"} escape. The escape cost is equal to its mana cost plus {extraCost.toNotation}"
  | .setChosenBasicLandType => s!"{if isPlural then "are" else "is"} the chosen type"
  | .loseAllLandTypes => s!"{if isPlural then "lose" else "loses"} all land types"
  | .addAllBasicLandTypes => s!"{if isPlural then "are" else "is"} every basic land type in addition to their other types"
  | .addAllLandTypes => s!"{if isPlural then "are" else "is"} every land type in addition to their other types"
  | .modifyColors cm =>
    let colStr :=
      if cm.useChosenColorOnSource then "the chosen color"
      else if cm.useStepColor?.isSome then "the color of your choice"
      else
        let cols := cm.colors.toList.map Color.englishName
        if cols.isEmpty then "colorless"
        else if cols.length == 5 then "all colors"
        else String.intercalate " and " cols
    if cm.mode == .add then
      let addS := if isPlural then "in addition to their other colors" else "in addition to its other colors"
      let verb := if cm.useChosenColorOnSource then (if isPlural then "are" else "is") else (if isPlural then "become" else "becomes")
      s!"{verb} {colStr} {addS}"
    else s!"{if isPlural then "become" else "becomes"} {colStr}"
  | .gainControl w =>
    match w with
    | .you => s!"gain control of {subj}"
    | p => s!"{printPlayerRef ctx targets p anaphor0} gains control of {subj}"
  | .exchangeControl other => s!"exchange control of {subj} and {printObjRef ctx targets other anaphor0}"
  | .becomeCopyOf src mods =>
    let modParts := mods.toList.filterMap h.printCopyModPhrase?
    let mS := if modParts.isEmpty then "" else s!", except {String.intercalate ", " modParts}"
    let srcS :=
      if src == .triggerSubject && !targets.slots.isEmpty then "that object"
      else printObjRef ctx targets src anaphor0
    s!"{if isPlural then "become" else "becomes"} a copy of {srcS}{mS}"
  | .copyLinkedCreatureStatsAndTypes keepSubs =>
    let keepS :=
      match keepSubs.toList with
      | [sub] => s!". It's still {indefinite sub.englishName} {sub.englishName}"
      | _ => ""
    s!"has the power, toughness, and creature types of the last creature card exiled with it{keepS}"
  | .setEnchantRestriction sl =>
    s!"{if isPlural then "gain" else "gains"} \"{lowerFirstAscii (renderEnchant ctx sl)}\""
  | .applyRule (.combat (.cantBeBlocked .self)) => "can't be blocked"
  | .applyRule (.combat (.cantBeBlockedBy .self (.not (.hasKeyword (.simple .haste))))) =>
    "can't be blocked except by creatures with haste"
  | .applyRule (.combat (.cantBeBlockedBy .self bp)) =>
    s!"can't be blocked by {toOracleStr bp { ctx with plural := true, capitalize := false }}"
  | .applyRule (.combat (.cantBlock .self none)) => "can't block"
  | .applyRule (.player (.cantSacrifice .any (.sameAs .this) false)) => "can't be sacrificed"
  | .applyRule (.combat (.goaded .self)) =>
    s!"{if isPlural then "are" else "is"} goaded"
  | .applyRule (.combat (.cantAttackPlayer (.sameAs .this) df pp? incl)) =>
    let dfS := match df with
      | .you => "you"
      | _ => toOracleStr df { ctx with capitalize := false }
    let tgtS := match incl, pp? with
      | true, some pp => s!"{dfS} or {toOracleStr pp { ctx with plural := true, capitalize := false }}"
      | true, none => dfS
      | false, some pp => toOracleStr pp { ctx with plural := true, capitalize := false }
      | false, none => dfS
    s!"can't attack {tgtS}"
  | .applyRule (.combat (.cantBlockMatching (.sameAs .this) ap)) =>
    s!"can't block {toOracleStr ap { ctx with plural := true, capitalize := false }}"
  | .applyRule (.all #[.combat (.cantAttack .self), .combat (.cantBlock .self none)]) => "can't attack or block"
  | .applyRule (.combat (.mustBeBlockedIfAble .self)) => "must be blocked if able"
  | .applyRule (.combat (.mustBeBlockedByMatching .self bp)) =>
    let bpS := toOracleStr bp { ctx with plural := false, capitalize := false }
    s!"must be blocked by {indefinite bpS} {bpS} if able"
  | .applyRule (.combat (.cantBeBlockedUnlessAttackingOwner .self)) =>
    "can't be blocked unless it's attacking its owner or a permanent its owner controls"
  | .applyRule (.game (.cantBecomeTappedExceptAttacking _)) =>
    "can't become tapped unless they're being declared as attackers"
  | .applyRule (.combat (.maxBlockers .self n)) =>
    s!"can't be blocked by more than {englishNumber n} creature(s)"
  | .applyRule (.combat (.mustBlockIfAble .self)) =>
    if dur == .untilEndOfTurn then s!"{if isPlural then "block" else "blocks"} this turn if able"
    else s!"{if isPlural then "block" else "blocks"} if able"
  | .applyRule (.combat (.mustAttackOrBlockIfAble .self)) =>
    if dur == .untilEndOfTurn then s!"{if isPlural then "attack or block" else "attacks or blocks"} this turn if able"
    else s!"{if isPlural then "attack or block" else "attacks or blocks"} if able"
  | .applyRule (.combat (.attacksEachCombatIfAble .self (some who) none none none)) =>
    s!"{if isPlural then "attack" else "attacks"} {printPlayerRef ctx targets who anaphor0} each combat if able"
  | .applyRule (.combat (.attacksEachCombatIfAble .self none none none none false)) =>
    s!"{if isPlural then "attack" else "attacks"} each combat if able"
  | .applyRule (.combat (.attacksEachCombatIfAble .self none none none none true)) =>
    s!"{if isPlural then "attack" else "attacks"} a player each combat if able"
  | .applyRule (.combat (.attackDespiteDefender .self false)) =>
    s!"can attack as though {if isPlural then "they" else "it"} didn't have defender"
  | .applyRule (.combat (.assignCombatDamageByToughness _ false)) =>
    s!"{if isPlural then "assign" else "assigns"} combat damage equal to {if isPlural then "their" else "its"} toughness rather than {if isPlural then "their" else "its"} power"
  | .applyRule r => printRuleMod ctx targets (some dur) r
  | .shareKeywordsFrom src kws =>
    let haveV := if isPlural then "have" else "has"
    let srcS := toOracleStr src { ctx with plural := false, capitalize := false }
    match kws.toList with
    | [] => ""
    | [k] => s!"{haveV} {k.oracleName} as long as {srcS} has {k.oracleName}"
    | k :: rest =>
      let restS := andJoin (rest.map KeywordTag.oracleName)
      s!"{haveV} {k.oracleName} as long as {srcS} has {k.oracleName}. The same is true for {restS}"
  | .copyChosenCraftCard =>
    s!"{if isPlural then "are copies" else "is a copy"} of the chosen card"
  | .replaceSubtypeText ft tt =>
    let fromS := match ft with
      | .literal s => s.englishName
      | .chosenOnSource => "the chosen creature type"
      | .fromStep _ => "one creature type"
      | .anyFromStep _ => "a creature type chosen this way"
    let toS := match tt with
      | .literal s => s.englishName
      | .chosenOnSource => "the chosen creature type"
      | .fromStep _ => "the chosen creature type"
      | .anyFromStep _ => "a creature type chosen this way"
    s!"change the text of {subj} by replacing all instances of {fromS} with {toS}"
  | .all ms => String.intercalate " and " (ms.toList.map (renderContinuousMod h ctx targets dur anaphor0 subj isPlural))

@[noinline] private def printApplyContinuousRule (ctx : PrintCtx) (targets : TargetSpec)
    (dur : DurationExpr) (durSp subj : String) (isPlural : Bool)
    (anaphor0 : Array Nat) (rule : RuleModification) : Option String :=
  match dur, rule with
  | .untilControllersNextUntap, .game (.doesntUntapDuringUntapStep .self) =>
    let verb := if isPlural then "don't" else "doesn't"
    let poss := if isPlural then "their controllers' next untap steps" else "its controller's next untap step"
    some s!"{subj} {verb} untap during {poss}"
  | .untilEndOfCombat, .combat (.attacksEachCombatIfAble .self (some who) none none none) =>
    some s!"{subj} {if isPlural then "attack" else "attacks"} {printPlayerRef ctx targets who anaphor0} this combat if able"
  | .duringNextCombat, .combat (.attacksEachCombatIfAble .self none none none none) =>
    some s!"{subj} {if isPlural then "attack" else "attacks"} that combat if able"
  | _, .combat (.cantAttack .self) =>
    let turnS := if dur == .untilEndOfTurn then " this turn" else durSp
    some s!"{subj} can't attack{turnS}"
  | _, .combat (.cantBeBlocked .self) =>
    let turnS := if dur == .untilEndOfTurn then " this turn" else durSp
    some s!"{subj} can't be blocked{turnS}"
  | _, .combat (.cantBlock .self none) =>
    let turnS := if dur == .untilEndOfTurn then " this turn" else durSp
    some s!"{subj} can't block{turnS}"
  | _, .combat (.mustBlockIfAble .self) =>
    let turnS := if dur == .untilEndOfTurn then " this turn" else durSp
    some s!"{subj} {if isPlural then "block" else "blocks"}{turnS} if able"
  | _, .combat (.mustAttackOrBlockIfAble .self) =>
    let turnS := if dur == .untilEndOfTurn then " this turn" else durSp
    some s!"{subj} {if isPlural then "attack or block" else "attacks or blocks"}{turnS} if able"
  | _, .combat (.attackDespiteDefender .self false) =>
    let turnS := if dur == .untilEndOfTurn then " this turn" else durSp
    let pron := if isPlural then "they" else "it"
    some s!"{subj} can attack{turnS} as though {pron} didn't have defender"
  | _, .combat (.attackDespiteDefender .self true) =>
    let turnS := if dur == .untilEndOfTurn then " this turn" else durSp
    let pron := if isPlural then "they" else "it"
    some s!"{subj} can attack players who attacked you during their last turn{turnS} as though {pron} didn't have defender"
  | _, .combat (.cantBeBlockedBy .self bp) =>
    some s!"{subj} can't be blocked by {toOracleStr bp { ctx with plural := true, capitalize := false }}{durSp}"
  | _, .combat (.goaded .self) =>
    some s!"{subj} {if isPlural then "are" else "is"} goaded{durSp}"
  | _, .combat (.cantAttackPlayer .anyObject df pp? incl) =>
    let dfS := match df with
      | { relation := .anyPlayer, pred := .matchesExpr pe } => printPlayerRef ctx targets pe anaphor0
      | _ => toOracleStr df { ctx with capitalize := false }
    let tgtS :=
      match incl, pp? with
      | true, some pp => s!"{dfS} or {toOracleStr pp { ctx with plural := true, capitalize := false }}"
      | true, none => dfS
      | false, some pp => toOracleStr pp { ctx with plural := true, capitalize := false }
      | false, none => dfS
    some s!"{subj} can't attack {tgtS}{durSp}"
  | _, .game (.cantBecomeUntapped .self) =>
    some s!"{subj} can't become untapped{durSp}"
  | _, .game (.cantBecomeTappedExceptAttacking _) =>
    some s!"{subj} can't become tapped unless they're being declared as attackers{durSp}"
  | _, .game (.doesntUntapDuringUntapStep .self none) =>
    some s!"{subj} doesn't untap during its controller's untap step{durSp}"
  | _, _ => none

@[noinline] private def printApplyContinuousOp (h : PrintOracleHooks) (ctx : PrintCtx)
    (targets : TargetSpec) (dur : DurationExpr) (aff : ObjectExpr)
    (mod : ContinuousModification) (anaphor0 : Array Nat) : String :=
  let affHasOtherTarget0 : Bool :=
    match aff with
    | .inZones _ (.all ps) => ps.any (· == .otherThan (.target 0))
    | .inZones _ (.otherThan (.target 0)) => true
    | _ => false
  let choosePfx :=
    if affHasOtherTarget0 && !anaphor0.contains 0 && !targets.isEmpty then
      s!"choose {printSlotRef targets 0 "target creature"}. "
    else ""
  let anaphor0 := if choosePfx.isEmpty then anaphor0 else mergeSlots anaphor0 #[0]
  let isPlural := match aff with | .inZones _ _ | .union _ => true | _ => false
  let subj :=
    if aff == .inZones .battlefield (.hasType .creature) then "all creatures"
    else if isPlural then printObjRef { ctx with plural := true } targets aff anaphor0
    else printObjRef ctx targets aff anaphor0
  let durS := toOracleStr dur { ctx with capitalize := false }
  let durSp := if durS.isEmpty then "" else s!" {durS}"
  let vGet := if isPlural then "get" else "gets"
  let vBecome := if isPlural then "become" else "becomes"
  let renderMod (m : ContinuousModification) : String :=
    renderContinuousMod h ctx targets dur anaphor0 subj isPlural m
  let twoChosenMutualAttackIdx? : Option Nat :=
    match aff, mod with
    | .inZones zs (.all #[.hasType .creature, .controlledBy (.ofExpr (.target tIdx))]),
      .applyRule (.combat (.attacksEachCombatIfAble .self (some .otherChosenPlayer) none none none false)) =>
      if zs == .battlefield && !anaphor0.contains tIdx then
        match targets.slots[tIdx]? with
        | some sl =>
          match sl.domain with
          | .player _ => if sl.count == .exact 2 then some tIdx else none
          | _ => none
        | none => none
      else none
    | _, _ => none
  let base :=
    if let some tIdx := twoChosenMutualAttackIdx? then
      let slotS := printSlotRef targets tIdx "two target players"
      s!"choose {slotS}. {capitalizeAscii durS}, each creature they control attacks the other chosen player each combat if able"
    else
    match mod with
    | .applyRule rule =>
      (printApplyContinuousRule ctx targets dur durSp subj isPlural anaphor0 rule).getD
        (if dur == .perpetual then s!"{subj} perpetually {renderMod mod}"
         else s!"{subj} {renderMod mod}{durSp}")
    | .modifyPT (.objectStat .power pObj) (.objectStat .toughness tObj) =>
      if pObj == aff && tObj == aff then s!"double {subj}'s power and toughness{durSp}"
      else s!"{subj} {renderMod mod}{durSp}"
    | .modifyPT (.objectStat .power pObj) (.const 0) =>
      if pObj == aff then s!"double {subj}'s power{durSp}"
      else s!"{subj} {renderMod mod}{durSp}"
    | .modifyPT (.binary .sub (.const 0) pInner) (.binary .sub (.const 0) tInner) =>
      if pInner == tInner && pInner != .chosenX && pInner != .eventAmount then
        s!"{subj} {vGet} -X/-X{durSp}, where X is {printVal ctx pInner}"
      else s!"{subj} {renderMod mod}{durSp}"
    | .modifyPT p t =>
      if p == t && (match p with | .counterCount _ _ => true | _ => false) then
        s!"{subj} {vGet} +X/+X{durSp}, where X is {printVal ctx p}"
      else if dur == .perpetual then s!"{subj} perpetually {renderMod mod}"
      else s!"{subj} {renderMod mod}{durSp}"
    | .doublePower => s!"double the power of {subj}{durSp}"
    | .doublePT => s!"double the power and toughness of {subj}{durSp}"
    | .triplePT => s!"triple the power and toughness of {subj}{durSp}"
    | .switchPT => s!"switch {subj}'s power and toughness{durSp}"
    | .gainControl _ | .exchangeControl _ | .replaceSubtypeText _ _ => s!"{renderMod mod}{durSp}"
    | .grantEmbalmEqualManaCost =>
      let verb := if isPlural then "gain" else "gains"
      s!"{subj} {verb} embalm{durSp}. The embalm cost is equal to its mana cost"
    | .grantScavengeEqualManaCost =>
      let verb := if isPlural then "gain" else "gains"
      s!"{subj} {verb} scavenge{durSp}. The scavenge cost is equal to its mana cost"
    | .grantEncoreEqualManaValue =>
      let verb := if isPlural then "gain" else "gains"
      s!"{subj} {verb} encore \{X}{durSp}, where X is its mana value"
    | .grantEncoreEqualManaCost =>
      let verb := if isPlural then "gain" else "gains"
      s!"{subj} {verb} encore{durSp}. Its encore cost is equal to its mana cost"
    | .grantEscapeEqualManaCost extraCost =>
      let verb := if isPlural then "gain" else "gains"
      s!"{subj} {verb} escape{durSp}. The escape cost is equal to its mana cost plus {extraCost.toNotation}"
    | .all ms =>
      if dur == .untilEndOfTurn || dur == .indefinite then
        match ms.toList with
        | .applyRule (.combat (.cantBlock .self none)) :: .modifyTypes tm :: [] =>
          if hsub : tm.mode == .add && tm.types.isEmpty && tm.supertypes.isEmpty && tm.subtypes.size = 1 then
            let sub := (tm.subtypes[0]'(by simp_all)).englishName
            s!"{subj} can't block this turn and {vBecome} {indefinite sub} {sub} in addition to its other types{durSp}"
          else s!"{subj} {renderMod mod}{durSp}"
        | .modifyTypes tm :: .setBasePT (some p) (some t) :: rest =>
          let sups := tm.supertypes.toList.map Supertype.englishName
          let subs := tm.subtypes.toList.map CardSubtype.englishName
          let tys := tm.types.toList.map CardType.oracleWord
          let words := String.intercalate " " (sups ++ subs ++ tys)
          let tailS :=
            if rest.isEmpty then ""
            else " and " ++ String.intercalate " and " (rest.map renderMod)
          let keepS := if tm.mode == .setKeepCorrelatedNoncreature then " losing other card types and creature types" else ""
          let addS := if tm.mode == .add || tm.mode == .addDedup then " in addition to its other types" else ""
          let pfx := if dur == .untilEndOfTurn then "until end of turn, " else ""
          s!"{pfx}{subj} {vBecome} {indefinite words} {words}{keepS} with base power and toughness {printVal ctx p}/{printVal ctx t}{addS}{tailS}"
        | _ => s!"{subj} {renderMod mod}{durSp}"
      else if dur == .perpetual then s!"{subj} perpetually {renderMod mod}"
      else s!"{subj} {renderMod mod}{durSp}"
    | _ =>
      if dur == .perpetual then s!"{subj} perpetually {renderMod mod}"
      else s!"{subj} {renderMod mod}{durSp}"
  let fullBase := if choosePfx.isEmpty then base else s!"{choosePfx}{capitalizeAscii base}"
  applyCap ctx fullBase

@[noinline] private def printApplyRuleOrReplOp (h : PrintOracleHooks) (ctx : PrintCtx)
    (targets : TargetSpec) (op : InstallEffectOp) (anaphor0 : Array Nat) : String :=
  match op with
  | .applyRule dur rule =>
    let rS := printRuleMod ctx targets (some dur) rule anaphor0
    let seenAfterRule := mergeSlots anaphor0 (ruleModMentionedSlots rule)
    let durS : String :=
      match dur with
      | .untilNextTurnOf p => s!"until {printPossessivePlayer ctx targets p seenAfterRule} next turn"
      | .duringNextTurnOf p => s!"during {printPossessivePlayer ctx targets p seenAfterRule} next turn"
      | .untilEndOfNextTurnOf p => s!"until the end of {printPossessivePlayer ctx targets p seenAfterRule} next turn"
      | .untilNextStepOf p st => s!"until {printPossessivePlayer ctx targets p seenAfterRule} next {st.englishName}"
      | _ => toOracleStr dur { ctx with capitalize := false }
    let leadingDurRule : Bool :=
      match rule with
      | .play (.lookAtTopOfLibrary ..) => true
      | .play (.mayPlayFrom (payLifeInsteadOfMana := true) ..) => true
      | .play (.mayPlayFrom (extraCost? := some _) ..) => true
      | .combat (.attacksEachCombatIfAble _ _ _ (some _) _) => true
      | .combat (.attacksEachCombatIfAble _ _ _ _ (some _)) => true
      | .combat (.attackNearestOpponent _) => true
      | .combat (.attackTax ..) => true
      | .costMod _ (.increaseGeneric _) _ => true
      | _ => false
    let base :=
      match dur with
      | .whileTapped _ | .duringNextTurnOf _ => s!"{durS}, {rS}"
      | _ =>
        if durS.isEmpty || rS.contains durS || (dur == .untilEndOfTurn && rS.contains "this turn") ||
            (dur == .untilEndOfCombat && rS.contains "this combat") ||
            (match rule with | .player (.controlPlayer ..) => true | _ => false) then rS
        else if leadingDurRule then s!"{durS}, {rS}"
        else s!"{rS} {durS}"
    applyCap ctx base
  | .applyReplacement dur spec =>
    let redirChoosePfx :=
      match spec with
      | .redirectDamage _ (.target 0) _ =>
        if !anaphor0.contains 0 && !targets.isEmpty then
          s!"choose {printSlotRef targets 0 "target creature"}. "
        else ""
      | _ => ""
    let anaphRepl := if redirChoosePfx.isEmpty then anaphor0 else mergeSlots anaphor0 #[0]
    let sS := printReplSpecCore h ctx targets spec anaphRepl
    let durS := toOracleStr dur { ctx with capitalize := false }
    let base0 :=
      if durS.isEmpty || sS.contains durS || (dur == .untilEndOfTurn && sS.contains "this turn") ||
          (match spec with | .setSchemeMultiple _ => true | _ => false) then sS
      else if sS.startsWith "if " || (dur == .untilEndOfTurn && sS.contains ", where X is ") then s!"{durS}, {sS}"
      else s!"{sS} {durS}"
    let base := if redirChoosePfx.isEmpty then base0 else s!"{redirChoosePfx}{capitalizeAscii base0}"
    applyCap ctx base
  | _ => ""

@[noinline] private def printCreateDelayedTriggerOp (h : PrintOracleHooks) (ctx : PrintCtx)
    (targets : TargetSpec) (spec : DelayedTriggerSpec) (anaphor0 : Array Nat) : String :=
  let patSlots := trigPatMentionedSlots spec.pattern
  let choosePfx :=
    if patSlots.contains 0 && !anaphor0.contains 0 && !targets.isEmpty then
      s!"choose {printSlotRef targets 0 "target creature"}. "
    else ""
  let anaphEff := if choosePfx.isEmpty then anaphor0 else mergeSlots anaphor0 #[0]
  let clauseS := spec.pattern.renderClause { ctx with capitalize := false } spec.grouping
  let patS := s!"{spec.pattern.defaultWord.toOracleStr} {clauseS}"
  let durS := toOracleStr spec.duration { ctx with capitalize := false }
  let effTargets := if spec.effect.targets.isEmpty then targets else spec.effect.targets
  let effAnaphor := if spec.effect.targets.isEmpty then anaphEff else #[]
  let effS :=
    match spec.effect.body with
    | .seq #[a, b] =>
      let bIsRefl : Bool :=
        match b with
        | .queueReflexiveTrigger .. | .ifCond .. | .bind .. => true
        | _ => false
      if spec.oneShot && spec.duration == DurationExpr.untilEndOfTurn && !bIsRefl then
        let aS := printScopedSemiCore h ctx effTargets a effAnaphor
        let bS := printScopedSemiCore h ctx effTargets b effAnaphor
        s!"{aS} and {bS}"
      else printScopedSemiCore h ctx effTargets spec.effect.body effAnaphor
    | .ifCond cond (inner@(.moveZone ..)) .noop =>
      if spec.interveningIf?.isNone then
        let innerS := printScopedSemiCore h ctx effTargets inner effAnaphor
        let condS := toOracleStr cond { ctx with capitalize := false }
        s!"{innerS} if {condS}"
      else printScopedSemiCore h ctx effTargets spec.effect.body effAnaphor
    | _ => printScopedSemiCore h ctx effTargets spec.effect.body effAnaphor
  let interS := match spec.interveningIf? with
    | some c => s!", if {toOracleStr c { ctx with capitalize := false }}"
    | none => ""
  let base :=
    if spec.oneShot && clauseS.startsWith "you " then
      let dur := if spec.duration == .untilEndOfTurn then " this turn"
                 else if durS.isEmpty then "" else s!" {durS}"
      s!"when you next {clauseS.drop 4}{dur}{interS}, {effS}"
    else if spec.oneShot && spec.pattern == .stepEachEndStep then
      s!"at the beginning of the next end step{interS}, {effS}"
    else if spec.oneShot && spec.pattern == .stepYourEndStep && spec.afterCurrentTurn then
      s!"at the beginning of the end step on your next turn{interS}, {effS}"
    else if spec.oneShot && spec.pattern == .stepYourEndStep then
      s!"at the beginning of your next end step{interS}, {effS}"
    else if spec.oneShot && spec.pattern == .stepEachBeginCombat then
      s!"at the beginning of the next combat this turn{interS}, {effS}"
    else if spec.oneShot && spec.pattern == .stepEachUpkeep && spec.afterCurrentTurn && interS.isEmpty && effS == "draw a card" then
      "draw a card at the beginning of the next turn's upkeep"
    else if spec.oneShot && spec.pattern == .stepEachUpkeep then
      s!"at the beginning of the next upkeep{interS}, {effS}"
    else if spec.oneShot && spec.pattern == .stepYourUpkeep then
      s!"at the beginning of your next upkeep{interS}, {effS}"
    else if spec.oneShot && spec.pattern == .stepYourFirstMain then
      s!"at the beginning of your next first main phase{interS}, {effS}"
    else if spec.oneShot && spec.pattern == .or .stepYourFirstMain (.stepBegins .postcombatMain (.player .you)) then
      let thisTurnS := if spec.duration == .untilEndOfTurn then " this turn" else ""
      s!"at the beginning of your next main phase{thisTurnS}{interS}, {effS}"
    else if spec.oneShot && spec.pattern == .stepBegins .endOfCombat (.player .any) &&
        interS.isEmpty && (match spec.effect.body with
          | .permanent (.transform _) => true
          | .moveZone _ (.hand .owner) .returnToHand _ => true
          | _ => false) then
      s!"{effS} at end of combat"
    else if spec.oneShot && spec.duration == .untilEndOfTurn then
      s!"when {clauseS} this turn{interS}, {effS}"
    else if spec.duration == .untilEndOfTurn then
      s!"until end of turn, {patS}{interS}, {effS}"
    else if spec.duration == .untilEndOfNextTurnOf .you then
      s!"until the end of your next turn, {patS}{interS}, {effS}"
    else if durS.isEmpty then s!"{patS}{interS}, {effS}"
    else s!"{patS} {durS}{interS}, {effS}"
  let fullBase := if choosePfx.isEmpty then base else s!"{choosePfx}{capitalizeAscii base}"
  applyCap ctx fullBase

@[noinline] private def printInstallEffectOp (h : PrintOracleHooks) (ctx : PrintCtx) (targets : TargetSpec)
    (op : InstallEffectOp) (anaphor0 : Array Nat) : String :=
  match op with
  | .applyContinuous dur aff mod =>
    printApplyContinuousOp h ctx targets dur aff mod anaphor0
  | .applyRule .. | .applyReplacement .. =>
    printApplyRuleOrReplOp h ctx targets op anaphor0
  | .createDelayedTrigger spec =>
    printCreateDelayedTriggerOp h ctx targets spec anaphor0

@[noinline] private def printSeqCore
    (recPrint : PrintCtx → TargetSpec → Instruction → Array Nat → String)
    (ctx : PrintCtx) (targets : TargetSpec) (steps : Array Instruction)
    (anaphor0 : Array Nat) : String :=
  let joined :=
    match steps.toList with
    | [.damage (.deal src1 (.targetSlot s0) amt1), .damage (.deal src2 (.targetSlot s1) amt2)] =>
      if src1 == src2 && s0 == 0 && s1 == 1 &&
          targets.slots[0]?.map (·.domain) == some (.anyOf #[.player .opponent, .object .battlefield (.hasType .planeswalker)]) &&
          targets.slots[1]?.map (·.count) == some (.upTo 1) &&
          targets.slots[1]?.map (·.domain) == some (.object .battlefield (.all #[.hasType .creature, .any #[.controlledBy (.ofExpr (.target 0)), .controlledBy (.ofExpr (.controllerOf (.target 0)))]])) then
        let srcS := printObjRef ctx targets src1 anaphor0
        s!"{srcS} deals {printVal ctx amt1} damage to target opponent or planeswalker and {printVal ctx amt2} damage to up to one target creature that player or that planeswalker's controller controls"
      else
        let s0' := recPrint { ctx with capitalize := false } targets (.damage (.deal src1 (.targetSlot s0) amt1)) anaphor0
        let seen1 := mergeSlots anaphor0 (instrMentionedSlots (.damage (.deal src1 (.targetSlot s0) amt1)))
        let s1' := recPrint { ctx with capitalize := false } targets (.damage (.deal src2 (.targetSlot s1) amt2)) seen1
        s!"{s0'}. {capitalizeAscii s1'}"
    | [.player (.reveal who (.inZones { zones := #[.hand], owner := .ofPlayer who' } .anyObject) none),
       .bind v1 (.player (.chooseObjects .you (.inZones { zones := #[.hand], owner := .ofPlayer who1 } p1) (.exact (.const 1)) false false none))
         (.bind v2 (.player (.chooseObjects .you (.inZones { zones := #[.hand], owner := .ofPlayer who2 } p2) (.exact (.const 1)) false false none))
           (.moveZone (.union #[.stepObjects v1', .stepObjects v2']) .graveyard .discard _))] =>
      if who == who' && who == who1 && who == who2 && v1 == v1' && v2 == v2' then
        let fmtCard (p : ObjectPred) : String :=
          if p == .all #[.not (.hasType .land), .stat .manaValue .le (.const 3) false] then
            "a nonland card with mana value 3 or less"
          else if p == .stat .manaValue .ge (.const 4) false then
            "a card with mana value 4 or greater"
          else
            let rawS := (toOracleStr p { ctx with plural := false, capitalize := false }).replace "permanent" "card"
            s!"{indefinite rawS} {rawS}"
        let whoS := printPlayerRef ctx targets who anaphor0
        s!"{whoS} reveals their hand. You choose from it {fmtCard p1} and {fmtCard p2}. That player discards those cards"
      else
        let parts : List String := Id.run do
          let mut out : List String := []
          let mut seen := anaphor0
          for st in steps do
            let s := recPrint { ctx with capitalize := false } targets st seen
            if !s.isEmpty then out := out ++ [s]
            seen := mergeSlots seen (instrMentionedSlots st)
          return out
        match parts with
        | [] => ""
        | [p] => p
        | first :: rest => String.intercalate ". " (first :: rest.map capitalizeAscii)
    | [.installEffect (.applyRule dur1 (.player (.cantCastSpells pf1 .anyObject none #[]))),
       .installEffect (.applyRule dur2 (.player (.cantAttack pf2)))] =>
      if dur1 == dur2 && pf1 == pf2 &&
          (match pf1 with
           | { relation := .anyPlayer, pred := .all #[.not (.matchesExpr .you), .not (.matchesExpr (.stepPlayers _))] } => true
           | _ => false) then
        let durS := toOracleStr dur1 { ctx with capitalize := false }
        s!"{durS}, only you and the chosen player can cast spells and attack with creatures"
      else
        let s0' := recPrint { ctx with capitalize := false } targets (.installEffect (.applyRule dur1 (.player (.cantCastSpells pf1 .anyObject none #[])))) anaphor0
        let s1' := recPrint { ctx with capitalize := false } targets (.installEffect (.applyRule dur2 (.player (.cantAttack pf2)))) anaphor0
        s!"{s0'}. {capitalizeAscii s1'}"
    | [s0Instr@(.forEach (.eachObject (.target sIdx)) vO (.optional (.controllerOf (.stepObjects vO1)) none (.moveZone (.stepObjects vO2) .exile .exile mEx) .noop 1)),
       s1Instr@(.ifCond (.exists (.inZones .battlefield (.sameAs (.target sIdx2))))
         (.player (.searchLibrary { searcher := .you, zones := .yourLibrary, filter := .hasType .land, count := .upTo (.aggregate .count .one (.inZones .battlefield (.sameAs (.target sIdx3)))), dest := .battlefield .controller, mods := mS, shuffle := true, .. })) .noop)] =>
      if sIdx == sIdx2 && sIdx == sIdx3 && vO == vO1 && vO == vO2 && mEx == {} && mS == { tapped := true } then
        "choose up to one target artifact or enchantment that player controls. For each permanent chosen this way, its controller may exile it. Then if one or more of the chosen permanents are still on the battlefield, you search your library for up to that many land cards, put them onto the battlefield tapped, then shuffle"
      else
        let s0' := recPrint { ctx with capitalize := false } targets s0Instr anaphor0
        let seen1 := mergeSlots anaphor0 (instrMentionedSlots s0Instr)
        let s1' := recPrint { ctx with capitalize := false } targets s1Instr seen1
        s!"{s0'}. {capitalizeAscii s1'}"
    | [proc1@(.player (.inspectLibrary { source := .revealUntil .you (.not (.hasType .land)) (.const 1) true, action := .moveAll .exile { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true, .. }, .. }, rest := .leaveInPlace, .. })),
       ifInstr@(.ifCond (.cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .land, .controlledBy { relation := .you, pred := .any }]))) (.const 6)) proc2 .noop)] =>
      if proc1 == proc2 then
        "exile cards from the top of your library until you exile a nonland card. You may cast that card without paying its mana cost. Then if you control six or more lands, repeat this process once"
      else
        let s0' := recPrint { ctx with capitalize := false } targets proc1 anaphor0
        let s1' := recPrint { ctx with capitalize := false } targets ifInstr anaphor0
        s!"{s0'}. {capitalizeAscii s1'}"
    | [.moveZone (.target 0) (.library .owner .shuffledIn false false) .shuffleIntoLibrary m1,
       .create (.tokens (.ownerOf (.target 0)) (.const 1) (.predefined .clue #[]) { isInvestigate := true, .. })] =>
      if m1 == {} then
        "choose target creature. Its owner shuffles it into their library, then investigates"
      else
        String.intercalate ". " (steps.toList.map fun st => recPrint { ctx with capitalize := false } targets st anaphor0)
    | [.moveZone (.target 0) (.library .owner .shuffledIn false false) .shuffleIntoLibrary m1,
       .chooseModes spec] =>
      if h2 : m1 == {} ∧ spec.isVillainousChoice ∧ spec.chooseAtResolution ∧ spec.modes.size = 2 then
        if spec.chooser? == some (.ownerOf (.target 0)) then
          let seen0 := mergeSlots anaphor0 #[0]
          let m0 := recPrint { ctx with capitalize := true } (spec.modes[0]'(by omega)).targets (spec.modes[0]'(by omega)).body seen0
          let m1s := recPrint { ctx with capitalize := false } (spec.modes[1]'(by omega)).targets (spec.modes[1]'(by omega)).body seen0
          s!"target creature's owner shuffles it into their library, then faces a villainous choice — {m0}, or {m1s}"
        else
          String.intercalate ". " (steps.toList.map fun st => recPrint { ctx with capitalize := false } targets st anaphor0)
      else
        String.intercalate ". " (steps.toList.map fun st => recPrint { ctx with capitalize := false } targets st anaphor0)
    | [.permanent (.modifyCounters (.put .night (.const 1) false) .this none),
       .ifCond (.cmp .ge (.counterCount (some .night) .this) (.const 8))
         (.seq #[.permanent (.modifyCounters (.remove (some .night) (.exact (.const 0)) true 0) .this none),
                 .create (.tokens .you (.const 8) (.custom { name? := some "Replicated Ring", .. }) mRep)]) .noop] =>
      if mRep == {} then
        "put a night counter on this artifact. Then if it has eight or more night counters on it, remove all of them and create eight colorless snow artifact tokens named Replicated Ring with \"{T}: Add one mana of any color.\""
      else
        String.intercalate ". " (steps.toList.map fun st => recPrint { ctx with capitalize := false } targets st anaphor0)
    | [.permanent (.setTapped (.target i1) false none),
       .permanent (.phaseOut (.target i2) none false false),
       .installEffect (.applyRule (.whileTapped .this) (.game (.cantPhaseIn { zones := zsC, pred := .sameAs (.target i3) }))),
       .installEffect (.createDelayedTrigger dt)] =>
      if i1 == 0 && i2 == 0 && i3 == 0 && zsC == .battlefield && dt.effect.body == .permanent (.phaseIn (.target 0)) then
        "untap another target nonland permanent, then it phases out. It can't phase in for as long as this permanent remains tapped. When this permanent becomes untapped or leaves the battlefield, that permanent phases in"
      else
        String.intercalate ". " (steps.toList.map fun st => recPrint { ctx with capitalize := false } targets st anaphor0)
    | [.permanent (.setTapped .allTargets false none),
       .permanent (.phaseOut .allTargets none false false),
       .installEffect (.applyRule (.whileFaceUp .this) (.game (.cantPhaseIn { zones := zsC, pred := .sameAs (.target 0) }))),
       .installEffect (.createDelayedTrigger dt)] =>
      if zsC == .battlefield && dt.pattern == .planeswalk && dt.effect.body == .permanent (.phaseIn .allTargets) then
        "choose up to one target nonland permanent that opponent controls. Untap those permanents. They phase out. They can't phase in for as long as this permanent remains face up. When a player planeswalks, those permanents phase in"
      else
        String.intercalate ". " (steps.toList.map fun st => recPrint { ctx with capitalize := false } targets st anaphor0)
    | [.permanent (.setTapped (.target 0) false none),
       .permanent (.modifyCounters (.put .plusOnePlusOne (.const 2) false) (.target 0) none),
       .installEffect (.applyContinuous .untilEndOfTurn (.target 0) (.grantKeywords kws false)),
       .turn (.extraPhase .combat _ none false false (some (.sameAs (.target 0))) false _ 1)] =>
      if targets.slots[0]?.map (·.count) == some (.exact 2) then
        s!"choose two target creatures. Untap them. Put two +1/+1 counters on each of them. They gain {KeywordAbility.joinedAnd kws} until end of turn. After this main phase, there is an additional combat phase. Only the chosen creatures can attack during that combat phase"
      else
        String.intercalate ". " (steps.toList.map fun st => recPrint { ctx with capitalize := false } targets st anaphor0)
    | [.installEffect (.applyContinuous .untilEndOfTurn (.target s1) (.gainControl .you)),
       .permanent (.attach (.target s1') (.target s0) false),
       .installEffect (.createDelayedTrigger dt)] =>
      if s0 == 0 && s1 == 1 && s1' == 1 &&
          dt.pattern == .controlLost (.sameAs (.target 1)) .you none &&
          dt.duration == .untilEndOfTurn && dt.oneShot &&
          dt.effect.body == .permanent (.unattach .triggerSubject) then
        "choose target creature you control and target Equipment. Gain control of that Equipment until end of turn. Attach it to the chosen creature. When you lose control of that Equipment this turn, if it's attached to a creature you control, unattach it"
      else
        let parts : List String := Id.run do
          let mut out : List String := []
          let mut seen := anaphor0
          for st in steps do
            let s := recPrint { ctx with capitalize := false } targets st seen
            if !s.isEmpty then out := out ++ [s]
            seen := mergeSlots seen (instrMentionedSlots st)
          return out
        match parts with
        | [] => ""
        | [p] => p
        | first :: rest =>
          String.intercalate ". " (first :: rest.map capitalizeAscii)
    | [.forEach (.eachPlayer { relation := .anyPlayer, pred := .any } false) _
        (.life (.lose (.stepPlayers _) (.binary .divFloor (.playerMetric .life (.stepPlayers _)) (.const 2)))),
       .forEach (.eachPlayer { relation := .anyPlayer, pred := .any } true) _
        (.moveZone (.inZones { zones := #[.hand], .. } _) .graveyard .discard { choice? := some { count := .exact (.binary .divFloor (.playerMetric .handSize _) (.const 2)), .. }, .. }),
       .forEach (.eachPlayer { relation := .anyPlayer, pred := .any } true) _
        (.moveZone (.inZones { zones := #[.battlefield], .. } _) .graveyard .sacrifice { choice? := some { count := .exact (.binary .divFloor (.aggregate .count .one _) (.const 2)), .. }, .. })] =>
      "each player loses half their life, then discards half the cards in their hand, then sacrifices half the permanents they control of their choice. Round down each time"
    | [.forEach (.eachPlayer { relation := .anyPlayer, pred := .any } true) _ (.life (.lose (.stepPlayers _) (.const 1))),
       .forEach (.eachPlayer { relation := .anyPlayer, pred := .any } true) _
        (.moveZone (.inZones { zones := #[.hand], .. } _) .graveyard .discard { choice? := some { count := .exact (.const 1), .. }, .. }),
       .forEach (.eachPlayer { relation := .anyPlayer, pred := .any } true) _
        (.moveZone (.inZones { zones := #[.battlefield], .. } (.all #[.hasType .creature, _])) .graveyard .sacrifice { choice? := some { count := .exact (.const 1), .. }, .. }),
       .forEach (.eachPlayer { relation := .anyPlayer, pred := .any } true) _
        (.moveZone (.inZones { zones := #[.battlefield], .. } (.all #[.hasType .land, _])) .graveyard .sacrifice { choice? := some { count := .exact (.const 1), .. }, .. })] =>
      "each player loses 1 life, discards a card, sacrifices a creature of their choice, then sacrifices a land of their choice"
    | [.player (.drawCards .you n false),
       .moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard { choice? := some ch, .. }] =>
      let a := recPrint { ctx with capitalize := false } targets (.player (.drawCards .you n false)) anaphor0
      let b := recPrint { ctx with capitalize := false } targets
        (.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard { choice? := some ch }) anaphor0
      if ch.unlessMatching?.isSome then s!"{a}. Then {b}"
      else s!"{a}, then {b}"
    | [.player (.drawCards who n false), .life (.lose who2 m)] =>
      if who == who2 then
        if n == m && (printCountInt n).isNone then
          match who with
          | .you => s!"you draw X cards and you lose X life, where X is {printVal ctx n}"
          | p => s!"{printPlayerRef ctx targets p anaphor0} draws X cards and loses X life, where X is {printVal ctx n}"
        else
          let cardsS := match printCountInt n with | some k => cardPhrase k | none => s!"{printVal ctx n} cards"
          match who with
          | .you => s!"you draw {cardsS} and lose {printVal ctx m} life"
          | p => s!"{printPlayerRef ctx targets p anaphor0} draws {cardsS} and loses {printVal ctx m} life"
      else
        let a := recPrint { ctx with capitalize := false } targets (.player (.drawCards who n false)) anaphor0
        let seen1 := mergeSlots anaphor0 (playerMentionedSlots who)
        let b := recPrint { ctx with capitalize := false } targets (.life (.lose who2 m)) seen1
        s!"{a}. {capitalizeAscii b}"
    | [.player (.drawCards who n false), .life (.gain who2 m)] =>
      if who == who2 then
        let cardsS := match printCountInt n with | some k => cardPhrase k | none => s!"{printVal ctx n} cards"
        match who with
        | .you => s!"you draw {cardsS} and gain {printVal ctx m} life"
        | p => s!"{printPlayerRef ctx targets p anaphor0} draws {cardsS} and gains {printVal ctx m} life"
      else
        let a := recPrint { ctx with capitalize := false } targets (.player (.drawCards who n false)) anaphor0
        let seen1 := mergeSlots anaphor0 (playerMentionedSlots who)
        let b := recPrint { ctx with capitalize := false } targets (.life (.gain who2 m)) seen1
        s!"{a}. {capitalizeAscii b}"
    | [.installEffect (.applyContinuous dur1 aff1 m1),
       .installEffect (.applyContinuous dur2 aff2 m2)] =>
      let isCtrlMod : ContinuousModification → Bool
        | .gainControl _ | .exchangeControl _ => true
        | _ => false
      if dur1 == dur2 && aff1 == aff2 && !isCtrlMod m1 && !isCtrlMod m2 then
        recPrint { ctx with capitalize := false } targets
          (.installEffect (.applyContinuous dur1 aff1 (.all #[m1, m2]))) anaphor0
      else
        let a := recPrint { ctx with capitalize := false } targets (.installEffect (.applyContinuous dur1 aff1 m1)) anaphor0
        let seen1 := mergeSlots anaphor0 (objMentionedSlots aff1)
        let b := recPrint { ctx with capitalize := false } targets (.installEffect (.applyContinuous dur2 aff2 m2)) seen1
        s!"{a}. {capitalizeAscii b}"
    | [.stack (.counterStack (.target tIdx) false false none false false false false false),
       .ifCond (.cmp .ge (.cardTypeCount (.inZones zsGy (.isKind .card))) (.const 4))
         (.player (.searchLibrary { searcher := .you, zones := { zones := #[.graveyard, .hand, .library], owner := .ofPlayer (.controllerOf (.target tIdx1)) }, filter := .shares .name (.target tIdx2), count := .anyNumber, reveal := false, dest := .exile, mods := mSrch, shuffle := true, .. }))
         .noop] =>
      if tIdx == tIdx1 && tIdx == tIdx2 && zsGy == .yourGraveyard && mSrch == {} then
        "counter target sorcery spell. If there are four or more card types among cards in your graveyard, search the graveyard, hand, and library of that spell's controller for any number of cards with the same name as that spell, exile those cards, then that player shuffles"
      else
        let a := recPrint { ctx with capitalize := false } targets (.stack (.counterStack (.target tIdx))) anaphor0
        let seen1 := mergeSlots anaphor0 #[tIdx]
        let b := recPrint { ctx with capitalize := false } targets
          (.ifCond (.cmp .ge (.cardTypeCount (.inZones zsGy (.isKind .card))) (.const 4))
            (.player (.searchLibrary { searcher := .you, zones := { zones := #[.graveyard, .hand, .library], owner := .ofPlayer (.controllerOf (.target tIdx1)) }, filter := .shares .name (.target tIdx2), count := .anyNumber, reveal := false, dest := .exile, mods := mSrch, shuffle := true }))
            .noop) seen1
        s!"{a}. {capitalizeAscii b}"
    | [.player (.inspectLibrary { source := .topCards .you (.const 5) false, action := .takeMatching (.all #[.hasType .creature, .isKind .card]) (.upTo (.const 1)) .exile { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false, .. }, .. } false false none none none none none false, rest := .bottomRandom, chooser := .you }),
       .installEffect (.createDelayedTrigger dt)] =>
      if dt.pattern == .stepEachBeginCombat && dt.duration == .untilEndOfTurn && dt.oneShot &&
          dt.effect.targets.slots.size == 2 &&
          dt.effect.body == .damage (.fight (.target 0) (.target 1) true false) then
        "look at the top five cards of your library. You may exile a creature card from among them. Put the rest on the bottom of your library in a random order. You may cast the exiled card this turn. At the beginning of the next combat phase this turn, target creature you control deals damage equal to its power to up to one target creature you don't control"
      else
        let parts : List String := Id.run do
          let mut out : List String := []
          let mut seen := anaphor0
          for st in steps do
            let s := recPrint { ctx with capitalize := false } targets st seen
            if !s.isEmpty then out := out ++ [s]
            seen := mergeSlots seen (instrMentionedSlots st)
          return out
        match parts with
        | [] => ""
        | [p] => p
        | first :: rest => String.intercalate ". " (first :: rest.map capitalizeAscii)
    | [.ifCond (.any #[.cmp .eq .chosenX (.const 1), .cmp .ge .chosenX (.const 4)])
         (.seq #[.player (.scry .you (.const 1)), .player (.drawCards .you (.const 1) false)]) .noop,
       .ifCond (.any #[.cmp .eq .chosenX (.const 2), .cmp .ge .chosenX (.const 4)])
         (.optional .you none (.bind vCh (.player (.choose .you .player))
           (.moveZone (.inZones zsBf (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers vCh1))])) (.hand .owner) .returnToHand
             { choice? := some { chooser := .player (.stepPlayers vCh2), count := .exact (.const 1), .. }, .. })) .noop 1) .noop,
       .ifCond (.any #[.cmp .eq .chosenX (.const 3), .cmp .ge .chosenX (.const 4)])
         (.create (.tokens .you (.const 1) (.custom { types := #[.creature], subtypes := #[sub], colors := cols, power? := some (.const 4), toughness? := some (.const 4), .. }) mTok)) .noop] =>
      if sub == .elemental && vCh == vCh1 && vCh == vCh2 && zsBf == .battlefield && cols == ColorSet.ofList [.blue, .red] && mTok == {} then
        "if X is 1, scry 1, then draw a card. If X is 2, you may choose a player. They return a creature they control to its owner's hand. If X is 3, create a 4/4 blue and red Elemental creature token. If X is 4 or more, do all of the above"
      else
        let parts : List String := Id.run do
          let mut out : List String := []
          let mut seen := anaphor0
          for st in steps do
            let s := recPrint { ctx with capitalize := false } targets st seen
            if !s.isEmpty then out := out ++ [s]
            seen := mergeSlots seen (instrMentionedSlots st)
          return out
        match parts with
        | [] => ""
        | [p] => p
        | first :: rest => String.intercalate ". " (first :: rest.map capitalizeAscii)
    | [.installEffect (.applyContinuous dur1 aff1 m1),
       .permanent (.setTapped aff2 false none)] =>
      let isZoneSet := match aff1 with | .inZones _ _ => true | _ => false
      let a := recPrint { ctx with capitalize := false } targets (.installEffect (.applyContinuous dur1 aff1 m1)) anaphor0
      if isZoneSet && aff1 == aff2 then
        s!"{a}. Untap them"
      else
        let seen1 := mergeSlots anaphor0 (objMentionedSlots aff1)
        let b := recPrint { ctx with capitalize := false } targets (.permanent (.setTapped aff2 false none)) seen1
        s!"{a}. {capitalizeAscii b}"
    | _ =>
      match steps.toList with
      | [a, .ifCond cond b .noop] =>
        if a == b && (match a with | .seq _ => true | _ => false) then
          let aS := recPrint { ctx with capitalize := false } targets a anaphor0
          let condS := toOracleStr cond { ctx with capitalize := false }
          s!"{aS}. If {condS}, repeat this process once"
        else
          let s0' := recPrint { ctx with capitalize := false } targets a anaphor0
          let seen1 := mergeSlots anaphor0 (instrMentionedSlots a)
          let s1' := recPrint { ctx with capitalize := false } targets (.ifCond cond b .noop) seen1
          s!"{s0'}. {capitalizeAscii s1'}"
      | _ =>
      let parts : List String := Id.run do
        let mut out : List String := []
        let mut seen := anaphor0
        if let some (Instruction.ifCond cond t .noop) := steps[0]? then
          let isCastPred := match cond with
            | .castPred _ => true
            | _ => false
          if isCastPred then
            for sIdx in instrMentionedSlots t do
              if !seen.contains sIdx then
                if let some sl := targets.slots[sIdx]? then
                  if sl.onlyIf?.isNone then
                    out := out ++ [s!"choose {printSlotRef targets sIdx "target creature"}"]
                    seen := mergeSlots seen #[sIdx]
        for st in steps do
          let s := recPrint { ctx with capitalize := false } targets st seen
          if !s.isEmpty then out := out ++ [s]
          seen := mergeSlots seen (instrMentionedSlots st)
        return out
      match parts with
      | [] => ""
      | [p] => p
      | first :: rest =>
        String.intercalate ". " (first :: rest.map capitalizeAscii)
  applyCap ctx joined

@[noinline] private def isCreatureCantRegenExileIdiom (cond : Condition) (t e : Instruction) : Bool :=
  if e != .noop then false
  else
    match cond with
    | .exists (.filter (.target i) (.hasType .creature)) =>
      match t with
      | .seq xs =>
        if h : xs.size = 2 then
          let firstOk :=
            match xs[0]'(by omega) with
            | .installEffect (.applyRule .untilEndOfTurn (.game (.cantBeRegenerated (.matching sc)))) =>
              sc.zones == .battlefield && sc.pred == .sameAs (.target i)
            | _ => false
          if !firstOk then false
          else
            match xs[1]'(by omega) with
            | .installEffect (.applyReplacement .untilEndOfTurn (.exileInsteadOfDying sc none _ _)) =>
              sc.zones == .battlefield && sc.pred == .sameAs (.target i)
            | _ => false
        else false
      | _ => false
    | _ => false

@[noinline] private def printIfCondCore (h : PrintOracleHooks)
    (recPrint : PrintCtx → TargetSpec → Instruction → Array Nat → String)
    (ctx : PrintCtx) (targets : TargetSpec) (cond : Condition) (t e : Instruction)
    (anaphor0 : Array Nat) : String :=
  let timothar? : Option String :=
    match cond, t, e with
    | .cmp .ge (.playerMetric .one (.matching .opponent (.metric .life .le (.const 0)))) (.const 1),
      .player (.drawCards .you (.const 7) false),
      .moveZone .this .exile .exile { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false, .. }, .. } =>
      some (applyCap ctx "if an opponent has 0 or less life, draw seven cards. Otherwise, exile this permanent and you may cast it this turn")
    | .exists (.filter .triggerSubject (.inZone .graveyard)),
      .optional .you (some _) (.bind vEx (.moveZone (.filter .triggerSubject (.inZone .graveyard)) .exile .exile _)
        (.ifCond (.stepSucceeded vEx')
          (.bind vTok (.create (.tokens .you (.const 1) (.custom { subtypes := #[sub], .. }) { linkObjects? := some (.stepObjects vEx''), .. }))
            (.installEffect (.applyContinuous .indefinite (.stepObjects vTok') (.grantTriggered #[_]))))
          .noop)) .noop 1,
      .noop =>
        if vEx == vEx' && vEx == vEx'' && vTok == vTok' && sub == .bat then
          some (applyCap ctx "you may pay {1} and exile it. If you do, create a 1/1 black Bat creature token with flying. It gains \"When this token deals combat damage to a player, sacrifice it and return the exiled card to the battlefield tapped.\"")
        else none
    | _, _, _ => none
  if let some ts := timothar? then ts
  else
  let choosePfx : String :=
    match cond with
    | .exists (.filter (.target 0) (.protectedBy { relation := .opponent, pred := .any })) =>
      if anaphor0.contains 0 then "" else s!"choose {printSlotRef targets 0 "target battle"}. "
    | .exists (.filter (.target 0) (.combatRole .attackingBattle)) =>
      if anaphor0.contains 0 then "" else s!"choose {printSlotRef targets 0 "target attacking creature"}. "
    | _ => ""
  let anaphor0 := if choosePfx.isEmpty then anaphor0 else mergeSlots anaphor0 #[0]
  let condS :=
    match cond with
    | .playerPred who .highestSpeedStrict =>
      s!"{printPossessivePlayer ctx targets who anaphor0} speed is greater than each other player's speed"
    | .exists (.filter (.target i) (.hasSubtype .chosenOnSource)) =>
      let refS := if anaphor0.contains i then "it" else printSlotRef targets i "target creature"
      s!"{refS} is the chosen type"
    | _ => toOracleStr cond { ctx with capitalize := false }
  let tTargets : TargetSpec :=
    if h0 : 0 < targets.slots.size then
      let sl0 := targets.slots[0]
      let sl1 :=
        match sl0.altDomainIf? with
        | some (altC, altDom) =>
          if altC == cond then { sl0 with domain := altDom, altDomainIf? := none } else sl0
        | none => sl0
      let sl2 :=
        match sl1.altCountIf? with
        | some (altC, altCnt) =>
          if altC == cond then { sl1 with count := altCnt, altCountIf? := none } else sl1
        | none => sl1
      if sl2 != sl0 then { targets with slots := targets.slots.set 0 sl2 h0 }
      else targets
    else targets
  let renderScoped (tgts : TargetSpec) (instr : Instruction) (seen : Array Nat) : String :=
    printScopedSemiCore h ctx tgts instr seen
  let anaphorAfterCond : Array Nat :=
    if condS.startsWith "target player" || condS.startsWith "target opponent" ||
        (condS.startsWith "target " && condS.endsWith " is the chosen type") then
      mergeSlots anaphor0 (condMentionedSlots cond)
    else anaphor0
  let base :=
    if isCreatureCantRegenExileIdiom cond t e then
      "if it's a creature, it can't be regenerated this turn, and if it would die this turn, exile it instead"
    else
      match cond, t, e with
      | .exists (.filter (.target i) (.isFaceDown true)), .permanent (.turnFaceUp (.target j) none), .noop =>
        if i == j then
          s!"turn {printObjRef ctx targets (.target j) anaphor0} face up if it's face down"
        else
          let tS := renderScoped tTargets t anaphorAfterCond
          s!"if {condS}, {tS}"
      | _, .player (.addMana .you altSpec), .player (.addMana .you baseSpec) =>
        let baseS := renderScoped targets (.player (.addMana .you baseSpec)) anaphorAfterCond
        let altS := renderScoped tTargets (.player (.addMana .you altSpec)) anaphorAfterCond
        s!"{baseS}. If {condS}, {altS} instead"
      | _, .seq #[.moveZone objT .graveyard .destroy modsT, extraT], .moveZone objE .graveyard .destroy modsE =>
        if objT == objE && objE == .inZones .battlefield (.hasType .creature) &&
            modsT == { cantBeRegenerated := true } && modsE == { cantBeRegenerated := true } then
          let extraS := renderScoped tTargets extraT anaphorAfterCond
          s!"destroy all creatures. They can't be regenerated. If {condS}, instead destroy all creatures, then {extraS}. Creatures destroyed this way can't be regenerated"
        else
          let tS := renderScoped tTargets t anaphorAfterCond
          let seenAfterT := mergeSlots anaphorAfterCond (instrMentionedSlots t)
          let eS := renderScoped targets e seenAfterT
          s!"if {condS}, {tS}. Otherwise, {eS}"
      | .stepSucceeded _, .queueReflexiveTrigger ab, .noop =>
        let bodyS := recPrint { ctx with capitalize := false } ab.effect.targets ab.effect.body #[]
        let isMulti : Bool :=
          bodyS.contains ". " ||
          match ab.effect.body with
          | .seq xs => decide (xs.size ≥ 2)
          | .bind _ _ _ => true
          | _ => false
        if isMulti then
          s!"when you do, {bodyS}"
        else
          let tS := renderScoped tTargets t anaphorAfterCond
          s!"if {condS}, {tS}"
      | .cmp .lt (.aggregate .count .one (.inZones .battlefield (.all #[.any #[.hasType .artifact, .hasType .enchantment], .controlledBy { relation := .opponent, pred := .any }]))) (.const 4),
        .create (.tokens .you (.const 4) (.predefined .treasure #[]) m1),
        .create (.tokens .you (.aggregate .count .one (.inZones .battlefield (.all #[.any #[.hasType .artifact, .hasType .enchantment], .controlledBy { relation := .opponent, pred := .any }]))) (.predefined .treasure #[]) m2) =>
        if m1 == {} && m2 == {} then
          "create a number of Treasure tokens equal to the number of artifacts and enchantments your opponents control. If they control fewer than four artifacts and enchantments, create four Treasure tokens instead"
        else
          let tS := renderScoped tTargets t anaphorAfterCond
          let eS := renderScoped targets e anaphorAfterCond
          s!"if {condS}, {tS}. Otherwise, {eS}"
      | .cmp .gt (.stepMetric .controllerLifeLost _) (.const 0),
        .player (.drawCards .you (.stepMetric .controllerLifeLost _) false),
        .noop =>
        "if you lost life this way, draw that many cards"
      | .cmp .gt (.playerMetric .handSize p) (.playerMetric .handSize .you),
        .player (.drawCards .you (.binary .sub (.playerMetric .handSize p') (.playerMetric .handSize .you)) false),
        .noop =>
        if p == p' then
          s!"if {printPlayerRef ctx targets p anaphor0} has more cards in hand than you, draw cards equal to the difference"
        else
          let tS := renderScoped tTargets t anaphorAfterCond
          s!"if {condS}, {tS}"
      | .cmp .lt (.playerMetric .poisonCounters p) (.const n),
        .player (.giveCounters p' .poison (.binary .sub (.const n') (.playerMetric .poisonCounters p''))),
        .noop =>
        if p == p' && p' == p'' && n == n' then
          s!"if {printPlayerRef ctx targets p anaphor0} has fewer than {n.toNat} poison counters, they get a number of poison counters equal to the difference"
        else
          let tS := renderScoped tTargets t anaphorAfterCond
          s!"if {condS}, {tS}"
      | .exists (.filter .triggerSubject (.hasSubtype (.literal sub))),
        .bind v0 (.optional .you none (.moveZone (.target i) (.battlefield .controller) .put m1) .noop 1)
          (.ifCond (.not (.stepSucceeded v0'))
            (.optional .you none (.moveZone (.target i') (.hand .controller) .returnToHand m2) .noop 1) .noop),
        .optional .you none (.moveZone (.target i'') (.hand .controller) .returnToHand m3) .noop 1 =>
        if sub == .plains && v0 == v0' && i == i' && i == i'' && m1 == {} && m2 == {} && m3 == {} then
          "you may return target nonland permanent card from your graveyard to your hand. If that land is a Plains, you may return that nonland permanent card to the battlefield instead"
        else
          let tS := renderScoped tTargets t anaphorAfterCond
          let seenAfterT := mergeSlots anaphorAfterCond (instrMentionedSlots t)
          let eS := renderScoped targets e seenAfterT
          s!"if {condS}, {tS}. Otherwise, {eS}"
      | .exists (.filter (.target i0) (.hasKeyword (.simple .trample))),
        .damage (.deal (.target i0') (.objects (.target i1)) (.objectStat .power (.target i0'')) flT),
        .damage (.deal (.target j0) (.objects (.target j1)) (.objectStat .power (.target j0')) flE) =>
        if i0 == i0' && i0 == i0'' && i0 == j0 && i0 == j0' && i1 == j1 &&
            flT == { excessToController := true } && flE == {} then
          let s0 := printSlotRef targets i0 "target creature you control"
          let s1 := printSlotRef targets i1 "target creature you don't control"
          s!"{s0} deals damage equal to its power to {s1}. If the creature you control has trample, excess damage is dealt to that creature's controller instead"
        else
          let tS := renderScoped tTargets t anaphorAfterCond
          let seenAfterT := mergeSlots anaphorAfterCond (instrMentionedSlots t)
          let eS := renderScoped targets e seenAfterT
          s!"if {condS}, {tS}. Otherwise, {eS}"
      | .cmp .ge (.playerMetric .lifeLostThisTurn (.target i)) (.const 1),
        .moveZone (.inZones (.handOf (.target i1)) (.all #[.not (.hasType .land), .isKind .card])) .graveyard .discard
          { choice? := some { chooser := .player .you, count := .exact (.const 1), revealFirst := true, .. }, .. },
        .moveZone (.inZones (.handOf (.target i2)) .anyObject) .graveyard .discard
          { choice? := some { chooser := .player (.target i3), count := .exact (.const 1), .. }, .. } =>
        if i == i1 && i == i2 && i == i3 && !anaphor0.contains i then
          s!"choose {printSlotRef targets i "target opponent"}. If they lost life this turn, they reveal their hand, you choose a nonland card from it, and they discard that card. Otherwise, they discard a card"
        else
          let tS := renderScoped tTargets t anaphorAfterCond
          let seenAfterT := mergeSlots anaphorAfterCond (instrMentionedSlots t)
          let eS := renderScoped targets e seenAfterT
          s!"if {condS}, {tS}. Otherwise, {eS}"
      | .castPred (.wasBargained .this),
        .bind vCh (.player (.chooseObjects .you (.filter .allTargets (.stat .manaValue .le (.const 4) false)) (.upTo (.const 1)) false false none))
          (.seq #[.moveZone (.diff .allTargets (.stepObjects v1)) (.hand .controller) .returnToHand m1,
                  .moveZone (.stepObjects v2) (.battlefield .controller) .put m2]),
        .moveZone .allTargets (.hand .controller) .returnToHand m3 =>
        if vCh == v1 && vCh == v2 && m1 == {} && m2 == {} && m3 == {} then
          "return up to two target creature cards from your graveyard to your hand. If this spell was bargained, you may put one of those cards with mana value 4 or less onto the battlefield instead of putting it into your hand"
        else
          let tS := renderScoped tTargets t anaphorAfterCond
          let seenAfterT := mergeSlots anaphorAfterCond (instrMentionedSlots t)
          let eS := renderScoped targets e seenAfterT
          s!"if {condS}, {tS}. Otherwise, {eS}"
      | .castPred (.wasBargained .this),
        .player (.inspectLibrary { source := .topCards .you (.const 20) false, action := .takeMatching (.all #[.hasType .creature, .isKind .card]) (.upTo (.const 2)) (.battlefield .controller) m1 true false none none none none none false, rest := .shuffleIntoLibrary, chooser := .you }),
        .player (.inspectLibrary { source := .topCards .you (.const 20) false, action := .takeMatching (.all #[.hasType .creature, .isKind .card]) (.upTo (.const 2)) (.hand .controller) m2 true false none none none none none false, rest := .shuffleIntoLibrary, chooser := .you }) =>
        if m1 == {} && m2 == {} then
          "look at the top twenty cards of your library. You may reveal up to two creature cards from among them. If this spell was bargained, put the revealed cards onto the battlefield. Otherwise, put the revealed cards into your hand. Then shuffle"
        else
          let tS := renderScoped tTargets t anaphorAfterCond
          let seenAfterT := mergeSlots anaphorAfterCond (instrMentionedSlots t)
          let eS := renderScoped targets e seenAfterT
          s!"if {condS}, {tS}. Otherwise, {eS}"
      | .castPred (.wasBargained .this),
        .player (.inspectLibrary { source := .topCards .you (.const 8) false, action := .takeMatching .anyObject (.exact (.const 2)) (.hand .controller) m1 false false none none none none none false, rest := .bottomRandom, chooser := .you }),
        .player (.inspectLibrary { source := .topCards .you (.const 4) false, action := .takeMatching .anyObject (.exact (.const 2)) (.hand .controller) m2 false false none none none none none false, rest := .bottomRandom, chooser := .you }) =>
        if m1 == {} && m2 == {} then
          "look at the top four cards of your library. If this spell was bargained, look at the top eight cards of your library instead. Put two of them into your hand and the rest on the bottom of your library in a random order"
        else
          let tS := renderScoped tTargets t anaphorAfterCond
          let seenAfterT := mergeSlots anaphorAfterCond (instrMentionedSlots t)
          let eS := renderScoped targets e seenAfterT
          s!"if {condS}, {tS}. Otherwise, {eS}"
      | .castPred (.wasBargained .this),
        .player (.inspectLibrary { source := .topCards .you (.const 4) false, action := .takeMatching .anyObject (.upTo (.const 2)) (.library .controller .top false false) m1 false false none none none none none false, rest := .graveyard, chooser := .you }),
        .noop =>
        if m1 == {} then
          "if this spell was bargained, look at the top four cards of your library, then put up to two of them back on top of your library in any order and the rest into your graveyard"
        else
          let tS := renderScoped tTargets t anaphorAfterCond
          s!"if {condS}, {tS}"
      | _, _, .noop =>
        let leadSlot? : Option Nat :=
          if condS.contains "target's power" || condS.contains "target's toughness" then
            (condMentionedSlots cond).find? (fun sIdx => !anaphor0.contains sIdx && (targets.slots[sIdx]?).isSome)
          else none
        match leadSlot? with
        | some sIdx =>
          let seenCh := mergeSlots anaphorAfterCond #[sIdx]
          let tS := renderScoped tTargets t seenCh
          s!"choose {printSlotRef targets sIdx "target creature"}. If {condS}, {tS}"
        | none =>
          let tS := renderScoped tTargets t anaphorAfterCond
          s!"if {condS}, {tS}"
      | cond, .optional .you cost? onYes onNo 1, e =>
        if onNo == e && e != .noop then
          match cost? with
          | some cs =>
            let payS := lowerFirstAscii cs.toInlinePhrase
            let payPhrase := if payS.startsWith "{" then s!"pay {payS}" else payS
            let yesS := renderScoped tTargets onYes anaphorAfterCond
            let seenAfterYes := mergeSlots anaphorAfterCond (instrMentionedSlots onYes)
            let noS := renderScoped targets e seenAfterYes
            s!"you may {payPhrase} if {condS}. If you do, {yesS}. If you didn't, {noS}"
          | none =>
            let yesS := renderScoped tTargets onYes anaphorAfterCond
            let seenAfterYes := mergeSlots anaphorAfterCond (instrMentionedSlots onYes)
            let noS := renderScoped targets e seenAfterYes
            s!"you may {yesS} if {condS}. If you don't, {noS}"
        else
          let tS := renderScoped tTargets (.optional .you cost? onYes onNo 1) anaphorAfterCond
          let seenAfterT := mergeSlots anaphorAfterCond (instrMentionedSlots (.optional .you cost? onYes onNo 1))
          let eS := renderScoped targets e seenAfterT
          s!"if {condS}, {tS}. Otherwise, {eS}"
      | _, _, _ =>
        match cond with
        | .castPred _ =>
          let eS := renderScoped targets e anaphor0
          let hasAltDom :=
            match targets.slots[0]?.bind (·.altDomainIf?) with
            | some (altC, _) => altC == cond
            | none => false
          let hasAltCnt :=
            match targets.slots[0]?.bind (·.altCountIf?) with
            | some (altC, _) => altC == cond
            | none => false
          let seenAfterE := if hasAltDom || hasAltCnt then anaphor0 else mergeSlots anaphor0 (instrMentionedSlots e)
          let tS := renderScoped tTargets t seenAfterE
          s!"{eS}. If {condS}, {tS} instead"
        | _ =>
          let tS := renderScoped tTargets t anaphorAfterCond
          let seenAfterT := mergeSlots anaphorAfterCond (instrMentionedSlots t)
          let eS := renderScoped targets e seenAfterT
          s!"if {condS}, {tS}. Otherwise, {eS}"
  applyCap ctx (choosePfx ++ (if choosePfx.isEmpty then base else capitalizeAscii base))

@[noinline] private def printOptionalCore (h : PrintOracleHooks)
    (recPrint : PrintCtx → TargetSpec → Instruction → Array Nat → String)
    (ctx : PrintCtx) (targets : TargetSpec) (who : PlayerExpr)
    (cost? : Option CostSpec) (onYes onNo : Instruction) (maxTimes : Nat)
    (anaphor0 : Array Nat) : String :=
  let choosePfx :=
    match who with
    | .ownerOf (.target 0) | .controllerOf (.target 0) =>
      if anaphor0.contains 0 then ""
      else s!"choose {printSlotRef targets 0 "target permanent"}. "
    | _ => ""
  let anaphEff := if choosePfx.isEmpty then anaphor0 else mergeSlots anaphor0 #[0]
  let whoS := printPlayerRef ctx targets who anaphEff
  let seenWho := mergeSlots anaphEff (playerMentionedSlots who)
  let doS := if who == .you then "do" else "does"
  let timesS := if maxTimes == 0 then " any number of times" else if maxTimes > 1 then s!" up to {englishNumber maxTimes} times" else ""
  let renderScopedOpt (tgts : TargetSpec) (instr : Instruction) (seen : Array Nat) : String :=
    printScopedSemiCore h ctx tgts instr seen (optWho? := some who)
  let base :=
    match who, cost?, onYes, onNo, maxTimes with
    | .you, some { items := #[.removeCounters (.count (.objectStat .manaValue .triggerSubject)) (some k) .self _ _], bindVar? := none },
      .moveZone .triggerSubject (.battlefield .owner) .returnToHand mRet, .noop, 1 =>
      if mRet == {} then
        s!"you may remove X {k.oracleName} counters from {ctx.selfRef}, where X is that object's mana value. If you do, return that card to the battlefield under its owner's control"
      else
        s!"you may remove X {k.oracleName} counters from {ctx.selfRef}, where X is that object's mana value"
    | .you, some { items := #[.discard (.count (.const 1)) .hand], bindVar? := some vOpt },
      .queueReflexiveTrigger { effect := { targets := rTgts, body := .moveZone (.target 0) .graveyard .destroy mD }, .. },
      .moveZone .this .graveyard .sacrifice mS, 1 =>
      if mD == {} && mS == {} &&
          rTgts == { slots := #[{ domain := .object .battlefield (.all #[.not (.hasType .land), .controlledBy .opponent, .stat .manaValue .le (.objectStat .manaValue (.stepObjects vOpt)) false]) }] } then
        "sacrifice this permanent unless you discard a card. When you discard a card this way, destroy target nonland permanent an opponent controls with mana value less than or equal to the mana value of the discarded card"
      else
        "you may discard a card"
    | .you, some { items := #[.payLife (.const 2), .exile (.count (.const 1)) zsEx (.filter (.sameAs .triggerSubject)) false], bindVar? := none },
      .create (.tokens .you (.const 1) (.copyOf .triggerSubject #[.setBasePT 1 1, .addKeywords #[.toxic 1]]) mTok),
      .noop, 1 =>
      if zsEx == .anyGraveyard && mTok == {} then
        "you may pay 2 life and exile it. If you do, create a token that's a copy of that creature, except it's 1/1 and has toxic 1"
      else
        "you may pay 2 life and exile it"
    | .you, none,
      .bind vSac (.moveZone (.inZones zs1 (.all #[sacPred, .controlledBy { relation := .you, pred := .any }])) .graveyard .sacrifice { choice? := some { chooser := .player .you, count := .exact (.const 1), .. }, .. })
        (.ifCond (.stepSucceeded vSac')
          (.forEach (.eachPlayer { relation := .opponent, pred := .any } false) vOpp
            (.bind vOppSac (.optional (.stepPlayers vOpp1) none
              (.moveZone (.inZones zs2 (.all #[.shares .cardType (.stepObjects vSac''), .controlledBy _])) .graveyard .sacrifice { choice? := some { chooser := .player (.stepPlayers vOpp2), count := .exact (.const 1), .. }, .. }) .noop 1)
              (.ifCond (.not (.stepSucceeded vOppSac')) penInstr .noop))) .noop),
      .noop, 1 =>
      if vSac == vSac' && vSac == vSac'' && vOpp == vOpp1 && vOpp == vOpp2 && vOppSac == vOppSac' &&
          zs1 == .battlefield && zs2 == .battlefield then
        let sacS :=
          if sacPred == .any #[.hasType .artifact, .hasType .creature, .hasType .enchantment, .hasType .land, .hasType .planeswalker] then
            "an artifact, creature, enchantment, land, or planeswalker"
          else
            let pS := toOracleStr sacPred { ctx with plural := false, capitalize := false }
            s!"{indefinite pS} {pS}"
        let penS :=
          match penInstr with
          | .seq #[.life (.lose (.stepPlayers vL) amt), .player (.drawCards .you dAmt false)] =>
            if vL == vOpp then
              let dS :=
                match printCountInt dAmt with
                | some 1 => "a card"
                | some n => s!"{englishNumber n} cards"
                | none => s!"{printVal ctx dAmt} cards"
              s!"that player loses {printVal ctx amt} life and you draw {dS}"
            else recPrint { ctx with capitalize := false } targets penInstr anaphor0
          | _ => recPrint { ctx with capitalize := false } targets penInstr anaphor0
        s!"you may sacrifice {sacS}. If you do, each opponent may sacrifice a permanent that shares a card type with it. For each opponent who doesn't, {penS}"
      else
        ""
    | .you, none,
      .bind vTok (.create (.tokens .you (.const 1) spec mods))
        (.permanent (.modifyCounters (.put k val) (.stepObjects vTok') none)),
      .noop, 1 =>
      if vTok == vTok' && mods == {} then
        let tokS := h.printTokenCreatePhrase spec 1 false
        let valS := printVal ctx val
        s!"you may {tokS}, then put a number of {k.oracleName} counters on it equal to {valS}"
      else
        ""
    | .you, none, .damage (.fight a b false false), .noop, 1 =>
      let aS := printObjRef ctx targets a anaphEff
      let seenA := mergeSlots anaphEff (objMentionedSlots a)
      let bS := printObjRef ctx targets b seenA
      s!"you may have {aS} fight {bS}"
    | .you, none,
      .bind v (.player (.choose .you .opponent))
        (.seq #[.installEffect (.applyContinuous .indefinite .this (.gainControl (.stepPlayers v1))),
                .installEffect (.applyContinuous (.whileControlledBy .this (.stepPlayers v2)) .this (.applyRule (.combat (.goaded .self))))]),
      .noop, 1 =>
      if v == v1 && v == v2 then
        "you may have an opponent gain control of it. If you do, it's goaded for as long as they control it"
      else ""
    | .you, none,
      .bind v (.moveZone (.inZones zs (.all #[.hasType .creature, .controlledBy { relation := .you, pred := .any }])) .exile .exile
          { choice? := some { chooser := .controller, count := .exact (.const 1), .. }, .. })
        (.permanent (.modifyCounters (.put k (.const 1) false) (.stepObjects v1) none)),
      .noop, 1 =>
      if zs == .battlefield && v == v1 then
        s!"you may exile a creature you control and put {k.countersPhrase 1} on it"
      else ""
    | .you, none,
      .bind v (.moveZone (.inZones zs (.isKind .card)) .exile .exile
          { choice? := some { chooser := .controller, count := .exact (.const 1), .. }, .. })
        (.seq #[.permanent (.modifyCounters (.put .time (.objectStat .manaValue (.stepObjects v1)) false) (.stepObjects v2) none),
                .installEffect (.applyContinuous .indefinite (.stepObjects v3) (.grantKeywords #[.suspend 0 _] false))]),
      .noop, 1 =>
      if zs == .yourHand && v == v1 && v == v2 && v == v3 then
        "you may exile a card from your hand with a number of time counters on it equal to its mana value. If it doesn't have suspend, it gains suspend"
      else ""
    | .you, none,
      .bind v (.moveZone .triggerSubject .exile .exile m1) (.chooseModes spec),
      .noop, 1 =>
      if h2 : spec.isVillainousChoice ∧ spec.chooseAtResolution ∧ spec.modes.size = 2 then
        let expChooser : PlayerExpr := .chosenBy .you (.exact 1) { relation := .opponent, pred := .mostLifeAmongOpponents }
        if m1 == {} && spec.chooser? == some expChooser then
          match (spec.modes[0]'(by omega)).body, (spec.modes[1]'(by omega)).body with
          | .life (.lose ch0 (.const n)), .create (.tokens .you (.const 1) (.copyOf (.stepObjects v1) #[]) m2) =>
            if ch0 == expChooser && v == v1 && m2 == {} then
              s!"you may exile it. If you do, choose an opponent with the most life among your opponents. That player faces a villainous choice — They lose {n} life, or you create a token that's a copy of that card"
            else ""
          | _, _ => ""
        else ""
      else ""
    | _, _, _, _, _ => ""
  let base :=
    if !base.isEmpty then base
    else
    match cost? with
    | some cs =>
      let costPhrase :=
        match cs.items.toList with
        | [.mana _] => s!"pay {cs.toInlinePhrase}"
        | [.havePlayerDraw (.target i) cnt] =>
          let pS := if anaphEff.contains i then "that player" else printSlotRef targets i "target opponent"
          let cS := match printCountInt cnt with | some n => cardPhrase n | none => s!"{printVal ctx cnt} cards"
          s!"have {pS} draw {cS}"
        | _ =>
          let s := cs.toInlinePhrase
          if s.startsWith "{" then s!"pay {s}" else s
      match onYes with
      | .queueReflexiveTrigger ab =>
        let reflS := renderScopedOpt ab.effect.targets ab.effect.body #[]
        let baseYes := s!"{whoS} may {costPhrase}{timesS}. When you do, {reflS}"
        match onNo with
        | .noop => baseYes
        | _ => s!"{baseYes}. Otherwise, {renderScopedOpt targets onNo seenWho}"
      | _ =>
        let yesS := renderScopedOpt targets onYes seenWho
        if yesS.isEmpty then
          match onNo with
          | .noop => s!"{whoS} may {costPhrase}{timesS}"
          | _ =>
            let dontS := if who == .you then "don't" else "doesn't"
            s!"{whoS} may {costPhrase}{timesS}. If {whoS} {dontS}, {renderScopedOpt targets onNo seenWho}"
        else
          let baseYes := s!"{whoS} may {costPhrase}{timesS}. If {whoS} {doS}, {yesS}"
          let seenAfterYes := mergeSlots seenWho (instrMentionedSlots onYes)
          match onNo with
          | .noop => baseYes
          | _ => s!"{baseYes}. Otherwise, {renderScopedOpt targets onNo seenAfterYes}"
    | none =>
      let stripOptSubj (s : String) : String :=
        if who == .you then s
        else
          let subWho := printPlayerRef ctx targets who seenWho
          let tryVerb (third base : String) (str : String) : Option String :=
            let pfx := s!"{subWho} {third} "
            if str.startsWith pfx then some s!"{base} {(str.drop pfx.length).copy}"
            else none
          (tryVerb "draws" "draw" s)
            <|> (tryVerb "discards" "discard" s)
            <|> (tryVerb "creates" "create" s)
            <|> (tryVerb "searches" "search" s)
            <|> (tryVerb "sacrifices" "sacrifice" s)
            <|> (tryVerb "mills" "mill" s)
            <|> (tryVerb "copies" "copy" s)
            |>.getD s
      let formatMayAction (act : Instruction) (s : String) : String :=
        let s' := stripOptSubj s
        if who == .you then
          match act with
          | .damage (.deal ..) => s!"have {s'.replace " deals " " deal "}"
          | .installEffect (.applyRule _ (.combat (.mustBlockObject ..))) =>
            s!"choose to have {s'.replace " blocks " " block "}"
          | .life (.lose p _) =>
            if p == .you then s'
            else
              let s'' := if p == .ownerOf .triggerSubject then s'.replace "its owner " "that player " else s'
              s!"have {s''.replace " loses " " lose "}"
          | .life (.gain p _) =>
            if p == .you then s'
            else
              let s'' := if p == .ownerOf .triggerSubject then s'.replace "its owner " "that player " else s'
              s!"have {s''.replace " gains " " gain "}"
          | .installEffect (.applyContinuous _ _ (.gainControl p)) =>
            if p == .you then s'
            else s!"have {s'.replace " gains control " " gain control "}"
          | _ => s'
        else
          match act with
          | .player (.drawCards .you _) => s!"have you {s'}"
          | _ => s'
      let baseYes :=
        match onYes with
        | .seq steps =>
          if h2 : steps.size = 2 then
            let s0 := steps[0]'(by omega)
            match steps[1]'(by omega) with
            | .queueReflexiveTrigger ab =>
              let first := formatMayAction s0 (recPrint { ctx with capitalize := false } targets s0 seenWho)
              let reflS := renderScopedOpt ab.effect.targets ab.effect.body #[]
              s!"{whoS} may {first}{timesS}. When you do, {reflS}"
            | _ =>
              let first := formatMayAction s0 (recPrint { ctx with capitalize := false } targets s0 seenWho)
              let seen1 := mergeSlots seenWho (instrMentionedSlots s0)
              let rest := renderScopedOpt targets (.seq (steps.extract 1 steps.size)) seen1
              if rest.isEmpty then s!"{whoS} may {first}{timesS}"
              else s!"{whoS} may {first}{timesS}. If {whoS} {doS}, {rest}"
          else if hge : steps.size >= 2 then
            let s0 := steps[0]'(by omega)
            let first := formatMayAction s0 (recPrint { ctx with capitalize := false } targets s0 seenWho)
            let seen1 := mergeSlots seenWho (instrMentionedSlots s0)
            let rest := renderScopedOpt targets (.seq (steps.extract 1 steps.size)) seen1
            if rest.isEmpty then s!"{whoS} may {first}{timesS}"
            else s!"{whoS} may {first}{timesS}. If {whoS} {doS}, {rest}"
          else
            s!"{whoS} may {formatMayAction onYes (renderScopedOpt targets onYes seenWho)}{timesS}"
        | .bind _ step (.queueReflexiveTrigger ab) =>
          let first := formatMayAction step (recPrint { ctx with capitalize := false } targets step seenWho)
          let reflS := renderScopedOpt ab.effect.targets ab.effect.body #[]
          s!"{whoS} may {first}{timesS}. When you do, {reflS}"
        | .bind _ (.moveZone .triggerSubject .graveyard .sacrifice { choice? := some { count := .exact (.const 1), .. }, .. }) (.player (.inspectLibrary spec)) =>
          let inspS := printInspectLibrary { ctx with capitalize := false } targets spec
          s!"{whoS} may sacrifice one of them{timesS}. If {whoS} {doS}, {inspS}"
        | .bind v step@(.moveZone (.filter .triggerSubject (.inZone .graveyard)) .exile .exile { linkToSource := true, .. })
            cont@(.ifCond (.stepSucceeded v') (.moveZone (.diff (.linkedExile .this) (.stepObjects v'')) .graveyard .put retMods) .noop) =>
          if v == v' && v == v'' && retMods == {} then
            s!"{whoS} may exile that card. If {whoS} {doS}, return each other card exiled with {ctx.selfRef} to its owner's graveyard"
          else
            let first := formatMayAction step (recPrint { ctx with capitalize := false } targets step seenWho)
            let seen1 := mergeSlots seenWho (instrMentionedSlots step)
            let rest := renderScopedOpt targets cont seen1
            if rest.isEmpty then s!"{whoS} may {first}{timesS}"
            else s!"{whoS} may {first}{timesS}. If {whoS} {doS}, {rest}"
        | .bind v step@(.player (.schemeAction true)) (.ifCond (.stepSucceeded v') cont .noop)
        | .bind v step@(.permanent (.transform _)) (.ifCond (.stepSucceeded v') cont .noop) =>
          let first := formatMayAction step (recPrint { ctx with capitalize := false } targets step seenWho)
          let seen1 := mergeSlots seenWho (instrMentionedSlots step)
          let rest := renderScopedOpt targets (if v == v' then cont else .ifCond (.stepSucceeded v') cont .noop) seen1
          if rest.isEmpty then s!"{whoS} may {first}{timesS}"
          else s!"{whoS} may {first}{timesS}. If {whoS} {doS}, {rest}"
        | .bind v step@(.moveZone .this .exile .exile _) (.ifCond (.stepSucceeded v') cont@(.player (.inspectLibrary _)) .noop) =>
          let first := formatMayAction step (recPrint { ctx with capitalize := false } targets step seenWho)
          let seen1 := mergeSlots seenWho (instrMentionedSlots step)
          let rest := renderScopedOpt targets (if v == v' then cont else .ifCond (.stepSucceeded v') cont .noop) seen1
          if rest.isEmpty then s!"{whoS} may {first}{timesS}"
          else s!"{whoS} may {first}{timesS}. If {whoS} {doS}, {rest}"
        | .bind _ step cont =>
          let first := formatMayAction step (recPrint { ctx with capitalize := false } targets step seenWho)
          let seen1 := mergeSlots seenWho (instrMentionedSlots step)
          let rest := renderScopedOpt targets cont seen1
          if rest.isEmpty then s!"{whoS} may {first}{timesS}"
          else s!"{whoS} may {first}{timesS}. If {whoS} {doS}, {rest}"
        | .player (.inspectLibrary spec) =>
          let isOutside := match spec.source with | .outsideTheGame .. => true | _ => false
          if isOutside then
            s!"{whoS} may {formatMayAction onYes (renderScopedOpt targets onYes seenWho)}{timesS}"
          else
            let inspS := printInspectLibrary { ctx with capitalize := false } targets spec
            match inspS.splitOn ". " with
            | head :: tail :: rest =>
              let tailLower :=
                match tail.toList with
                | ch :: cs => String.ofList (ch.toLower :: cs)
                | [] => ""
              let tailRest := String.intercalate ". " (tailLower :: rest)
              s!"{whoS} may {head}{timesS}. If {whoS} {doS}, {tailRest}"
            | _ => s!"{whoS} may {inspS}{timesS}"
        | .life (.set .you amt) =>
          if who == .you then s!"you may have your life total become {printVal ctx amt}{timesS}"
          else s!"{whoS} may {stripOptSubj (renderScopedOpt targets onYes seenWho)}{timesS}"
        | _ =>
          s!"{whoS} may {formatMayAction onYes (renderScopedOpt targets onYes seenWho)}{timesS}"
      match onNo with
      | .noop => baseYes
      | _ => s!"{baseYes}. Otherwise, {renderScopedOpt targets onNo seenWho}"
  let fullBase := if choosePfx.isEmpty then base else s!"{choosePfx}{capitalizeAscii base}"
  applyCap ctx fullBase

@[noinline] private def printForEachCore (h : PrintOracleHooks)
    (recPrint : PrintCtx → TargetSpec → Instruction → Array Nat → String)
    (ctx : PrintCtx) (targets : TargetSpec) (iter : ForEachSpec) (v : VarId)
    (body : Instruction) (anaphor0 : Array Nat) : String :=
  let specialForEach? : Option String :=
    match iter, body with
    | .eachObject (.target i), .chooseModes spec =>
      if h2 : spec.isVillainousChoice ∧ spec.chooseAtResolution ∧ spec.modes.size = 2 then
        if spec.chooser? == some (.controllerOf (.stepObjects v)) then
          let slotS := printSlotRef targets i "target creatures"
          let m0 := recPrint { ctx with capitalize := true } (spec.modes[0]'(by omega)).targets (spec.modes[0]'(by omega)).body anaphor0
          let m1 := recPrint { ctx with capitalize := false } (spec.modes[1]'(by omega)).targets (spec.modes[1]'(by omega)).body anaphor0
          some (applyCap ctx s!"choose {slotS}. For each of them, that creature's controller faces a villainous choice — {m0}, or {m1}")
        else none
      else none
    | .eachObject (.inZones .battlefield (.not (.hasSubtype (.literal sub)))),
      .permanent (.chooseCounterModify (.stepObjects v1) true false true) =>
      if v == v1 && sub == .saga then
        some (applyCap ctx "for each non-Saga permanent, choose a counter on it. You may put an additional counter of that kind on that permanent")
      else none
    | .eachPlayer pf false, .chooseModes spec =>
      if h2 : spec.isVillainousChoice ∧ spec.chooseAtResolution ∧ spec.modes.size = 2 then
        if spec.chooser? == some (.stepPlayers v) then
          let pfRaw := toOracleStr pf { ctx with plural := false, capitalize := false }
          let whoS :=
            match pf with
            | { relation := .opponent, pred := .any } => "each opponent"
            | { relation := .anyPlayer, pred := .any } => "each player"
            | _ =>
              if pfRaw.startsWith "an " then s!"each {(pfRaw.drop 3).copy}"
              else if pfRaw.startsWith "a " then s!"each {(pfRaw.drop 2).copy}"
              else s!"each {pfRaw}"
          let m0 := recPrint { ctx with capitalize := true } (spec.modes[0]'(by omega)).targets (spec.modes[0]'(by omega)).body anaphor0
          let m1 := recPrint { ctx with capitalize := false } (spec.modes[1]'(by omega)).targets (spec.modes[1]'(by omega)).body anaphor0
          some (applyCap ctx s!"{whoS} faces a villainous choice — {m0}, or {m1}")
        else none
      else none
    | .eachPlayer { relation := .anyPlayer, pred := .matchesExpr (who@(.target _)) } false,
      .moveZone (.topOfLibrary (.stepPlayers v1) amt) .graveyard .mill m1 =>
      if v == v1 && m1 == {} then
        let whoS := printPlayerRef ctx targets who anaphor0
        let amtS := printVal ctx amt
        some (applyCap ctx s!"{whoS} each mill cards equal to {amtS}")
      else none
    | .eachPlayer { relation := .anyPlayer, pred := .any } false,
      .moveZone (.topOfLibrary (.stepPlayers v1) amt) .exile .exile
        { grantPlayPerm? := some { duration := dur, landsAllowed := true, freeCast := false, beneficiary? := some (.stepPlayers v2), .. }, .. } =>
      if v == v1 && v == v2 && (dur == .untilNextTurnOf .you || dur == .untilYourNextStep .end) then
        let cardsS := match printCountInt amt with
          | some 1 => "the top card"
          | some n => s!"the top {englishNumber n} cards"
          | none => s!"the top {printVal ctx amt} cards"
        if dur == .untilYourNextStep .end then
          some (applyCap ctx s!"each player exiles {cardsS} of their library. Until your next end step, each player may play the card they exiled this way")
        else
          some (applyCap ctx s!"each player exiles {cardsS} of their library. Until your next turn, players may play cards they exiled this way")
      else none
    | .eachPlayer { relation := .anyPlayer, pred := .any } false,
      .optional (.stepPlayers v1) (some { items := #[.discard (.count (.const 1)) .hand], .. }) .noop
        (.life (.lose (.stepPlayers v2) amt)) 1 =>
      if v == v1 && v == v2 then
        some (applyCap ctx s!"each player may discard a card. Each player who doesn't loses {printVal ctx amt} life")
      else none
    | .eachPlayer pf false,
      .optional (.stepPlayers v1) (some { items := #[.sacrifice (.count (.const 1)) (.filter pred)], .. }) .noop onNo 1 =>
      if v == v1 && (pf == PlayerFilter.opponent || pf == PlayerFilter.any) then
        let who := if pf == PlayerFilter.opponent then "each opponent" else "each player"
        let whoCap := if pf == PlayerFilter.opponent then "Each opponent" else "Each player"
        let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
        let onNoRaw := recPrint { ctx with capitalize := false } targets onNo anaphor0
        let onNoTail :=
          if onNoRaw.startsWith "that player " then (onNoRaw.drop "that player ".length).copy
          else onNoRaw
        some (applyCap ctx s!"{who} may sacrifice {indefinite pS} {pS}. {whoCap} who doesn't {onNoTail}")
      else none
    | .eachPlayer pf false,
      .bind vD (.moveZone (.inZones zs .anyObject) .graveyard .discard { choice? := some { chooser := .player (.stepPlayers v1), count := .exact (.const 1), .. }, .. })
        (.ifCond (.cmp .lt (.aggregate .count .one (.filter (.stepObjects vD') matchPred)) (.const 1)) (.life (.lose (.stepPlayers v2) amt)) .noop) =>
      if v == v1 && v == v2 && vD == vD' && zs == .handOf (.stepPlayers v) &&
          (pf == .opponent || pf == .any) then
        let who := if pf == .opponent then "each opponent" else "each player"
        let predS :=
          if matchPred == .not (.hasType .land) then "a nonland card"
          else
            let raw := toOracleStr matchPred { ctx with plural := false, capitalize := false }
            let noun := if raw.endsWith " card" then raw else s!"{raw} card"
            s!"{indefinite noun} {noun}"
        some (applyCap ctx s!"{who} discards a card, then {who} who didn't discard {predS} this way loses {printVal ctx amt} life")
      else none
    | .eachPlayer pf false,
      .bind vD (.moveZone (.inZones zs .anyObject) .graveyard .discard { choice? := some { chooser := .player (.stepPlayers v1), count := .exact (.const 1), .. }, .. })
        (.ifCond (.not (.stepSucceeded vD')) (.life (.lose (.stepPlayers v2) amt)) .noop) =>
      if v == v1 && v == v2 && vD == vD' && zs == .handOf (.stepPlayers v) &&
          (pf == .opponent || pf == .any) then
        let who := if pf == .opponent then "each opponent" else "each player"
        let whoCap := if pf == .opponent then "Each opponent" else "Each player"
        some (applyCap ctx s!"{who} discards a card. {whoCap} who can't loses {printVal ctx amt} life")
      else none
    | .eachPlayer pf false,
      .bind vD (.moveZone (.inZones zs .anyObject) .graveyard .discard { choice? := some { chooser := .player (.stepPlayers v1), count := .exact (.const 1), .. }, .. })
        (.ifCond (.not (.stepSucceeded vD')) (.player (.drawCards .you amt false)) .noop) =>
      if v == v1 && vD == vD' && zs == .handOf (.stepPlayers v) &&
          (pf == .opponent || pf == .any) then
        let who := if pf == .opponent then "each opponent" else "each player"
        let drawS := match printCountInt amt with
          | some 1 => "a card"
          | some n => s!"{englishNumber n} cards"
          | none => s!"{printVal ctx amt} cards"
        some (applyCap ctx s!"{who} discards a card. For {who} who can't, you draw {drawS}")
      else none
    | .eachPlayer pf false,
      .bind vD (.moveZone (.inZones zs .anyObject) .graveyard .discard { choice? := some { chooser := .player (.stepPlayers v1), count := .exact (.const 1), .. }, .. })
        (.ifCond (.not (.stepSucceeded vD')) onFail .noop) =>
      if v == v1 && vD == vD' && zs == .handOf (.stepPlayers v) &&
          (pf == .opponent || pf == .any) then
        let who := if pf == .opponent then "each opponent" else "each player"
        let onFailS := recPrint { ctx with capitalize := false } targets onFail anaphor0
        some (applyCap ctx s!"{who} discards a card. For {who} who can't, {onFailS}")
      else none
    | .eachPlayer { relation := .anyPlayer, pred := .any } false,
      .moveZone (.inZones zs (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v1) }]))
        .graveyard .sacrifice { choice? := some { chooser := .controller, count := .exact (.const 1), invertSelection := true, onePerType := #[], .. }, .. } =>
      if v == v1 && zs == .battlefield then
        some (applyCap ctx "for each player, choose a creature that player controls. Each player sacrifices all creatures they control not chosen this way")
      else none
    | .eachPlayer pf false,
      .bind vS (.moveZone (.inZones zs (.all ps)) .graveyard .sacrifice { choice? := some { chooser := .player (.stepPlayers v1), count := .exact (.const 1), .. }, .. })
        (.ifCond (.not (.stepSucceeded vS')) onFail .noop) =>
      if v == v1 && vS == vS' && zs == .battlefield &&
          (pf == .opponent || pf == .any) then
        let ctrlPred := ObjectPred.controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v) }
        if ps.contains ctrlPred then
          let who := if pf == .opponent then "each opponent" else "each player"
          let whoCap := if pf == .opponent then "Each opponent" else "Each player"
          let basePred := ObjectPred.andAll (ps.filter (· != ctrlPred))
          let baseS := toOracleStr basePred { ctx with plural := false, capitalize := false }
          let onFailRaw := recPrint { ctx with capitalize := false } targets onFail anaphor0
          let onFailTail :=
            if onFailRaw.startsWith "that player " then (onFailRaw.drop "that player ".length).copy
            else onFailRaw
          some (applyCap ctx s!"{who} sacrifices {indefinite baseS} {baseS} of their choice. {whoCap} who can't {onFailTail}")
        else none
      else none
    | .eachPlayer { relation := .anyPlayer, pred := .any } false,
      .optional (.stepPlayers v1) none
        (.seq #[.moveZone (.inZones { zones := #[.hand, .graveyard], owner := .ofPlayer (.stepPlayers v2) } .anyObject)
                  (.library .owner .shuffledIn false false) .shuffleIntoLibrary m1,
                .player (.drawCards (.stepPlayers v3) (.const 7) false)]) .noop 1 =>
      if v == v1 && v == v2 && v == v3 && m1 == {} then
        some (applyCap ctx "each player may shuffle their hand and graveyard into their library, then each player who does draws seven cards")
      else none
    | .eachPlayer pf false,
      .moveZone (.inZones _ (.controlledBy _)) .graveyard .sacrifice
        { choice? := some ch, .. } =>
      if !ch.onePerType.isEmpty && ch.invertSelection && ch.chooser == .player (.stepPlayers v) then
        let who := if pf == .opponent then "each opponent" else "each player"
        some (applyCap ctx s!"{who} chooses a permanent they control of each permanent type and sacrifices the rest")
      else none
    | .eachPlayer pf false,
      .moveZone (.inZones _ (.all #[.not (.hasType .land), .controlledBy _])) .graveyard .sacrifice
        { choice? := some ch, .. } =>
      if !ch.onePerType.isEmpty && ch.invertSelection then
        let typeList := ch.onePerType.toList.map fun ct => s!"{indefinite ct.oracleWord} {ct.oracleWord}"
        let joinedTypes :=
          match typeList.reverse with
          | [] => ""
          | [a] => a
          | [b, a] => s!"{a} and {b}"
          | last :: restRev => s!"{String.intercalate ", " restRev.reverse}, and {last}"
        if ch.chooser == .player (.stepPlayers v) && (pf == .opponent || pf == .any) then
          let who := if pf == .opponent then "each opponent" else "each player"
          some (applyCap ctx s!"{who} chooses {joinedTypes} from among the nonland permanents they control, then sacrifices the rest")
        else if pf == .any then
          some (applyCap ctx s!"for each player, you choose from among the permanents that player controls {joinedTypes}. Then each player sacrifices all other nonland permanents they control")
        else none
      else none
    | .eachPlayer { relation := .anyPlayer, pred := .matchesExpr (.target i) } false,
      .moveZone (.inZones zs .anyObject) (.battlefield (.player (.stepPlayers v1))) .put
        { enterAsManifest := true, choice? := some { chooser := .player (.stepPlayers v2), count := .exact cnt, .. }, .. } =>
      if v == v1 && v == v2 && zs == .handOf (.stepPlayers v) then
        let tgtS := printSlotRef targets i "target players"
        let cntS := match printCountInt cnt with
          | some 1 => "a card"
          | some n => s!"{englishNumber n} cards"
          | none => s!"{printVal ctx cnt} cards"
        some (applyCap ctx s!"{tgtS} each manifest {cntS} from their hands")
      else none
    | .eachObject (.stepObjects _),
      .player (.drawCards (.controllerOf (.stepObjects v')) (.const 1) false) =>
      if v == v' then
        some (applyCap ctx "for each permanent exiled this way, its controller draws a card")
      else none
    | .eachObject (.stepObjects _),
      .stack (.mayCastOrPlay (.stepObjects v') gpp) =>
      if v == v' && gpp.beneficiary? == some (.ownerOf (.stepObjects v')) &&
          gpp.duration == .untilEndOfNextTurnOf (.ownerOf (.stepObjects v')) && gpp.landsAllowed then
        some (applyCap ctx "for each of those cards, its owner may play it until the end of their next turn")
      else none
    | .eachObject (.stepObjects _),
      .player (.searchLibrary sp) =>
      if sp.searcher == .controllerOf (.stepObjects v) &&
          sp.zones == .libraryOf (.controllerOf (.stepObjects v)) &&
          sp.filter == .all #[.hasSupertype .basic, .hasType .land] &&
          sp.dest == .battlefield .controller && sp.mods.tapped && sp.shuffle then
        some (applyCap ctx "for each creature exiled this way, its controller searches their library for a basic land card. Those players put those cards onto the battlefield tapped, then shuffle")
      else none
    | .chosenObjects .you (.inZones zs (.isKind .damageSource)) (.exact (.const 1)),
      .installEffect (.applyReplacement .untilEndOfTurn (.preventDamageToPlayer .you none false (some (.sameAs (.stepVar v'))) none false none true true false false)) =>
      if v == v' && zs == { zones := #[.battlefield, .stack, .graveyard, .exile, .command], owner := .any } then
        some (applyCap ctx "the next time a source of your choice would deal damage to you this turn, prevent that damage. If damage is prevented this way, this spell deals that much damage to that source's controller")
      else none
    | .chosenObjects .you (.inZones zs (.isKind .damageSource)) (.exact (.const 1)),
      .installEffect (.applyReplacement .untilEndOfTurn (.preventDamageToPlayerReflexive .you none false (some (.sameAs (.stepVar v'))) true reflEff)) =>
      if v == v' && zs == { zones := #[.battlefield, .stack, .graveyard, .exile, .command], owner := .any } then
        let effS :=
          match reflEff.body with
          | .seq #[a, b] =>
            let aS := printScopedSemiCore h ctx reflEff.targets a #[]
            let bS := printScopedSemiCore h ctx reflEff.targets b #[]
            s!"{aS} and {bS}"
          | _ => h.printEffect { ctx with capitalize := false } reflEff
        some (applyCap ctx s!"the next time a source of your choice would deal damage to you this turn, prevent that damage. When damage is prevented this way, {effS}")
      else none
    | .eachPlayer { relation := .anyPlayer, pred := .matchesExpr (.target i) } false,
      .optional (.stepPlayers v1) none (.player (.searchLibrary sp)) .noop 1 =>
      if v == v1 && sp.searcher == .stepPlayers v && sp.zones == .libraryOf (.stepPlayers v) &&
          sp.dest == .battlefield (.player (.stepPlayers v)) && sp.shuffle && !sp.reveal then
        let tgtS := printSlotRef targets i "any number of target players"
        let spYou : SearchLibrarySpec := { sp with searcher := .you, zones := .yourLibrary, dest := .battlefield .controller }
        let searchS := (printSearchLibrary { ctx with capitalize := false } targets spYou).replace "your library" "their library"
          |>.replace "onto the battlefield" "onto the battlefield under their control"
        some (applyCap ctx s!"{tgtS} may each {searchS}")
      else none
    | .eachPlayer .any false,
      .optional (.stepPlayers v1) none
        (.moveZone (.inZones { zones := #[.hand], owner := .ofPlayer (.stepPlayers v2) } (.isKind .permanentCard))
          (.battlefield (.player (.stepPlayers v3))) .put
          { choice? := some { chooser := .player (.stepPlayers v4), count := .exact (.const 1), .. }, .. }) .noop 1 =>
      if v == v1 && v == v2 && v == v3 && v == v4 then
        some (applyCap ctx "starting with you, each player may put a permanent card from their hand onto the battlefield")
      else none
    | .eachPlayer { relation := .anyPlayer, pred := .not (.controlsMost (.hasType .land)) } false,
      .player (.searchLibrary sp) =>
      if sp.searcher == .stepPlayers v && sp.dest == .hand .owner && sp.reveal && sp.shuffle &&
          sp.filter == .all #[.hasSupertype .basic, .hasType .land, .isKind .card] then
        some (applyCap ctx "each player who controls fewer lands than the player who controls the most lands searches their library for a number of basic land cards less than or equal to the difference, reveals them, puts them into their hand, then shuffles")
      else none
    | .eachPlayer .opponent false,
      .optional (.stepPlayers v1) none
        (.bind vSac (.moveZone (.inZones zsB (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v2) }])) .graveyard .sacrifice { choice? := some { chooser := .player (.stepPlayers v3), count := .exact (.const 1), .. }, .. })
          (.ifCond (.stepSucceeded vSac1)
            (.ifCond (.cmp .ge (.objectStat .toughness (.stepObjects vSac2)) (.const 4))
              (.create (.tokens .you (.const 2) (.predefined .food #[]) mF2))
              (.create (.tokens .you (.const 1) (.predefined .food #[]) mF1))) .noop)) .noop 1 =>
      if zsB == .battlefield && v == v1 && v == v2 && v == v3 && vSac == vSac1 && vSac == vSac2 && mF1 == {} && mF2 == {} then
        some (applyCap ctx "each opponent may sacrifice a creature. If they do, you create a Food token. You create two Food tokens instead if the sacrificed creature's toughness was 4 or greater")
      else none
    | .eachPlayer .any false,
      .player (.inspectLibrary { source := .revealUntil (.stepPlayers v1) (.isKind .permanentCard) (.const 1) false, action := .moveAll (.battlefield (.player (.stepPlayers v2))) m1, rest := .bottomRandom, chooser := .stepPlayers v3 }) =>
      if v == v1 && v == v2 && v == v3 && m1 == {} then
        some (applyCap ctx "each player reveals cards from the top of their library until they reveal a permanent card, puts it onto the battlefield, and puts the rest on the bottom of their library in a random order")
      else none
    | .eachPlayer .opponent false,
      .moveZone (.bottomOfLibrary (.stepPlayers v1) (.const 1)) .exile .exile m1 =>
      if v == v1 && m1 == { enterFaceDown := true } then
        some (applyCap ctx "exile the bottom card of each opponent's library face down")
      else none
    | .eachPlayer pf false,
      .moveZone (.inZones zs pred) (.battlefield (.player (.stepPlayers v2))) .put
        { choice? := some { chooser := .player (.stepPlayers v3), count := .exact (.const 1), atRandom := false, revealFirst := false, filter? := none, groupConstraint? := none, extremeMetric? := none, invertSelection := false, unlessMatching? := none, onePerType := #[], .. }, tapped := false, .. } =>
      if v == v2 && v == v3 && zs == .graveyardOf (.stepPlayers v) && (pf == .any || pf == .opponent) then
        let whoS := if pf == .opponent then "each opponent" else "each player"
        let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
        let cardS :=
          if pred == .anyObject || pred == .isKind .card then "a card"
          else if pS.endsWith " card" then s!"{indefinite pS} {pS}"
          else s!"{indefinite pS} {pS} card"
        some (applyCap ctx s!"{whoS} puts {cardS} from their graveyard onto the battlefield")
      else none
    | .eachObject src,
      .damage (.fight (.stepObjects v1) dst true false) =>
      if v == v1 && (dst == .triggerSubject ||
          (dst != .stepObjects v && match src with | .inZones .. => true | .target _ => true | _ => false)) then
        let dstS := if dst == .triggerSubject then "that creature" else printObjRef { ctx with capitalize := false } targets dst anaphor0
        match src with
        | .target sIdx =>
          let srcS := if anaphor0.contains sIdx then "they" else printSlotRef targets sIdx "target creatures"
          some (applyCap ctx s!"{srcS} each deal damage equal to their power to {dstS}")
        | _ =>
          let srcS := printObjRef { ctx with plural := false, capitalize := false } targets src anaphor0
          some (applyCap ctx s!"each {srcS} deals damage equal to its power to {dstS}")
      else none
    | .eachObject src,
      .damage (.deal (.stepObjects v1) dt (.objectStat .power (.stepObjects v2)) fl) =>
      if v == v1 && v == v2 && fl == {} then
        let srcIsInZones : Bool := match src with | .inZones .. => true | _ => false
        let srcIsTarget : Bool := match src with | .target _ => true | _ => false
        let dstS? : Option String :=
          match dt with
          | .objects .triggerSubject => some "that creature"
          | .objects dst =>
            if (srcIsInZones || srcIsTarget) && dst != .stepObjects v then
              some (printObjRef { ctx with capitalize := false } targets dst anaphor0)
            else none
          | .targetSlot idx =>
            if srcIsInZones || srcIsTarget then some (printSlotRef targets idx "target creature")
            else none
          | _ => none
        match dstS? with
        | some dstS =>
          match src with
          | .target sIdx =>
            let srcS := if anaphor0.contains sIdx then "they" else printSlotRef targets sIdx "target creatures"
            some (applyCap ctx s!"{srcS} each deal damage equal to their power to {dstS}")
          | _ =>
            let srcS := printObjRef { ctx with plural := false, capitalize := false } targets src anaphor0
            some (applyCap ctx s!"each {srcS} deals damage equal to its power to {dstS}")
        | none => none
      else none
    | .eachObject src,
      .damage (.deal (.stepObjects v1) (.players (.controllerOf (.stepObjects v2))) amt fl) =>
      if v == v1 && v == v2 && fl == {} then
        let srcS := printObjRef { ctx with plural := false, capitalize := false } targets src anaphor0
        some (applyCap ctx s!"each {srcS} deals {printVal ctx amt} damage to its controller")
      else none
    | .eachObject src,
      .damage (.deal (.stepObjects v1) (.players (.ownerOf (.stepObjects v2))) amt fl) =>
      if v == v1 && v == v2 && fl == {} then
        let srcS := printObjRef { ctx with plural := false, capitalize := false } targets src anaphor0
        some (applyCap ctx s!"each {srcS} deals {printVal ctx amt} damage to its owner")
      else none
    | .eachPlayer pf true,
      .moveZone (.inZones zs (.all ps)) .graveyard .sacrifice { choice? := none, .. } =>
      if zs == .battlefield && (pf == .any || pf == .opponent) then
        let who := if pf == .opponent then "each opponent" else "each player"
        let ctrlPred := ObjectPred.controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v) }
        if ps.contains ctrlPred then
          let nonCtrl := ps.filter (· != ctrlPred)
          let predPl :=
            if nonCtrl.isEmpty then "permanents they control"
            else if nonCtrl == #[.colorCount .ge 1] then "permanents they control that are one or more colors"
            else s!"{toOracleStr (ObjectPred.andAll nonCtrl) { ctx with plural := true, capitalize := false }} they control"
          some (applyCap ctx s!"{who} sacrifices all {predPl}")
        else none
      else none
    | .eachPlayer pf true,
      .moveZone (.inZones zs (.all ps)) .graveyard .sacrifice { choice? := some ch, .. } =>
      if zs == .battlefield && (pf == .any || pf == .opponent) then
        match ch.count with
        | .exact (.binary op (.aggregate .count .one _) (.const 2)) =>
          if op == .divFloor || op == .divCeil then
            let who := if pf == .opponent then "each opponent" else "each player"
            let nonCtrl := ps.filter fun | .controlledBy _ => false | _ => true
            let predPl :=
              if nonCtrl.isEmpty then "permanents"
              else toOracleStr (ObjectPred.andAll nonCtrl) { ctx with plural := true, capitalize := false }
            let dir := if op == .divCeil then "up" else "down"
            some (applyCap ctx s!"{who} sacrifices half the {predPl} they control of their choice, rounded {dir}")
          else none
        | _ => none
      else none
    | .eachPlayer .opponent false,
      .moveZone (.inZones zs (.all ps)) (.hand .owner) .returnToHand { choice? := some ch, .. } =>
      if zs == .battlefield && ch.chooser == .player (.stepPlayers v) &&
          ch.count == .exact (.const 1) && ch.extremeMetric? == some (true, .stat .manaValue) then
        let ctrlPred := ObjectPred.controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v) }
        if ps.contains ctrlPred then
          let basePred := ObjectPred.andAll (ps.filter (· != ctrlPred))
          let baseS := toOracleStr basePred { ctx with plural := false, capitalize := false }
          let hasCrea := match basePred with
            | .hasType .creature => true
            | .all xs => xs.contains (.hasType .creature)
            | _ => false
          if hasCrea then
            some (applyCap ctx s!"each opponent chooses {indefinite baseS} {baseS} with the greatest mana value among creatures they control. Return those creatures to their owners' hands")
          else
            some (applyCap ctx s!"each opponent returns {indefinite baseS} {baseS} they control with the greatest mana value among permanents they control to its owner's hand")
        else none
      else none
    | .eachPlayer .opponent false,
      .moveZone (.inZones zs (.all ps)) .graveyard .destroy { choice? := some ch, .. } =>
      if zs == .battlefield && ch.chooser == .controller && ch.count == .exact (.const 1) &&
          ch.filter?.isNone && ch.extremeMetric?.isNone && !ch.invertSelection && !ch.atRandom then
        let ctrlPred := ObjectPred.controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v) }
        if ps.contains ctrlPred then
          let basePred := ObjectPred.andAll (ps.filter (· != ctrlPred))
          let baseS := toOracleStr basePred { ctx with plural := false, capitalize := false }
          some (applyCap ctx s!"for each opponent, choose {indefinite baseS} {baseS} that player controls. Destroy the chosen permanents")
        else none
      else none
    | .eachObject (.stepObjects _),
      .life (.lose (.ownerOf (.stepObjects v1)) (.objectStat .manaValue (.stepObjects v2))) =>
      if v == v1 && v == v2 then
        some (applyCap ctx "each player who owns a spell you cast this way loses life equal to its mana value")
      else none
    | .eachObject (.inZones zs (.controlledBy { relation := .opponent, pred := .any })),
      .unlessPays (.controllerOf (.stepObjects v')) cost (.stack (.counterStack (.stepObjects v'') false false none true false false false false)) =>
      if zs == .stack && v == v' && v == v'' then
        some (applyCap ctx s!"for each spell and ability your opponents control, counter it unless its controller pays {cost.toInlinePhrase}")
      else none
    | .eachPlayer .any false,
      .bind vTop (.player (.reveal (.stepPlayers vP1) (.topOfLibrary (.stepPlayers vP2) (.const 1)) none false false))
        (.seq #[.life (.lose (.stepPlayers vP3) (.objectStat .manaValue (.stepObjects vTop1))),
                .moveZone (.stepObjects vTop2) (.hand .owner) .put mPut]) =>
      if v == vP1 && v == vP2 && v == vP3 && vTop == vTop1 && vTop == vTop2 && mPut == {} then
        some (applyCap ctx "each player reveals the top card of their library, loses life equal to that card's mana value, then puts it into their hand")
      else none
    | _, _ => none
  if let some res := specialForEach? then res
  else
  let pref :=
    match iter with
    | .eachPlayer { relation := .anyPlayer, pred := .matchesExpr (.target i) } sim =>
      let whoS := printSlotRef targets i "target player"
      if sim then s!"for each {whoS} simultaneously" else s!"for each {whoS}"
    | .eachPlayer pf sim =>
      let whoS := toOracleStr pf { ctx with capitalize := false }
      if sim then s!"for each {whoS} simultaneously" else s!"for each {whoS}"
    | .eachObject .triggerSubject => "for each of them"
    | .eachObject o => s!"for each {printObjRef { ctx with plural := false } targets o anaphor0}"
    | .chosenObjects ch o cnt =>
      let whoS := printPlayerRef ctx targets ch anaphor0
      let seenCh := mergeSlots anaphor0 (playerMentionedSlots ch)
      let verb := if ch == PlayerExpr.you then "choose" else "chooses"
      let cntS := printExprCount ctx cnt
      let oAnaph :=
        match ch with
        | .target _ =>
          ({ onObjectPred := fun
               | .controlledBy { relation := .anyPlayer, pred := .matchesExpr p } =>
                 if p == ch then .controlledBy .thatPlayer else .controlledBy { relation := .anyPlayer, pred := .matchesExpr p }
               | .ownedBy { relation := .anyPlayer, pred := .matchesExpr p } =>
                 if p == ch then .ownedBy .thatPlayer else .ownedBy { relation := .anyPlayer, pred := .matchesExpr p }
               | p => p } : ExprTransform).mapObjectExpr o
        | _ => o
      let objS := printObjRef { ctx with plural := true } targets oAnaph seenCh
      s!"{whoS} {verb} {cntS} of {objS}, then for each of them"
    | .eachTargetSlot => "for each target"
    | .repeatTimes c => s!"repeat {printVal ctx c} times"
  let bodyS :=
    match iter, body with
    | .eachObject _, .create (.tokens .you (.const 1) (.copyOf (.stepObjects v') copyMods) mods) =>
      if v == v' then
        let modParts := copyMods.toList.filterMap h.printCopyModPhrase?
        let exceptS := if modParts.isEmpty then "" else s!", except {String.intercalate ", " modParts}"
        let tapS := if mods.tapped then "tapped " else ""
        s!"create a {tapS}token that's a copy of it{exceptS}{printEnterMods ctx targets mods anaphor0}"
      else recPrint { ctx with capitalize := false } targets body anaphor0
    | .eachObject _, .create (.tokens .you cnt spec mods) =>
      if mods.attachTo? == some (.stepObjects v) then
        let baseS := printCreateOp h { ctx with capitalize := false } targets (.tokens .you cnt spec { mods with attachTo? := none }) anaphor0
        s!"{baseS} attached to it"
      else recPrint { ctx with capitalize := false } targets body anaphor0
    | .eachObject _, .permanent (.attachToPlayer (.stepObjects v') who _) =>
      if v == v' then
        s!"attach it to {printPlayerRef ctx targets who anaphor0}"
      else recPrint { ctx with capitalize := false } targets body anaphor0
    | .eachObject _, .installEffect (.applyContinuous (.whileHasCounter (.stepObjects v1) k) (.stepObjects v2) (.grantTriggered trs)) =>
      if v == v1 && v == v2 then
        let parts := trs.toList.map fun ab =>
          let s := h.printTriggeredAbility ab
          let sDot := if s.endsWith "." || s.endsWith "\"" then s else s!"{s}."
          s!"\"{sDot}\""
        s!"it has {String.intercalate " and " parts} for as long as it has {k.countersPhrase 1} on it"
      else recPrint { ctx with capitalize := false } targets body anaphor0
    | .eachPlayer _, .seq _ =>
      printScopedSemiCore h ctx targets body anaphor0
    | .eachPlayer pf false, .unlessPays (.stepPlayers v1) cost (.life (.lose (.stepPlayers v2) amt)) =>
      if v == v1 && v == v2 then
        let whoS :=
          if pf == .opponent then "each opponent"
          else if pf == .any then "each player"
          else s!"each {toOracleStr pf { ctx with capitalize := false }}"
        let cStr := cost.toInlinePhrase
        let conjThird (seg : String) : String :=
          let t := lowerFirstAscii seg.trimAscii.copy
          let verbs : List (String × String) := [
            ("sacrifice ", "sacrifices "), ("discard ", "discards "), ("pay ", "pays "),
            ("exile ", "exiles "), ("tap ", "taps "), ("untap ", "untaps "), ("return ", "returns "),
            ("remove ", "removes "), ("mill ", "mills ")
          ]
          match verbs.find? (fun (a, _) => t.startsWith a) with
          | some (a, b) => b ++ (t.drop a.length).copy
          | none => s!"pays {t}"
        let lowC := lowerFirstAscii cStr
        let payS :=
          if cStr.startsWith "{" then s!"pays {cStr}"
          else if lowC.startsWith "pay " then s!"pays {(lowC.drop 4).copy}"
          else String.intercalate " or " ((lowC.splitOn " or ").map fun (orSeg : String) =>
            String.intercalate ", " ((orSeg.splitOn ", ").map conjThird))
        s!"{whoS} loses {printVal ctx amt} life unless that player {payS}"
      else recPrint { ctx with capitalize := false } targets body anaphor0
    | _, _ =>
      recPrint { ctx with capitalize := false } targets body anaphor0
  match iter, body with
  | .repeatTimes tv, .create (.tokens .you (.const 1) (.predefined .incubator #[]) mInc) =>
    match mInc.counters.toList with
    | [(.plusOnePlusOne, val)] =>
      if mInc == { counters := #[(.plusOnePlusOne, val)] } then
        let timesS :=
          match printCountInt tv with
          | some 2 => "twice"
          | some n => s!"{englishNumber n} times"
          | none => s!"{printVal ctx tv} times"
        match printCountInt val with
        | some n => applyCap ctx s!"incubate {n} {timesS}"
        | none =>
          if val == .chosenX then applyCap ctx s!"incubate X {timesS}"
          else applyCap ctx s!"incubate X {timesS}, where X is {printVal ctx val}"
      else applyCap ctx s!"{pref}, {bodyS}"
    | _ => applyCap ctx s!"{pref}, {bodyS}"
  | .eachPlayer _ false, .unlessPays (.stepPlayers v1) _ (.life (.lose (.stepPlayers v2) _)) =>
    if v == v1 && v == v2 then applyCap ctx bodyS
    else applyCap ctx s!"{pref}, {bodyS}"
  | .repeatTimes (.counterCount (some k) obj), _ =>
    applyCap ctx s!"for each {k.oracleName} counter on {printObjRef ctx targets obj anaphor0}, {bodyS}"
  | .repeatTimes (.stepMetric .putOnTopCount _), _ =>
    applyCap ctx s!"for each card you put on top of your library this way, {bodyS}"
  | .repeatTimes (.binary .add .chosenX (.const 1)), _ =>
    applyCap ctx s!"{bodyS}. Repeat this process X more times"
  | .repeatTimes (.const n), _ =>
    if n >= 2 then
      let more := n.toNat - 1
      let moreS := if more == 1 then "once" else s!"{englishNumber more} more times"
      applyCap ctx s!"{bodyS}. Repeat this process {moreS}"
    else applyCap ctx s!"{pref}, {bodyS}"
  | _, _ => applyCap ctx s!"{pref}, {bodyS}"

partial def printInstructionWithCore (h : PrintOracleHooks) (ctx : PrintCtx) (targets : TargetSpec) (i : Instruction)
    (anaphor0 : Array Nat := #[]) : String :=
  let recPrint (c : PrintCtx) (t : TargetSpec) (inst : Instruction) (a : Array Nat) : String :=
    printInstructionWithCore h c t inst a
  match i with
  | .noop => ""
  | .seq steps =>
    match steps with
    | #[.player (.drawCards .you (.objectStat .manaValue (.target tIdx)) false false),
        .bind vOpp (.player (.choose .you .opponent))
          (.installEffect (.applyContinuous .indefinite (.target tIdx2) (.gainControl (.stepPlayers vOpp2))))] =>
      if tIdx == tIdx2 && vOpp == vOpp2 then
        let tS := printObjRef ctx targets (.target tIdx) anaphor0
        applyCap ctx s!"draw cards equal to the mana value of {tS}. An opponent gains control of that permanent"
      else printSeqCore recPrint ctx targets steps anaphor0
    | _ => printSeqCore recPrint ctx targets steps anaphor0
  | .bind v step cont =>
    let revealChooseMove? : Option String :=
      match step, cont with
      | .damage (.deal src to amt fl),
        .ifCond (.cmp .gt (.stepMetric .excessDamage v') (.const 0)) (.permanent (.transform .this)) .noop =>
        if v == v' && fl.excessToController then
          let dS := recPrint { ctx with capitalize := false } targets (.damage (.deal src to amt { fl with excessToController := false })) anaphor0
          some s!"{dS}. If excess damage would be dealt to that creature this way, instead that damage is dealt to that creature's controller and you transform {ctx.selfRef}"
        else none
      | .player (.choose .you (.creatureType #[])),
        .installEffect (.applyContinuous dur obj (.replaceSubtypeText (.fromStep v') toRef)) =>
        if v == v' then
          some (printApplyContinuousOp h { ctx with capitalize := false } targets dur obj (.replaceSubtypeText (.fromStep v') toRef) anaphor0)
        else none
      | .player (.inspectLibrary { source := .topCards .you (.const 1) false, action := .none, rest := .leaveInPlace, .. }),
        .ifCond (.exists (.stepObjects vL1))
          (.optional .you none
            (.bind vRev (.player (.reveal .you (.stepObjects vL2) none false false))
              (.ifCond (.all #[.exists (.stepObjects vRev1), .forAll (.stepObjects vRev2) (.any #[.hasType .instant, .hasType .sorcery])])
                (.permanent (.transform .this)) .noop))
            .noop 1)
          .noop =>
        if v == vL1 && v == vL2 && vRev == vRev1 && vRev == vRev2 then
          some "look at the top card of your library. You may reveal that card. If an instant or sorcery card is revealed this way, transform this creature"
        else none
      | .player (.reveal .you (.inZones { zones := #[.hand], owner := .ofPlayer .you } (.isKind .hasXInManaCost)) (some .anyNumber) false false),
        .player (.addMana .you { spec := .sequence #[(.colorless, .binary .mul (.const 2) (.stepMetric .movedCount v1))], restriction := some .onlyForCostsWithX, .. }) =>
        if v == v1 then
          some "reveal any number of cards with {X} in their mana cost in your hand. Add {C}{C} for each card revealed this way. Spend this mana only on costs that contain {X}"
        else none
      | .forEach (.eachPlayer { relation := .anyPlayer, pred := .matchesExpr (.target i) } false) vP
          (.moveZone (.inZones zs .anyObject) (.battlefield (.player (.stepPlayers vP1))) .put
            { enterAsManifest := true, choice? := some { chooser := .player (.stepPlayers vP2), count := .exact cnt, .. }, .. }),
        .player (.drawCards .you (.stepMetric .movedCount v1) false) =>
        if v == v1 && vP == vP1 && vP == vP2 && zs == .handOf (.stepPlayers vP) then
          let tgtS := printSlotRef targets i "target players"
          let cntS := match printCountInt cnt with
            | some 1 => "a card"
            | some n => s!"{englishNumber n} cards"
            | none => s!"{printVal ctx cnt} cards"
          some s!"{tgtS} each manifest {cntS} from their hands. For each card manifested this way, you draw a card"
        else none
      | .player (.reveal who (.inZones { zones := #[.hand], owner := .ofPlayer who' } .anyObject) (some (.exact cnt)) false false),
        .moveZone (.stepObjects v') dest verb { choice? := some { chooser := .player .you, count := .exact chCnt, atRandom := false, revealFirst := false, filter? := none, extremeMetric? := none, invertSelection := false, unlessMatching? := none, .. }, .. } =>
        if v == v' && who == who' && ((dest == .graveyard && verb == .discard) || (dest == .exile && verb == .exile)) then
          let revS :=
            match who with
            | .you => s!"reveal a number of cards from your hand equal to {printVal ctx cnt}"
            | p => s!"{printPlayerRef ctx targets p anaphor0} reveals a number of cards from their hand equal to {printVal ctx cnt}"
          let actS := if verb == .exile then "exiles" else "discards"
          if chCnt == .const 1 then
            some s!"{revS}. You choose one of them. That player {actS} that card"
          else
            some s!"{revS}. You choose {printVal ctx chCnt} of them. That player {actS} those cards"
        else none
      | .player (.reveal who (.inZones { zones := #[.hand], owner := .ofPlayer who' } .anyObject) (some (.exact cnt))),
        .bind _ (.moveZone (.stepObjects v') .exile .exile { choice? := some { chooser := .player .you, count := .exact (.const 1), atRandom := false, revealFirst := false, filter? := none, extremeMetric? := none, invertSelection := false, unlessMatching? := none, .. }, .. }) afterEx =>
        if v == v' && who == who' then
          let revS :=
            match who with
            | .you => s!"reveal a number of cards from your hand equal to {printVal ctx cnt}"
            | p => s!"{printPlayerRef ctx targets p anaphor0} reveals a number of cards from their hand equal to {printVal ctx cnt}"
          let seen1 := mergeSlots anaphor0 (playerMentionedSlots who)
          let afterS := recPrint { ctx with capitalize := false } targets afterEx seen1
          some s!"{revS}. You choose one of them. That player exiles that card. {capitalizeAscii afterS}"
        else none
      | .player (.flipCoinForEach objs keepHeads), .moveZone (.stepObjects v') .graveyard .destroy _ =>
        if v == v' then
          let objsS := printObjRef { ctx with plural := false } targets objs anaphor0
          let side := if keepHeads then "heads" else "tails"
          some s!"flip a coin for each {objsS}. Destroy each creature whose coin comes up {side}"
        else none
      | .moveZone _ .graveyard .sacrifice mods, .ifCond (.not (.stepSucceeded v')) onFail .noop =>
        if v == v' then
          let a := recPrint { ctx with capitalize := false } targets step anaphor0
          let seen1 := mergeSlots anaphor0 (instrMentionedSlots step)
          let failS := recPrint { ctx with capitalize := false } targets onFail seen1
          let isYouSac : Bool :=
            match mods.choice? with
            | some ch =>
              match ch.chooser with
              | .controller | .player .you => true
              | _ => false
            | none => a.startsWith "you sacrifice " || a.startsWith "sacrifice "
          let subjPron := if isYouSac then "you" else "that player"
          some s!"{a}. If {subjPron} can't, {failS}"
        else none
      | .player (.chooseObjects .you .triggerSubject (.exact (.const 1)) false false none),
        .permanent (.setDesignation (.stepObjects v') .suspected true) =>
        if v == v' then some "suspect one of the other creatures" else none
      | .optional .you none (.player (.searchLibrary sp1)) .noop 1,
        .bind v2 (.ifCond c2 (.optional .you none (.player (.searchLibrary sp2)) .noop 1) .noop)
          (.ifCond (.any #[.stepSucceeded v1', .stepSucceeded v2']) (.player (.shuffle .you)) .noop) =>
        if sp1 == sp2 && v == v1' && v2 == v2' && !sp1.shuffle then
          let cS := toOracleStr c2 { ctx with capitalize := false }
          let sS := printSearchLibrary { ctx with capitalize := false } targets sp1 anaphor0
          some s!"you may {sS}. Then if {cS}, repeat this process once. If you search your library this way, shuffle"
        else none
      | .moveZone (.inZones { zones := #[.graveyard], owner := .any } (.hasType .creature)) .exile .exile m1,
        .seq #[.moveZone (.inZones { zones := #[.battlefield], owner := .any } (.hasType .creature)) .graveyard .sacrifice m2,
               .moveZone (.stepObjects v') (.battlefield .owner) .put m3] =>
        if v == v' && m1 == {} && m2 == {} && m3 == {} then
          some "each player exiles all creature cards from their graveyard, then sacrifices all creatures they control, then puts all cards they exiled this way onto the battlefield"
        else none
      | .moveZone (.inZones zsBf (.all #[.otherThan .this, .hasType .creature])) .graveyard .sacrifice m1,
        .moveZone (.diff (.inZones zsGy (.hasType .creature)) (.stepObjects v')) (.battlefield .owner) .put m2 =>
        if v == v' && zsBf == .battlefield && zsGy == { zones := #[.graveyard], owner := .any } && m1 == {} && m2 == {} then
          some "each player sacrifices all other creatures they control. Then each player returns all creature cards from their graveyard that weren't put there this way to the battlefield"
        else none
      | .player (.inspectLibrary { source := .topCards .you (.const 1) true, action := .moveAll (.hand .controller) m1 .anyObject, rest := .leaveInPlace, .. }),
        .life (.lose .you (.objectStat .manaValue (.stepObjects v'))) =>
        if v == v' && m1 == {} then
          some "reveal the top card of your library and put that card into your hand. You lose life equal to its mana value"
        else none
      | .player (.choose (.controllerOf obj0) .color),
        .installEffect (.applyContinuous dur obj (.grantKeywords #[.protection (.color (.fromStep v'))])) =>
        if v == v' && obj0 == obj then
          let isPlural := match obj with | .inZones _ _ | .union _ => true | _ => false
          let objS :=
            if isPlural then printObjRef { ctx with plural := true } targets obj anaphor0
            else printObjRef ctx targets obj anaphor0
          let durS := toOracleStr dur { ctx with capitalize := false }
          let durSp := if durS.isEmpty then "" else s!" {durS}"
          let verb := if isPlural then "gain" else "gains"
          let poss := if isPlural then "their" else "its"
          some s!"{objS} {verb} protection from the color of {poss} controller's choice{durSp}"
        else none
      | .player (.choose .you .color),
        .installEffect (.applyContinuous dur obj (.all #[.modifyColors { colors := cs, mode := .set, useChosenColorOnSource := false, useStepColor? := some vIdx, .. }, .grantKeywords #[.hexproof (some (.color (.fromStep v')))]])) =>
        if cs.isColorless && vIdx == v.idx && v' == v then
          let objS := printObjRef ctx targets obj anaphor0
          let durS := toOracleStr dur { ctx with capitalize := false }
          some s!"{objS} becomes the color of your choice and gains hexproof from that color {durS}"
        else none
      | .player (.choose .you .color),
        .installEffect (.applyContinuous dur obj (.modifyColors { colors := cs, mode := .set, useChosenColorOnSource := false, useStepColor? := some vIdx, .. })) =>
        if cs.isColorless && vIdx == v.idx then
          let objS := printObjRef ctx targets obj anaphor0
          let durS := toOracleStr dur { ctx with capitalize := false }
          let durSp := if durS.isEmpty then "" else s!" {durS}"
          some s!"{objS} becomes the color of your choice{durSp}"
        else none
      | .player (.chooseObjects .you (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])) (.exact (.const 2)) false false none),
        .seq #[.player (.drawCards .you (.stepMetric .powerDiff v1) false),
               .installEffect (.applyContinuous .untilEndOfTurn (.stepObjects v2)
                 (.all #[.modifyPT (.stepMetric .powerDiff v3) (.stepMetric .powerDiff v4), .grantKeywords #[.simple .trample]]))] =>
        if v == v1 && v == v2 && v == v3 && v == v4 then
          some "choose exactly two creatures you control. You draw X cards and the chosen creatures get +X/+X and gain trample until end of turn, where X is the difference between the chosen creatures' powers"
        else none
      | .moveZone (.topOfLibrary .you amt) .exile .exile m1,
        .bind vCh (.player (.chooseObjects .you (.stepObjects vEx') (.exact (.const 1)) false false none))
          (.stack (.mayCastOrPlay (.stepObjects vCh') gpp)) =>
        if m1 == {} && v == vEx' && vCh == vCh' then
          let amtS := printVal ctx amt
          let playS := printGrantPlayPerm ctx targets "that card" gpp anaphor0
          some s!"exile a number of cards from the top of your library equal to {amtS}, then choose a card exiled this way. {capitalizeAscii playS}"
        else none
      | .player (.proliferate .you (.const 1) none),
        .bind vCh (.player (.chooseObjects .you (.filter (.stepObjects vP') (.controlledBy { relation := .you, pred := .any })) .anyNumber false false none))
          (.permanent (.phaseOut (.stepObjects vCh') none false false)) =>
        if v == vP' && vCh == vCh' then
          some "proliferate, then choose any number of permanents you control that had a counter put on them this way. Those permanents phase out"
        else none
      | .forEach (.eachPlayer .any false) vP
          (.optional (.stepPlayers vP1) none
            (.moveZone (.inZones zs .anyObject) .graveyard .discard
              { choice? := some { chooser := .player (.stepPlayers vP2), count := .exact (.const 1), .. }, .. }) .noop 1),
        contInstr =>
        if vP == vP1 && vP == vP2 && zs == .handOf (.stepPlayers vP) then
          match contInstr with
          | .player (.drawCards (.stepPlayers v') (.const 1) false) =>
            if v == v' then
              some "each player may discard a card. Each player who discarded a card this way draws a card"
            else none
          | .seq xs =>
            if hxs : xs.size >= 2 then
              match xs[0] with
              | .player (.drawCards (.stepPlayers v') (.const 1) false) =>
                if v == v' then
                  let restS := recPrint { ctx with capitalize := false } targets (.seq (xs.extract 1 xs.size)) anaphor0
                  some s!"each player may discard a card. Each player who discarded a card this way draws a card. {capitalizeAscii restS}"
                else none
              | _ => none
            else none
          | _ => none
        else none
      | .player (.chooseObjects (.chosenBy .you (.exact 1) .opponent) .costPaidObjects (.exact (.const 1)) false false none),
        .seq xs =>
        if hxs : xs.size >= 2 then
          match xs[0], xs[1] with
          | .moveZone (.stepObjects v1) (.library .owner .bottom false false) .put m1,
            .moveZone (.filter .costPaidObjects (.not (.sameAs (.stepVar v2)))) (.battlefield .controller) .put m2 =>
            if v == v1 && v == v2 && m1 == {} && m2 == { tapped := true } then
              let head := "an opponent chooses one of the exiled cards. You put that card on the bottom of your library and return the other to the battlefield tapped"
              if xs.size == 2 then some head
              else
                let restS := recPrint { ctx with capitalize := false } targets (.seq (xs.extract 2 xs.size)) anaphor0
                some s!"{head}. {capitalizeAscii restS}"
            else none
          | _, _ => none
        else none
      | .create (.tokens .you (.aggregate .count .one pool) tok mods),
        .damage (.pairFights (.stepObjects v') pool') =>
        if v == v' && pool == pool' && mods == {} then
          let poolS := toOracleStr pool { ctx with plural := false, capitalize := false }
          let tokS := h.printTokenCreatePhrase tok 1 false
          some s!"for each {poolS}, {tokS}. Each of those tokens fights a different one of those creatures"
        else none
      | .player (.discover .you (.const n)),
        .ifCond (.all #[.exists (.stepObjects v1), .cmp .lt (.objectStat .manaValue (.stepObjects v2)) (.const n')])
          (.create (.tokens .you (.binary .sub (.const n'') (.objectStat .manaValue (.stepObjects v3))) (.predefined .treasure #[]) mods))
          .noop =>
        if v == v1 && v == v2 && v == v3 && n == n' && n == n'' && mods == { tapped := true } then
          some s!"discover {n.toNat}. If the discovered card's mana value is less than {n.toNat}, create a number of tapped Treasure tokens equal to the difference"
        else none
      | .player (.anyOpponentMaySacrifice pred),
        .ifCond (.stepSucceeded v') body .noop =>
        if v == v' then
          let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
          let bodyS := printScopedSemiCore h ctx targets body anaphor0
          some s!"any opponent may sacrifice {indefinite pS} {pS} of their choice. If a player does, {bodyS}"
        else none
      | .player (.eachMayDiscardOrSacrifice pf cardPred permPred),
        .damage (.deal .this (.players (.stepPlayers v')) amt fl) =>
        if v == v' && fl == {} && pf == .opponent && cardPred == .anyObject then
          let permS :=
            if permPred == .anyObject then "a permanent"
            else
              let s := toOracleStr permPred { ctx with plural := false, capitalize := false }
              s!"{indefinite s} {s}"
          let amtS :=
            match amt with
            | .objectStat .power .this => "damage equal to its power"
            | _ => s!"{printVal ctx amt} damage"
          some s!"each opponent may sacrifice {permS} of their choice or discard a card. Then {ctx.selfRef} deals {amtS} to each opponent who didn't sacrifice a permanent or discard a card this way"
        else none
      | .player (.manifestDread .you (.const 1)),
        .seq #[.permanent (.modifyCounters (.put k1 v1 false) (.stepObjects sv1) none),
               .permanent (.modifyCounters (.put k2 v2 false) (.stepObjects sv2) none)] =>
        if v == sv1 && v == sv2 then
          let fmtCtr (k : CounterKind) (val : ValueExpr) : String :=
            match printCountInt val with
            | some n => k.countersPhrase n
            | none => s!"{printVal ctx val} {k.oracleName} counters"
          some s!"manifest dread, then put {fmtCtr k1 v1} and {fmtCtr k2 v2} on that creature"
        else none
      | .moveZone (.topOfLibrary .you (.const 8)) .exile .exile mEx,
        .seq #[.optional .you none (.moveZone (.filter (.stepObjects v1) (.hasType .land)) (.battlefield .controller) .put { choice? := some { chooser := .controller, count := .exact (.const 1), .. }, .. }) .noop 1,
               .stack (.mayCastOrPlay (.stepObjects v2) { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, onePerNonlandCardType := true, .. })] =>
        if v == v1 && v == v2 && mEx == {} then
          some "exile the top eight cards of your library. You may put a land card from among them onto the battlefield. Until end of turn, for each nonland card type, you may cast a spell of that type from among the exiled cards without paying its mana cost"
        else none
      | .player (.chooseObjects .you (.inZones zs .anyObject) (.exact (.const 1)) false true none),
        .ifCond (.exists (.filter (.stepObjects v1) (.hasType .creature)))
          (.moveZone (.stepObjects v2) (.battlefield .controller) .put m1)
          (.moveZone (.stepObjects v3) (.hand .controller) .put m2) =>
        if v == v1 && v == v2 && v == v3 && zs == .graveyardOf .you && m1 == {} && m2 == {} then
          some "choose a card at random in your graveyard. If it's a creature card, put it onto the battlefield. Otherwise, put it into your hand"
        else none
      | .player (.drawCards .you (.const 1) false true),
        .permanent (.modifyCounters (.remove (some .loyalty) (.exact (.objectStat .manaValue (.stepObjects v1))) false 0) .this none) =>
        if v == v1 then
          some "draw a card and reveal it. Remove a number of loyalty counters equal to that card's mana value from this permanent"
        else none
      | .player (.drawCards .you (.const 1) false true),
        .ifCond (.exists (.filter (.stepObjects v1) (.not (.hasType .land))))
          (.moveZone (.filter (.stepObjects v2) (.inZone .hand)) .graveyard .discard mD) .noop =>
        if v == v1 && v == v2 && mD == {} then
          some "draw a card and reveal it. If it isn't a land card, discard it"
        else none
      | .player (.inspectLibrary { source := .topCards .you (.const 1) true, action := .none, rest := .leaveInPlace, .. }),
        .bind vC (.stack (.mayCastOrPlay (.stepObjects v1) { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true, lesserMvThanObj? := some .triggerSubject, .. }))
          (.ifCond (.not (.stepSucceeded vC1)) (.moveZone (.stepObjects v2) (.hand .controller) .put mH) .noop) =>
        if v == v1 && v == v2 && vC == vC1 && mH == {} then
          some "reveal the top card of your library. You may cast it without paying its mana cost if it's a spell with lesser mana value. If you don't cast it, put it into your hand"
        else none
      | .optional .you none (.moveZone (.inZones .battlefield (.all #[.controlledBy { relation := .you, pred := .any }, .shares .cardType (.target sIdx)])) .graveyard .sacrifice { choice? := some { chooser := .controller, count := .exact (.const 1), .. }, .. }) .noop 1,
        .ifCond (.stepSucceeded v1) (.moveZone (.target sIdx2) (.battlefield .controller) .put { exileIfWouldLeaveBattlefield := true, .. }) .noop =>
        if v == v1 && sIdx == sIdx2 then
          some "choose target permanent card in your graveyard. You may sacrifice a permanent that shares a card type with the chosen card. If you do, return the chosen card from your graveyard to the battlefield and it gains \"If this permanent would leave the battlefield, exile it instead of putting it anywhere else.\""
        else none
      | .player (.inspectLibrary { source := .topCards .you (.const 2) true, action := .moveAll (.hand .controller) mH _, rest := .leaveInPlace, .. }),
        .ifCond (.exists (.filter (.stepObjects v1) (.not (.hasType .land)))) (.queueReflexiveTrigger { effect := { body := .damage (.deal .this (.targetSlot 0) (.aggregate .sum (.stat .manaValue) (.filter (.stepObjects v2) (.not (.hasType .land)))) _), .. }, .. }) .noop =>
        if v == v1 && v == v2 && mH == {} then
          some s!"reveal the top two cards of your library and put them into your hand. When you reveal one or more nonland cards this way, {ctx.selfRef} deals damage equal to their total mana value to any target"
        else none
      | .player (.chooseObjects .you (.inZones .battlefield (.all #[.not (.hasType .land), .not (.controlledBy { relation := .you, pred := .any })])) (.upTo (.const 3)) false false none),
        .bind v2 (.player (.chooseObjects (.target _) (.stepObjects v1) (.exact (.const 1)) false false none))
          (.installEffect (.applyContinuous .indefinite (.filter (.stepObjects v1') (.not (.sameAs (.stepVar v2')))) (.gainControl .you))) =>
        if v == v1 && v == v1' && v2 == v2' then
          some "choose up to three nonland permanents you don't control. Target opponent chooses one of those permanents. You gain control of the rest"
        else none
      | .forEach (.eachPlayer { relation := .opponent, pred := .metric .handSize .gt (.const 5) } false) vP
          (.moveZone (.inZones zs .anyObject) .graveyard .discard { choice? := some { chooser := .player (.stepPlayers vP1), count := .exact (.binary .sub (.playerMetric .handSize (.stepPlayers vP2)) (.const 5)), .. }, .. }),
        .ifCond (.cmp .lt (.stepMetric .movedCount v1) (.const 3)) (.player (.drawCards .you (.const 3) false)) .noop =>
        if v == v1 && vP == vP1 && vP == vP2 && zs == .handOf (.stepPlayers vP) then
          some "each opponent who has more than five cards in hand discards cards equal to the difference. Then if fewer than three cards were discarded this way, you draw three cards"
        else none
      | .forEach (.eachObject (.target _)) vO (.create (.tokens .you (.const 1) (.copyOf (.stepObjects vO1) #[]) m1)),
        .ifCond (.cmp .lt (.stepMetric .createdCount v1) (.const 2))
          (.create (.tokens .you (.binary .sub (.const 2) (.stepMetric .createdCount v2)) (.custom { name? := some "Scarecrow", .. }) m2)) .noop =>
        if v == v1 && v == v2 && vO == vO1 && m1 == {} && m2 == {} then
          some "choose up to two target creatures your opponents control. For each one, create a token that's a copy of it. If you created fewer than two tokens this way, create a number of 4/4 colorless Scarecrow artifact creature tokens with vigilance equal to the difference"
        else none
      | .forEach (.eachPlayer { relation := .anyPlayer, pred := .matchesExpr (.target _) } false) vP
          (.bind vD (.moveZone (.inZones zs .anyObject) .graveyard .discard _)
            (.ifCond (.playerPred (.stepPlayers vP1) (.isOpponentOf .you))
              (.player (.drawCards (.stepPlayers vP2) (.binary .sub (.stepMetric .movedCount vD1) (.const 1)) false)) .noop)),
        .ifCond (.exists (.filter (.stepObjects v1) (.ownedBy { relation := .you, pred := .any })))
          (.player (.drawCards .you (.const 7) false)) .noop =>
        if v == v1 && vP == vP1 && vP == vP2 && vD == vD1 && zs == .handOf (.stepPlayers vP) then
          some "any number of target players each discard their hands. Each opponent draws cards equal to the number of cards that player discarded minus one. Then if you discarded a card this way, draw seven cards"
        else none
      | .moveZone (.target sIdx) (.battlefield .controller) .put mPut,
        .ifCond (.stepSucceeded v1)
          (.queueReflexiveTrigger { effect := { targets := rTgts, body := .damage (.fight (.stepObjects v2) (.target 0) false false) }, .. })
          .noop =>
        if v == v1 && v == v2 && mPut == {} && rTgts.slots.size == 1 then
          let t0 := printObjRef ctx targets (.target sIdx) anaphor0
          let r0 := printObjRef ctx rTgts (.target 0) #[]
          some s!"return {t0} to the battlefield. When you do, it fights {r0}"
        else none
      | .player (.chooseObjects .you (.inZones .exile (.all #[.isKind .suspended, .isKind .card, .ownedBy { relation := .you, pred := .any }])) (.exact (.const 1)) false false none),
        .permanent (.modifyCounters (.remove (some .time) (.exact .eventAmount)) (.stepObjects v1) none) =>
        if v == v1 then
          some "choose a suspended card you own and remove that many time counters from it"
        else none
      | .moveZone (.topOfLibrary .you (.const 3)) .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true, freeCast := false, anyManaColor := false, anyManaType := false, payLifeInsteadOfMana := false, copyAndCast := false, asFlashback := false, asHarmonize := false, castNow := false, .. }, .. },
        .permanent (.modifyCounters (.put .time (.const 4) false) (.filter (.stepObjects v1) (.hasKeyword (.param .suspend))) none) =>
        if v == v1 then
          some "exile the top three cards of your library. You may play those cards until end of turn. Put four time counters on each of those cards that has suspend"
        else none
      | .moveZone (.topOfLibrary .you (.const 5)) .exile .exile m1,
        .forEach (.eachObject (.filter (.stepObjects v1) (.not (.hasType .land)))) vCard
          (.seq #[.permanent (.modifyCounters (.put .time (.objectStat .manaValue (.stepObjects vC1)) false) (.stepObjects vC2) none),
                  .installEffect (.applyContinuous .indefinite (.stepObjects vC3) (.grantKeywords #[.suspend 0 _] false))]) =>
        if v == v1 && vCard == vC1 && vCard == vC2 && vCard == vC3 && m1 == {} then
          some "exile the top five cards of your library. For each nonland card exiled this way, put a number of time counters on that card equal to its mana value. If it doesn't have suspend, it gains suspend"
        else none
      | .player (.chooseObjects .you (.inZones .battlefield (.hasSubtype (.literal sub))) (.upTo (.const 3)) false false none),
        .optional .you none
          (.bind vEx (.moveZone (.diff (.inZones .battlefield (.hasType .creature)) (.stepObjects v1)) .exile .exile m1)
            (.ifCond (.stepSucceeded vEx1) (.damage (.deal .this (.players .you) (.const 13) _)) .noop))
          .noop 1 =>
        if sub == .doctor && v == v1 && vEx == vEx1 && m1 == {} then
          some s!"choose up to three Doctors. You may exile all other creatures. If you do, {ctx.selfRef} deals 13 damage to you"
        else none
      | .player (.choose .you (.playerAtRandom .any)),
        .queueReflexiveTrigger { effect := { targets := _, body := .damage (.fight .this (.target 0) false false) }, .. } =>
        some s!"choose a player at random. When you do, {ctx.selfRef} fights another target creature that player controls"
      | .player (.chooseObjects .you (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr lp1)])) (.exact (.const 1)) false false none),
        .seq #[.installEffect (.applyContinuous .untilEndOfTurn (.stepObjects v1) (.gainControl .you)),
               .permanent (.setTapped (.stepObjects v2) true none),
               .permanent (.setAttacking (.stepObjects v3) lp2)] =>
        if v == v1 && v == v2 && v == v3 && lp1 == lp2 then
          some "you gain control of a creature of your choice that player controls until end of turn. If you gain control of a creature this way, tap it, and it's attacking that player"
        else none
      | .moveZone (.topOfLibrary lp1 (.const 4)) .exile .exile m1,
        .damage (.deal .this (.players lp2) (.aggregate .sum (.stat .manaValue) (.stepObjects v1)) _) =>
        if v == v1 && lp1 == lp2 && m1 == {} then
          some s!"that player exiles the top four cards of their library and {ctx.selfRef} deals damage equal to the total mana value of those exiled cards to that player"
        else none
      | .moveZone (.inZones { zones := #[.hand], owner := .ofPlayer w1 } .anyObject) .graveyard .discard m1,
        .player (.drawCards w2 (.binary .max (.const 0) (.binary .sub (.stepMetric .movedCount v1) (.const k))) false) =>
        if v == v1 && w1 == w2 && m1 == {} then
          let whoS := printPlayerRef ctx targets w1 anaphor0
          some s!"{whoS} discards all the cards in their hand, then draws that many cards minus {englishNumber k.toNat}"
        else none
      | .player (.chooseObjects .you (.linkedExile .this) (.exact (.const 1)) false true none),
        .stack (.mayCastOrPlay (.stepObjects v1) { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true, .. }) =>
        if v == v1 then
          some "choose a card exiled with this permanent at random. You may cast it without paying its mana cost"
        else none
      | .player (.secretVoteCount optA optB),
        .seq #[.player (.drawCards .you (.stepMetric .optACount v1) false),
               .bind vOpp (.player (.choose .you (.opponentAtRandom .any)))
                 (.damage (.deal .this (.players (.stepPlayers vOpp1)) (.binary .mul (.const n) (.stepMetric .optBCount v2)) _))] =>
        if v == v1 && v == v2 && vOpp == vOpp1 then
          some s!"each player secretly votes for {optA} or {optB}, then those votes are revealed. You draw cards equal to the number of {optA} votes. Then choose an opponent at random. {ctx.selfRef} deals {n} damage to that player for each {optB} vote"
        else none
      | .moveZone (.inZones zsD (.all #[.not (.hasSubtype (.literal sub)), .hasType .creature, .controlledBy { relation := .you, pred := .any }])) .exile .exile { choice? := some { chooser := .controller, count := .exact (.const 1), .. }, .. },
        .ifCond (.stepSucceeded v1) (.create (.tokens .you (.const 1) (.custom { subtypes := #[sub2], .. }) { grantKeywordsUntilEot := #[.simple .haste], .. })) .noop =>
        if zsD == .battlefield && sub == CardSubtype.ofName "Dalek" && sub2 == CardSubtype.ofName "Dalek" && v == v1 then
          some "exile a non-Dalek creature you control. If you do, create a 3/3 black Dalek artifact creature token with menace. It gains haste until end of turn"
        else none
      | .moveZone (.topOfLibrary .you (.const 1)) .exile .exile m1,
        .seq #[.life (.lose .you (.objectStat .manaValue (.stepObjects v1))),
               .stack (.mayCastOrPlay (.stepObjects v2) { duration := .untilEndOfTurn, landsAllowed := true, freeCast := false, castNow := false, .. })] =>
        if v == v1 && v == v2 && m1 == {} then
          some "exile the top card of your library. You lose life equal to its mana value. You may play that card this turn"
        else none
      | .player (.choose .you .color),
        .seq #[.permanent (.modifyCounters (.put .plusOnePlusOne (.manaSymbols _ (.inZones zsDev (.controlledBy { relation := .you, pred := .any })) (some v1)) false) (.target 0) none),
               .moveZone (.inZones zsSac (.all #[.otherThan (.target 0), .hasType .creature, .controlledBy { relation := .you, pred := .any }])) .graveyard .sacrifice { choice? := some { chooser := .controller, count := .exact (.const 1), .. }, .. }] =>
        if v == v1 && zsDev == .battlefield && zsSac == .battlefield then
          some "choose a color. Put X +1/+1 counters on target creature you control, where X is your devotion to that color. Then sacrifice another creature"
        else none
      | .player (.inspectLibrary { source := .revealUntil .you (.not (.hasType .land)) (.const 1) true, action := .none, rest := .leaveInPlace, .. }),
        .seq #[.stack (.mayCastOrPlay (.filter (.stepObjects v1) (.all #[.not (.hasType .land), .stat .manaValue .le (.objectStat .power .this) false])) { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true, .. }),
               .moveZone (.filter (.stepObjects v2) (.inZone .exile)) (.library .owner .bottomRandom false false) .put mPut] =>
        if v == v1 && v == v2 && mPut == {} then
          some s!"exile cards from the top of your library until you exile a nonland card. You may cast the exiled card without paying its mana cost if it's a spell with mana value less than or equal to {ctx.selfRef}'s power. Put the exiled cards not cast this way on the bottom of your library in a random order"
        else none
      | .player (.inspectLibrary { source := .topCards .you (.objectStat .manaValue .triggerSubject) false, action := .none, rest := .leaveInPlace, .. }),
        .seq #[.stack (.mayCastOrPlay (.stepObjects v1) { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true, maxCasts? := some 1, filter? := some (.all #[.isKind .spell, .stat .manaValue .lt (.objectStat .manaValue .triggerSubject) false]), .. }),
               .moveZone (.filter (.stepObjects v2) (.inZone .library)) (.library .owner .bottomRandom false false) .put mPut] =>
        if v == v1 && v == v2 && mPut == {} then
          some "look at the top X cards of your library, where X is that spell's mana value. You may cast a spell with mana value less than X from among them without paying its mana cost. Put the rest on the bottom of your library in a random order"
        else none
      | .create (.tokens .eachPlayer (.const 3) (.custom { subtypes := #[sub], .. }) { tapped := true, .. }),
        .installEffect (.applyContinuous (.whileInZone .this .battlefield) (.stepObjects v1) (.applyRule (.combat (.goaded .self)))) =>
        if v == v1 && sub == .warrior then
          some s!"each player creates three tapped 1/1 white Warrior creature tokens. The tokens are goaded for as long as {ctx.selfRef} remains on the battlefield"
        else none
      | .player (.choose .you .opponent),
        .seq #[.installEffect (.applyContinuous .indefinite .this (.gainControl (.stepPlayers v1))),
               .installEffect (.applyContinuous (.whileControlledBy .this (.stepPlayers v2)) .this (.applyRule (.combat (.goaded .self))))] =>
        if v == v1 && v == v2 then
          some "have an opponent gain control of it. If you do, it's goaded for as long as they control it"
        else none
      | .moveZone .triggerSubject .exile .exile m1,
        .chooseModes spec =>
        if h2 : spec.isVillainousChoice ∧ spec.chooseAtResolution ∧ spec.modes.size = 2 then
          if m1 == {} && spec.chooser? == some (.chosenBy .you (.exact 1) { relation := .opponent, pred := .mostLifeAmongOpponents }) then
            let m0 := recPrint { ctx with capitalize := true } (spec.modes[0]'(by omega)).targets (spec.modes[0]'(by omega)).body anaphor0
            let m1s := recPrint { ctx with capitalize := false } (spec.modes[1]'(by omega)).targets (spec.modes[1]'(by omega)).body anaphor0
            some s!"exile it. If you do, choose an opponent with the most life among your opponents. That player faces a villainous choice — {m0}, or {m1s}"
          else none
        else none
      | .moveZone (.target _) .graveyard .destroy mDest,
        .bind vEx
          (.forEach (.eachPlayer { relation := .anyPlayer, pred := .any } false) _
            (.ifCond _ (.player (.inspectLibrary { source := .revealUntil _ (.any #[.hasType .artifact, .hasType .creature]) _ false, action := .moveAll .exile _, rest := .leaveInPlace, .. })) .noop))
          (.seq #[.moveZone (.inZones zsEx (.sameAs (.stepVar vEx1))) (.battlefield .owner) .put mPut,
                  .forEach (.eachPlayer { relation := .anyPlayer, pred := .any } false) _ (.ifCond _ (.player (.shuffle _)) .noop)]) =>
        if vEx == vEx1 && zsEx == .exile && mDest == {} && mPut == {} then
          some "destroy X target artifacts and/or creatures. For each permanent destroyed this way, its controller reveals cards from the top of their library until an artifact or creature card is revealed and exiles that card. Those players put the exiled cards onto the battlefield, then shuffle"
        else none
      | .moveZone (.target tIdx) .graveyard .destroy mD,
        .ifCond (.exists (.filter (.stepObjects v1) (.any #[.controlledBy { relation := .you, pred := .any }, .isToken true])))
          (.player (.drawCards .you (.const 1) false)) .noop =>
        if v == v1 && mD == {} then
          let tS := printObjRef ctx targets (.target tIdx) anaphor0
          some s!"destroy {tS}. If a permanent you controlled or a token was destroyed this way, draw a card"
        else none
      | .player (.choose .you .opponent),
        .seq #[.installEffect (.applyContinuous .indefinite (.target tIdx) (.gainControl (.stepPlayers v1))),
               .player (.drawCards .you (.const 1) false)] =>
        if v == v1 then
          let tS := printObjRef ctx targets (.target tIdx) anaphor0
          some s!"choose another player. That player gains control of {tS}. You draw a card"
        else none
      | .moveZone (.inZones zs1 (.all #[.any #[.hasType .artifact, .hasType .enchantment, .isToken true], .controlledBy { relation := .you, pred := .any }])) .graveyard .sacrifice { choice? := some { chooser := .controller, count := .anyNumber, .. }, .. },
        .moveZone (.inZones zs2 (.all #[.hasType .creature, .isKind .card])) (.battlefield .controller) .put { choice? := some { chooser := .controller, count := .exact (.stepMetric .movedCount v1), .. }, .. } =>
        if zs1 == .battlefield && zs2 == .yourGraveyard && v == v1 then
          some "sacrifice any number of artifacts, enchantments, and/or tokens. Return that many creature cards from your graveyard to the battlefield"
        else none
      | .moveZone (.target tIdx) .exile .exile mEx,
        .bind vSrch (.player (.searchLibrary sp)) (.player (.drawCards ctrl2 (.stepMetric .movedFromHandCount vSrch2) false)) =>
        if mEx == {} && vSrch == vSrch2 && sp.searcher == .you && sp.count == .anyNumber && !sp.reveal &&
            sp.dest == .exile && sp.mods == {} && sp.shuffle &&
            sp.zones == { zones := #[.graveyard, .hand, .library], owner := .ofPlayer (.controllerOf (.stepObjects v)) } &&
            sp.filter == .shares .name (.stepObjects v) &&
            ctrl2 == .controllerOf (.stepObjects v) then
          let tS := printObjRef ctx targets (.target tIdx) anaphor0
          some s!"exile {tS}. Search its controller's graveyard, hand, and library for any number of cards with the same name as that permanent and exile them. That player shuffles, then draws a card for each card exiled from their hand this way"
        else none
      | .player (.searchLibrary sp),
        .seq #[.ifCond (.castPred (.wasBargained .this))
                (.stack (.mayCastOrPlay (.stepObjects v1) { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true, maxTotalManaValue? := some (.const 4), .. }))
                .noop,
               .moveZone (.filter (.stepObjects v2) (.inZone .exile)) (.hand .controller) .put mHand] =>
        if v == v1 && v == v2 && mHand == {} && sp.searcher == .you && sp.zones == .yourLibrary &&
            sp.filter == .anyObject && sp.count == .upTo (.const 1) && !sp.reveal && sp.dest == .exile &&
            sp.mods == { enterFaceDown := true, controllerMayLookAt := true } && sp.shuffle then
          some "search your library for a card, exile it face down, then shuffle. If this spell was bargained, you may cast the exiled card without paying its mana cost if that spell's mana value is 4 or less. Put the exiled card into your hand if it wasn't cast this way"
        else none
      | .moveZone (.target tIdx) .exile .exile mEx,
        .ifCond (.exists (.filter (.stepObjects v1) (.hasType .creature)))
          (.queueReflexiveTrigger { effect := { targets := rTgts, body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1) false) (.target 0) none) }, .. })
          .noop =>
        if v == v1 && mEx == { linkToSource := true } && rTgts.slots.size == 1 then
          let tS := printObjRef ctx targets (.target tIdx) anaphor0
          let rS := printObjRef ctx rTgts (.target 0) #[]
          some s!"exile {tS}. When a creature card is exiled this way, put a +1/+1 counter on {rS}"
        else none
      | .moveZone (.topOfLibrary .you (.const 7)) .graveyard .mill mM,
        .moveZone (.filter (.stepObjects v1) .hasAdventure) (.hand .controller) .put mP =>
        if v == v1 && mM == {} && mP == {} then
          some "mill seven cards. Then put all cards that have an Adventure from among the milled cards into your hand"
        else none
      | .create (.tokens .you (.const 1) (.predefined .monsterRole #[]) mTok),
        .ifCond (.stepSucceeded v1)
          (.queueReflexiveTrigger { effect := { targets := rTgts, body := .damage (.fight (.outerTarget tIdx) (.target 0) false false) }, .. })
          .noop =>
        if v == v1 && mTok == { attachTo? := some (.target tIdx) } && rTgts.slots.size == 1 then
          let tS := printObjRef ctx targets (.target tIdx) anaphor0
          let rS := printObjRef ctx rTgts (.target 0) #[]
          some s!"create a Monster Role token attached to {tS}. When you do, that creature fights {rS}"
        else none
      | .create (.tokens .you (.const 1) (.copyOf (.target tIdx) #[.removeSupertype .legendary]) mTok),
        .ifCond (.exists (.filter (.stepObjects v1) (.hasSubtype (.literal sub))))
          (.seq #[.permanent (.setTapped .this false none), .player (.scry .you (.const 2))]) .noop =>
        if v == v1 && mTok == {} && sub == .aura then
          some "choose target enchantment you control that doesn't have the same name as another permanent you control. Create a token that's a copy of it, except it isn't legendary. If the token is an Aura, untap this permanent, then scry 2"
        else none
      | .moveZone (.inZones zsRet (.hasType .creature)) (.hand .owner) .returnToHand mRet,
        .forEach (.eachPlayer { relation := .opponent, pred := .any } false) vOpp
          (.ifCond (.exists (.filter (.stepObjects v1) (.controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers vOpp1) })))
            (.create (.tokens .you (.const 2) (.custom { subtypes := #[sub], .. }) mTok)) .noop) =>
        if zsRet == .battlefield && mRet == {} && mTok == {} && v == v1 && vOpp == vOpp1 && sub == .faerie then
          some "return all creatures to their owners' hands. For each opponent who controlled a creature returned this way, you create two 1/1 blue Faerie creature tokens with flying and \"This token can block only creatures with flying.\""
        else none
      | .create (.multiTokens .you #[.const 1, .const 1, .const 1] #[.custom { subtypes := #[sCat], .. }, .custom { subtypes := #[sBird], .. }, .custom { subtypes := #[sOx], .. }] mCreate),
        .forEach (.eachObject (.stepObjects v1)) vEach
          (.optional .you none
            (.moveZone (.inZones zsAura _) (.battlefield .controller) .put
              { attachTo? := some (.stepObjects vEach1), choice? := some { count := .exact (.const 1), .. }, .. })
            .noop) =>
        if v == v1 && vEach == vEach1 && mCreate == {} &&
            sCat == .cat && sBird == .bird && sOx == .ox &&
            zsAura == { zones := #[.hand, .graveyard], owner := .ofPlayer .you } then
          some "create a 1/1 white Cat creature token with lifelink, a 1/1 white Bird creature token with flying, and a 2/4 white Ox creature token. For each of those tokens, you may put an Aura card from your hand and/or graveyard onto the battlefield attached to it"
        else none
      | .player (.inspectLibrary { source := .topCards .you (.const 1) true, action := .none, rest := .leaveInPlace, chooser := .you }),
        .ifCond (.exists (.stepObjects v0))
          (.ifCond (.exists (.filter (.stepObjects v1) (.isKind .permanentCard)))
            (.optional .you none
              (.moveZone (.stepObjects v2) (.battlefield .controller) .put mBf)
              (.optional .you none (.moveZone (.stepObjects v3) (.library .owner .bottom false false) .put mBot1) .noop 1) 1)
            (.optional .you none (.moveZone (.stepObjects v4) (.library .owner .bottom false false) .put mBot2) .noop 1))
          .noop =>
        if v == v0 && v == v1 && v == v2 && v == v3 && v == v4 && mBf == {} && mBot1 == {} && mBot2 == {} then
          some "reveal the top card of your library. If it's a permanent card, you may put it onto the battlefield. Otherwise, you may put it on the bottom of your library"
        else none
      | .moveZone (.topOfLibrary (.target 0) (.const 1)) .exile .exile mEx,
        .seq #[.create (.tokens .you (.const 1) (.predefined .treasure #[]) mTr),
               .stack (.mayCastOrPlay (.filter (.stepObjects v1) (.all #[.not (.hasType .land), .stat .manaValue .lt (.aggregate .count .one (.inZones zsArt (.all #[.hasType .artifact, .controlledBy { relation := .you, pred := .any }]))) false])) { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true, .. }),
               .stack (.mayCastOrPlay (.filter (.stepObjects v2) (.inZone .exile)) { duration := .untilEndOfTurn, landsAllowed := false, freeCast := false, castNow := false, .. })] =>
        if v == v1 && v == v2 && mEx == {} && mTr == {} && zsArt == .battlefield then
          some "exile the top card of target opponent's library and create a Treasure token. Then you may cast the exiled card without paying its mana cost if it's a spell with mana value less than the number of artifacts you control. If you don't cast it this way, you may cast it this turn"
        else none
      | .installEffect (.applyContinuous .indefinite (.target 0) (.all #[.modifyTypes { mode := .set, types := #[.artifact, .creature], .. }, .setBasePT (some (.const 0)) (some (.const 0))])),
        .permanent (.modifyCounters (.put .plusOnePlusOne (.const 4) false) (.stepObjects v1) none) =>
        if v == v1 then
          some "target noncreature artifact you control becomes a 0/0 artifact creature. Put four +1/+1 counters on each artifact that became a creature this way"
        else none
      | .player (.inspectLibrary { source := .revealUntil .you (.all #[.not (.hasType .land), .isKind .permanentCard]) (.const 1) true, action := .none, rest := .leaveInPlace, chooser := .you }),
        .ifCond (.exists (.filter (.stepObjects v1) (.all #[.not (.hasType .land), .isKind .permanentCard])))
          (.optional .you none
            (.moveZone (.filter (.stepObjects v2) (.all #[.not (.hasType .land), .isKind .permanentCard])) (.battlefield .controller) .put mBf)
            (.moveZone (.filter (.stepObjects v3) (.all #[.not (.hasType .land), .isKind .permanentCard])) (.hand .controller) .put mHd) 1)
          .noop =>
        if v == v1 && v == v2 && v == v3 && mBf == {} && mHd == {} then
          some "exile cards from the top of your library until you exile a nonland permanent card. Put that card onto the battlefield or into your hand"
        else none
      | .player (.choose .you .color),
        .player (.addMana .you { spec := .oneOf (.chosenColorFromStep v1) (.manaSymbols _ (.inZones zsDev (.controlledBy { relation := .you, pred := .any })) (some v2)), .. }) =>
        if v == v1 && v == v2 && zsDev == .battlefield then
          some "choose a color. Add an amount of mana of that color equal to your devotion to that color"
        else none
      | .create (.tokens .you (.const 3) (.predefined .treasure #[]) { tapped := true, .. }),
        .forEach (.eachObject (.stepObjects v1)) vOne
          (.damage (.deal (.stepObjects vOne1) (.objects (.inZones zsBf (.any #[.hasType .creature, .hasType .planeswalker]))) (.const 1) fl)) =>
        if v == v1 && vOne == vOne1 && zsBf == .battlefield && fl == {} then
          some "create three tapped Treasure tokens. They each deal 1 damage to each creature and each planeswalker"
        else none
      | .player (.inspectLibrary { source := .topCards .you (.const 1) false, action := .none, rest := .leaveInPlace, chooser := .you }),
        .ifCond (.exists (.stepObjects v1))
          (.ifCond (.cmp .ge (.manaSymbols cs (.stepObjects v2) none) (.const 3))
            (.optional .you none
              (.seq #[.player (.reveal .you (.stepObjects v3) none false false),
                      .player (.addMana .you { spec := .combination (.colorsAmong (.stepObjects v4)) (.const 3), .. }),
                      .moveZone (.stepObjects v5) (.hand .controller) .put mH1])
              (.moveZone (.stepObjects v6) (.hand .controller) .put mH2) 1)
            (.moveZone (.stepObjects v7) (.hand .controller) .put mH3))
          .noop =>
        if cs == ColorSet.ofList Color.all && v == v1 && v == v2 && v == v3 && v == v4 && v == v5 && v == v6 && v == v7 &&
            mH1 == {} && mH2 == {} && mH3 == {} then
          some "look at the top card of your library. You may reveal that card if it has three or more colored mana symbols in its mana cost. If you do, add three mana in any combination of its colors and put it into your hand. If you don't reveal it, put it into your hand"
        else none
      | .moveZone (.inZones zsH .anyObject) .exile .exile { choice? := some { chooser := .player (.controllerOf .triggerSubject), count := .exact (.const 1), atRandom := true, .. }, .. },
        .ifCond (.exists (.stepObjects v1))
          (.ifCond (.exists (.filter (.stepObjects v2) (.hasType .land)))
            (.optional .you none (.moveZone (.stepObjects v3) (.battlefield .controller) .put mBf) .noop 1)
            (.optional .you none (.stack (.mayCastOrPlay (.stepObjects v4) { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true, .. })) .noop 1))
          .noop =>
        if zsH == .handOf (.controllerOf .triggerSubject) && v == v1 && v == v2 && v == v3 && v == v4 && mBf == {} then
          some "that source's controller exiles a card from their hand at random. If it's a land card, you may put it onto the battlefield under your control. Otherwise, you may cast it without paying its mana cost"
        else none
      | .player (.reveal .you (.inZones zsDr (.all #[.hasSubtype (.literal sub), .isKind .card])) (some .anyNumber) false false),
        .queueReflexiveTrigger { effect := { targets := rTgts, body := .damage (.deal .this (.targetSlot 0) (.binary .add (.stepMetric .movedCount v1) (.const 2)) fl) }, .. } =>
        if zsDr == .yourHand && sub == .dragon && v == v1 && fl == {} &&
            rTgts == TargetSpec.single { domain := .anyTarget (.otherThan .this) } then
          some s!"reveal any number of Dragon cards from your hand. When you do, {ctx.selfRef} deals X plus 2 damage to any other target, where X is the number of cards revealed this way"
        else none
      | .player (.inspectLibrary { source := .revealUntil .you (.all #[.not (.hasType .land), .stat .manaValue .le (.const 4)]) (.const 2) true, action := .none, rest := .bottomRandom, chooser := .you }),
        .seq #[.stack (.mayCastOrPlay (.stepObjects v1) { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true, maxCasts? := some 1, .. }),
               .moveZone (.filter (.stepObjects v2) (.inZone .exile)) (.hand .controller) .put { choice? := some { chooser := .controller, count := .exact (.const 1), .. }, .. }] =>
        if v == v1 && v == v2 then
          some "exile cards from the top of your library until you exile two nonland cards with mana value 4 or less. You may cast one of those two cards without paying its mana cost. Put one of them into your hand. Then put the other cards exiled this way on the bottom of your library in a random order"
        else none
      | .damage (.deal .this (.targetSlot _) .chosenX fl),
        .ifCond (.exists (.filter (.stepObjects v1) (.hasType .creature)))
          (.seq #[.installEffect (.applyContinuous .untilEndOfTurn (.filter (.stepObjects v2) (.hasType .creature)) (.loseKeywords #[.simple .indestructible])),
                  .installEffect (.applyReplacement .untilEndOfTurn (.exileInsteadOfDying { zones := zsBf, pred := .all #[.sameAs (.stepVar v3), .hasType .creature] } none 0 true 0))])
          .noop =>
        if v == v1 && v == v2 && v == v3 && fl == {} && zsBf == .battlefield then
          some s!"{ctx.selfRef} deals X damage to any target. If a creature is dealt damage this way, it loses indestructible until end of turn. If that creature would die this turn, exile it instead"
        else none
      | .moveZone (.union #[.target tIdx, .inZones zsBf (.all #[.otherThan (.target tIdx1), .hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.controllerOf (.target tIdx2)) }, .shares .name (.target tIdx3)])]) .exile .exile mEx,
        .create (.tokens (.controllerOf (.target tIdx4)) (.aggregate .count .one (.filter (.filter (.stepObjects v1) (.inZone .exile)) (.all #[.isToken false, .hasType .creature]))) (.predefined .clue #[]) mTok) =>
        if v == v1 && tIdx == tIdx1 && tIdx == tIdx2 && tIdx == tIdx3 && tIdx == tIdx4 &&
            zsBf == .battlefield && mEx == {} && mTok == { isInvestigate := true } then
          some "exile target creature and all other creatures its controller controls with the same name as that creature. That player investigates for each nontoken creature exiled this way"
        else none
      | .moveZone (.inZones zsH (.all #[.not (.hasType .land), .isKind .card])) (.library .owner .bottom false false) .put { choice? := some { chooser := .player .you, count := .upTo (.const 1), revealFirst := true, .. }, .. },
        .ifCond (.stepSucceeded v1) (.player (.drawCards (.target tIdx2) (.const 1) false)) .noop =>
        if v == v1 && zsH == .handOf (.target tIdx2) then
          let poss := printPossessivePlayer ctx targets (.target tIdx2) anaphor0
          some s!"look at {poss} hand. You may choose a nonland card from it. If you do, that player reveals the chosen card, puts it on the bottom of their library, then draws a card"
        else none
      | .permanent (.setTapped (.inZones zsBf (.all #[.hasType .creature, .hasSubtype (.literal sub), .tapped false, .controlledBy { relation := .you, pred := .any }])) true none),
        .seq #[.damage (.eachDealsPowerTo (.stepObjects v1) (.targetSlot sIdx1)),
               .damage (.dealDividedAtResolution (.target sIdx2) (.controllerOf (.target sIdx3)) (.stepObjects v2) (.objectStat .power (.target sIdx4)))] =>
        if sub == .wolf && v == v1 && v == v2 && zsBf == .battlefield && sIdx1 == sIdx2 && sIdx1 == sIdx3 && sIdx1 == sIdx4 then
          some "tap all untapped Wolf creatures you control. Each Wolf tapped this way deals damage equal to its power to target creature. That creature deals damage equal to its power divided as its controller chooses among any number of those Wolves"
        else none
      | .stack (.mayCastOrPlay (.target tIdx) { duration := .untilEndOfTurn, landsAllowed := false, castNow := true, extraCost? := some ec, exileOnResolveInstead := true, .. }),
        .ifCond (.stepSucceeded v1)
          (.queueReflexiveTrigger { effect := { targets := rTgts, body := .installEffect (.applyContinuous .untilEndOfTurn .this (.modifyPT (.objectStat .manaValue (.stepObjects v2)) (.const 0))) }, .. })
          .noop =>
        if v == v1 && v == v2 && rTgts.isEmpty then
          let tS := printObjRef ctx targets (.target tIdx) anaphor0
          some s!"you may cast {tS} by paying {ec.toNotation} in addition to its other costs. If that spell would be put into a graveyard, exile it instead. When you cast that spell, {ctx.selfRef} gets +X/+0 until end of turn, where X is that spell's mana value"
        else none
      | .moveZone (.inZones zsH (.not (.hasType .land))) .exile .exile { choice? := some { chooser := .player .you, count := .exact (.const 1), revealFirst := true, .. }, .. },
        .ifCond (.cmp .ge (.cardTypeCount (.inZones zsGy (.isKind .card))) (.const 4))
          (.player (.searchLibrary { searcher := .you, zones := { zones := #[.graveyard, .hand, .library], owner := .ofPlayer (.target tIdx) }, filter := .shares .name (.stepObjects v1), count := .anyNumber, reveal := false, dest := .exile, mods := mSrch, shuffle := true, .. }))
          .noop =>
        if v == v1 && zsH == .handOf (.target tIdx) && zsGy == .yourGraveyard && mSrch == {} then
          some "target opponent reveals their hand. You choose a nonland card from it and exile that card. If there are four or more card types among cards in your graveyard, search that player's graveyard, hand, and library for any number of cards with the same name as the exiled card, exile those cards, then that player shuffles"
        else none
      | _, _ => none
    match revealChooseMove? with
    | some s => applyCap ctx s
    | none =>
      let a := recPrint { ctx with capitalize := false } targets step anaphor0
      let seen1 := mergeSlots anaphor0 (instrMentionedSlots step)
      let b := recPrint { ctx with capitalize := false } targets cont seen1
      let joined := if a.isEmpty then b else if b.isEmpty then a else s!"{a}. {capitalizeAscii b}"
      applyCap ctx joined
  | .ifCond cond t e =>
    match cond, t, e with
    | .exists (.target tIdx),
      .ifCond (.playerPred .you .isMonarch)
        (.optional .you none (.create (.tokens .you (.const 1) (.copyOf (.target tIdx1) #[]) mTok)) .noop)
        (.optional .you none (.installEffect (.applyContinuous .indefinite .this (.becomeCopyOf (.target tIdx2) #[.keepSelfAbility]))) .noop),
      .noop =>
      if tIdx == tIdx1 && tIdx == tIdx2 && mTok == {} then
        applyCap ctx "choose up to one other target enchantment or artifact. If you're the monarch, you may create a token that's a copy of it. If you're not the monarch, you may have this enchantment become a copy of it, except it has this ability"
      else printIfCondCore h recPrint ctx targets cond t e anaphor0
    | .cmp .ge (.cycledNamedCountThisGame .you (.literal nm)) (.const n),
      .moveZone (.filter .this (.inZone .graveyard)) (.battlefield .controller) .put mPut,
      .moveZone (.filter .this (.inZone .graveyard)) (.library .owner .shuffledIn false false) .shuffleIntoLibrary mShuf =>
      if mPut == {} && mShuf == {} then
        applyCap ctx s!"shuffle {ctx.selfRef} into its owner's library from its owner's graveyard. If you've cycled a card named {nm} {n} or more times this game, put {ctx.selfRef} onto the battlefield from your graveyard instead"
      else printIfCondCore h recPrint ctx targets cond t e anaphor0
    | _, _, _ => printIfCondCore h recPrint ctx targets cond t e anaphor0
  | .optional who cost? onYes onNo maxTimes =>
    printOptionalCore h recPrint ctx targets who cost? onYes onNo maxTimes anaphor0
  | .unlessPays payer cost ifUnpaid =>
    let payerS := printPlayerRef ctx targets payer anaphor0
    let powerSink? : Option String :=
      match ifUnpaid with
      | .seq #[.stack (.counterStack (.target 0) false false none _ false false false false),
               .permanent (.setTapped (.inZones .battlefield (.all #[.hasType .land, .isKind .hasManaAbility, .controlledBy (.ofExpr p1)])) true),
               .player (.emptyManaPool p2 none)] =>
        if p1 == payer && p2 == payer then
          let cStr := cost.toInlinePhrase
          let payS := if cStr.startsWith "{" then s!"pays {cStr}" else s!"pays {cost.toNotation}"
          some s!"counter target spell unless {payerS} {payS}. If that player doesn't, they tap all lands with mana abilities they control and lose all unspent mana"
        else none
      | _ => none
    let exileCounter? : Option String :=
      match ifUnpaid with
      | .stack (.counterStack obj true false none false false false false ep) =>
        let subjS := printObjRef ctx targets obj anaphor0
        let cStr := cost.toInlinePhrase
        let payS :=
          if cStr.startsWith "{" then
            s!"{if payer == .you then "pay" else "pays"} {cStr}"
          else if payer == .you then lowerFirstAscii cStr
          else
            let lowC := lowerFirstAscii cStr
            if lowC.startsWith "pay " then s!"pays {(lowC.drop 4).copy}"
            else s!"pays {cost.toNotation}"
        let condS := if ep then "If a permanent spell is countered this way" else "If that spell is countered this way"
        some s!"counter {subjS} unless {payerS} {payS}. {condS}, exile it instead of putting it into its owner's graveyard"
      | _ => none
    if let some ps := powerSink? then
      applyCap ctx ps
    else if let some ec := exileCounter? then
      applyCap ctx ec
    else
      let uS := recPrint { ctx with capitalize := false } targets ifUnpaid anaphor0
      let hasHaveDraw := cost.items.any fun | .havePlayerDraw _ _ => true | _ => false
      let hasHaveSrcDmg := cost.items.any fun | .haveSourceDealDamage _ => true | _ => false
      let base :=
        if hasHaveDraw || hasHaveSrcDmg then
          let parts := cost.items.toList.map fun
            | .havePlayerDraw (.target i) cnt =>
              let pS := if anaphor0.contains i then "that player" else printSlotRef targets i "target opponent"
              let cS := match printCountInt cnt with | some n => cardPhrase n | none => s!"{printVal ctx cnt} cards"
              s!"have {pS} draw {cS}"
            | .haveSourceDealDamage amt =>
              let haveW := if payer == .you then "have" else "has"
              let pron := if payer == .you then "you" else "them"
              let amtS := match amt with
                | .objectStat .power .this => "damage equal to its power"
                | _ => s!"{printVal ctx amt} damage"
              s!"{haveW} {ctx.selfRef} deal {amtS} to {pron}"
            | item => lowerFirstAscii (CostSpec.ofItem item).toInlinePhrase
          let joined :=
            match parts with
            | [] => ""
            | [a] => a
            | [a, b] => s!"{a} and {b}"
            | a :: b :: c :: rest =>
              let xs := a :: b :: c :: rest
              s!"{String.intercalate ", " xs.dropLast}, and {xs.getLast (List.cons_ne_nil _ _)}"
          s!"{uS} unless {payerS} {joined}"
        else
          let uS := recPrint { ctx with capitalize := false } targets ifUnpaid anaphor0
          let seenAfterU := mergeSlots anaphor0 (instrMentionedSlots ifUnpaid)
          let payerS' := printPlayerRef ctx targets payer seenAfterU
          let cStr := cost.toInlinePhrase
          let conjThird (seg : String) : String :=
            let t := lowerFirstAscii seg.trimAscii.copy
            let verbs : List (String × String) := [
              ("sacrifice ", "sacrifices "), ("discard ", "discards "), ("pay ", "pays "),
              ("exile ", "exiles "), ("tap ", "taps "), ("untap ", "untaps "), ("return ", "returns "),
              ("remove ", "removes "), ("mill ", "mills ")
            ]
            match verbs.find? (fun (a, _) => t.startsWith a) with
            | some (a, b) => b ++ (t.drop a.length).copy
            | none => s!"pays {t}"
          let payS :=
            match cost.items.toList with
            | [.sacrifice (.count (.const 1)) (.filter (.sameAs (.target _)))] =>
              if payer == PlayerExpr.you then "sacrifice it" else "sacrifices it"
            | _ =>
              if cStr.startsWith "{" then
                s!"{if payer == PlayerExpr.you then "pay" else "pays"} {cStr}"
              else if payer == PlayerExpr.you then lowerFirstAscii cStr
              else
                let lowC := lowerFirstAscii cStr
                if lowC.startsWith "pay " then s!"pays {(lowC.drop 4).copy}"
                else if lowC.contains " or " || lowC.startsWith "sacrifice " || lowC.startsWith "discard " ||
                    lowC.startsWith "exile " || lowC.startsWith "tap " || lowC.startsWith "untap " || lowC.startsWith "return " ||
                    lowC.startsWith "remove " || lowC.startsWith "mill " then
                  String.intercalate " or " ((lowC.splitOn " or ").map fun (orSeg : String) =>
                    String.intercalate ", " ((orSeg.splitOn ", ").map conjThird))
                else s!"pays {cost.toNotation}"
          s!"{uS} unless {payerS'} {payS}"
      applyCap ctx base
  | .chooseModes spec =>
    let createChoiceToks? : Option (Array String) :=
      if spec.chooseAtResolution && spec.modes.size ≥ 2 && spec.chooser?.isNone then
        let phrases := spec.modes.filterMap fun m =>
          if !m.targets.isEmpty then none
          else
            match m.body with
            | .create (.tokens .you (.const 1) sp md) =>
              if md == {} then
                let noun := h.printTokenNoun sp
                some s!"{indefinite noun} {noun}"
              else none
            | _ => none
        if phrases.size == spec.modes.size then some phrases else none
      else none
    if let some tokPhrases := createChoiceToks? then
      let joined :=
        match tokPhrases.toList with
        | [a, b] => s!"{a} or {b}"
        | xs =>
          match xs.reverse with
          | last :: revInit => s!"{String.intercalate ", " revInit.reverse}, or {last}"
          | [] => ""
      applyCap ctx s!"create your choice of {joined}"
    else if h2 : spec.chooseAtResolution ∧ spec.modes.size = 2 then
      match spec.chooser? with
      | some who =>
        let whoS := printPlayerRef ctx targets who anaphor0
        let seenWho := mergeSlots anaphor0 (playerMentionedSlots who)
        let m0 := recPrint { ctx with capitalize := true } (spec.modes[0]'(by omega)).targets (spec.modes[0]'(by omega)).body seenWho
        let m1 := recPrint { ctx with capitalize := false } (spec.modes[1]'(by omega)).targets (spec.modes[1]'(by omega)).body seenWho
        applyCap ctx s!"{whoS} faces a villainous choice — {m0}, or {m1}"
      | none =>
        let putChoice? : Option String :=
          match (spec.modes[0]'(by omega)), (spec.modes[1]'(by omega)) with
          | { targets := t0, body := .permanent (.modifyCounters (.put k1 v1) obj1 none) },
            { targets := t1, body := .permanent (.modifyCounters (.put k2 v2) obj2 none) } =>
            if t0.isEmpty && t1.isEmpty && obj1 == obj2 then
              let fmtCtr (k : CounterKind) (v : ValueExpr) : String :=
                match printCountInt v with
                | some n => k.countersPhrase n
                | none => s!"{printVal ctx v} {k.oracleName} counters"
              some s!"put your choice of {fmtCtr k1 v1} or {fmtCtr k2 v2} on {printEachObj ctx targets obj1 anaphor0}"
            else none
          | _, _ => none
        let putOrRemove? : Option String :=
          match (spec.modes[0]'(by omega)), (spec.modes[1]'(by omega)) with
          | { targets := t0, body := .permanent (.modifyCounters (.put k1 v1) obj1 none) },
            { targets := t1, body := .permanent (.modifyCounters (.remove (some k2) (.exact (.const 1)) false 0) obj2 none) } =>
            if t0.isEmpty && t1.isEmpty && obj1 == obj2 && k1 == k2 then
              let fmtCtr (k : CounterKind) (v : ValueExpr) : String :=
                match printCountInt v with
                | some n => k.countersPhrase n
                | none => s!"{printVal ctx v} {k.oracleName} counters"
              some s!"put {fmtCtr k1 v1} on {printEachObj ctx targets obj1 anaphor0} or remove one from it"
            else none
          | _, _ => none
        let ptChoice? : Option String :=
          match (spec.modes[0]'(by omega)), (spec.modes[1]'(by omega)) with
          | { targets := t0, body := .installEffect (.applyContinuous d0 obj0 (.modifyPT p0 t0v)) },
            { targets := t1, body := .installEffect (.applyContinuous d1 obj1 (.modifyPT p1 t1v)) } =>
            if t0.isEmpty && t1.isEmpty && d0 == d1 && obj0 == obj1 &&
                p0 == t0v && p1 == .binary .sub (.const 0) p0 && t1v == p1 then
              let objS := printEachObj ctx targets obj0 anaphor0
              let durS := toOracleStr d0 { ctx with capitalize := false }
              let durSp := if durS.isEmpty then "" else s!" {durS}"
              some s!"{objS} gets +X/+X or -X/-X{durSp}, where X is {printVal ctx p0}"
            else none
          | _, _ => none
        let loseKwChoice? : Option String :=
          match (spec.modes[0]'(by omega)), (spec.modes[1]'(by omega)) with
          | { targets := t0, body := .installEffect (.applyContinuous d0 obj0 (.loseKeywords ks0)) },
            { targets := t1, body := .installEffect (.applyContinuous d1 obj1 (.loseKeywords ks1)) } =>
            if t0.isEmpty && t1.isEmpty && d0 == d1 && obj0 == obj1 then
              let objS := printEachObj ctx targets obj0 anaphor0
              let durS := toOracleStr d0 { ctx with capitalize := false }
              let durSp := if durS.isEmpty then "" else s!" {durS}"
              some s!"{objS} loses {KeywordAbility.joinedAnd ks0} or {KeywordAbility.joinedAnd ks1}{durSp}"
            else none
          | _, _ => none
        match putChoice?.orElse (fun _ => putOrRemove?.orElse fun _ => ptChoice?.orElse fun _ => loseKwChoice?) with
        | some s => applyCap ctx s
        | none =>
          let m0 := recPrint { ctx with capitalize := false } (spec.modes[0]'(by omega)).targets (spec.modes[0]'(by omega)).body anaphor0
          let m1 := recPrint { ctx with capitalize := false } (spec.modes[1]'(by omega)).targets (spec.modes[1]'(by omega)).body anaphor0
          applyCap ctx s!"{m0} or {m1}"
    else
      match spec.pawprintBudget? with
      | some budget =>
        let header := s!"Choose up to {englishNumber budget} \{P} worth of modes. You may choose the same mode more than once."
        let modeLines := spec.modes.toList.zipIdx.map fun (m, idx) =>
          let cost := spec.modePawprints[idx]?.getD 1
          let pips := String.join (List.replicate cost "{P}")
          let txt := recPrint { ctx with capitalize := true } m.targets m.body #[]
          let txt := if txt.endsWith "." then txt else s!"{txt}."
          s!"{pips} — {txt}"
        String.intercalate "\n" (header :: modeLines)
      | none =>
        let header0 := ModalSpec.modalHeader ctx spec
        let header :=
          match spec.alwaysEffect? with
          | some ae =>
            let aeS := recPrint { ctx with capitalize := false } targets ae anaphor0
            if header0.endsWith " —" then s!"{(header0.dropEnd 2).copy} and {aeS} —"
            else s!"{header0} and {aeS}"
          | none => header0
        let modeLines := spec.modes.toList.map fun m =>
          let txt := recPrint { ctx with capitalize := true } m.targets m.body #[]
          let txt := if txt.endsWith "." then txt else s!"{txt}."
          s!"• {txt}"
        String.intercalate " " (header :: modeLines)
  | .forEach iter v body =>
    printForEachCore h recPrint ctx targets iter v body anaphor0
  | .repeatWhile cond vLoop step optional =>
    let clashRepeat? : Option String :=
      match cond, step with
      | c1, .bind vB prev (.ifCond c2 (.player (.drawCards .you (.const 1) false)) .noop) =>
        if vB == vLoop && c1 == c2 && !optional then
          match c1, prev with
          | .stepSucceeded _, .optional .you none
              (.moveZone (.inZones zs (.all #[.hasType .land, .isKind .card])) (.battlefield .controller) .put
                { tapped := true, choice? := some { chooser := .controller, count := .exact (.const 1), .. }, .. })
              .noop 1 =>
            if zs == .yourHand then
              some "you may put a land card from your hand onto the battlefield tapped. If you do, draw a card and repeat this process"
            else none
          | _, _ =>
            let prevS := recPrint { ctx with capitalize := false } targets prev anaphor0
            let condS := toOracleStr c1 { ctx with capitalize := false }
            some s!"{prevS}. If {condS}, draw a card and repeat this process"
        else none
      | c1, .bind vB prev (.ifCond c2 extraAct .noop) =>
        if vB == vLoop && c1 == c2 && !optional then
          let prevS := recPrint { ctx with capitalize := false } targets prev anaphor0
          let condS := toOracleStr c1 { ctx with capitalize := false }
          let extraS := recPrint { ctx with capitalize := false } targets extraAct anaphor0
          some s!"{prevS}. If {condS}, {extraS} and repeat this process"
        else none
      | .cmp .ge (.stepMetric .clashWon vc) (.const 1), .seq xs =>
        if hxs : xs.size >= 2 then
          match xs[xs.size - 1]'(by omega) with
          | .player (.clash .you (.chosenBy .you (.exact 1) { relation := .opponent, pred := .any })) =>
            if vc == vLoop then
              let pfx := xs.extract 0 (xs.size - 1)
              let pfxParts := pfx.toList.map fun s => recPrint { ctx with capitalize := false } targets s anaphor0
              let pfxS := String.intercalate " and " pfxParts
              some s!"{pfxS}, then clash with an opponent. If you win, repeat this process"
            else none
          | _ => none
        else none
      | _, _ => none
    if let some crS := clashRepeat? then
      applyCap ctx crS
    else
      let stepS := recPrint { ctx with capitalize := false } targets step anaphor0
      if optional then
        applyCap ctx s!"{stepS}. You may repeat this process any number of times"
      else
        let isFlipLoss :=
          cond == .not (.stepSucceeded vLoop) &&
            match step with
            | .player (.flipCoin ..) => true
            | .seq xs => xs.back?.any (fun | .player (.flipCoin ..) => true | _ => false)
            | _ => false
        if isFlipLoss then
          applyCap ctx s!"{stepS}. If you lose the flip, repeat this process"
        else
          let condS := toOracleStr cond { ctx with capitalize := false }
          applyCap ctx s!"{stepS}. If {condS}, repeat this process"
  | .councilsDilemma optA optB _ onA onB batched voters isVote secret =>
    let aS := recPrint { ctx with capitalize := false } targets onA anaphor0
    let bS := recPrint { ctx with capitalize := false } targets onB anaphor0
    if !isVote then
      let whoS := if voters == .opponent then "each opponent" else "each player"
      applyCap ctx s!"{whoS} chooses {optA} or {optB}. For each player who chose {optA}, {aS}. For each player who chose {optB}, {bS}"
    else if secret then
      applyCap ctx s!"each player secretly votes for {optA} or {optB}, then those votes are revealed. For each {optA} vote, {aS}. For each {optB} vote, {bS}"
    else if batched then
      applyCap ctx s!"starting with you, each player votes for {optA} or {optB}. For {optA} votes, {aS}. For {optB} votes, {bS}"
    else
      applyCap ctx s!"starting with you, each player votes for {optA} or {optB}. For each {optA} vote, {aS}. For each {optB} vote, {bS}"
  | .willOfTheCouncilChoice optA optB onAMore onBOrTie =>
    let renderBranch (br : Instruction) : String :=
      match br with
      | .seq xs =>
        String.intercalate " and " (xs.toList.map fun x => recPrint { ctx with capitalize := false } targets x anaphor0)
      | other => recPrint { ctx with capitalize := false } targets other anaphor0
    let aS := renderBranch onAMore
    if onBOrTie == .noop then
      applyCap ctx s!"starting with you, each player votes for {optB} or {optA}. If {optA} gets more votes, {aS}"
    else
      let bS := renderBranch onBOrTie
      applyCap ctx s!"starting with you, each player votes for {optA} or {optB}. If {optA} gets more votes, {aS}. If {optB} gets more votes or the vote is tied, {bS}"
  | .moveZone objs dest verb mods =>
    if objs == .inZones { zones := #[.graveyard], owner := .any } (.all #[.hasType .land, .isKind .card]) &&
        dest == .battlefield .owner && verb == .put && mods == { tapped := true } then
      applyCap ctx "each player returns all land cards from their graveyard to the battlefield tapped"
    else
      printMoveZone ctx targets objs dest verb mods anaphor0
  | .create op => printCreateOp h ctx targets op anaphor0
  | .permanent op => printPermanentOp ctx targets op anaphor0
  | .damage op => printDamageOp ctx targets op anaphor0
  | .life op => printLifeOp ctx targets op anaphor0
  | .player op => printPlayerOp h ctx targets op anaphor0
  | .turn op => printTurnOp ctx targets op anaphor0
  | .stack op => printStackOp ctx targets op anaphor0
  | .installEffect op => printInstallEffectOp h ctx targets op anaphor0
  | .queueReflexiveTrigger ab =>
    let effS0 := printScopedSemiCore h ctx ab.effect.targets ab.effect.body #[]
    let effS :=
      match ab.effect.targets.slots.findSome? (fun s => match s.xBound? with | some .eventAmount => none | other => other) with
      | some xv =>
        if (effS0.map Char.toLower).contains "where x is " then effS0
        else s!"{effS0}, where X is {ToOracle.toOracle { ctx with capitalize := false } xv}"
      | none => effS0
    applyCap ctx s!"when you do, {effS}"

end PrintOracle
end Mtg.Engine
